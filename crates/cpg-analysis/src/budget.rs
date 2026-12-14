//! Per-process CPU budgets for one CLI invocation. Library users keep the
//! original limits unless they explicitly select an accuracy mode.
use serde_json::{json, Value};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::OnceLock;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Accuracy {
    Fast,
    Precise,
    Exhaustive,
}

impl Accuracy {
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "fast" => Some(Self::Fast),
            "precise" => Some(Self::Precise),
            "exhaustive" => Some(Self::Exhaustive),
            _ => None,
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Self::Fast => "fast",
            Self::Precise => "precise",
            Self::Exhaustive => "exhaustive",
        }
    }
    fn factor(self) -> usize {
        match self {
            Self::Fast => 1,
            Self::Precise => 4,
            Self::Exhaustive => 16,
        }
    }
}

static MODE: OnceLock<Accuracy> = OnceLock::new();
pub fn configure(mode: Accuracy) -> Result<(), Accuracy> {
    MODE.set(mode)
}
fn mode() -> Accuracy {
    MODE.get().copied().unwrap_or(Accuracy::Fast)
}

#[derive(Clone, Copy)]
pub(crate) enum Pass {
    Zone,
    Concurrency,
    Path1,
    Path2,
    Path3,
    Path4,
    Path5,
    Path6,
    Abstract,
}
const LABELS: [&str; 9] = [
    "zone",
    "concurrency",
    "path_1",
    "path_2",
    "path_3",
    "path_4",
    "path_5",
    "path_6",
    "abstract",
];
static BEYOND_FAST: [AtomicU64; LABELS.len()] = [const { AtomicU64::new(0) }; LABELS.len()];
static STOPPED: [AtomicU64; LABELS.len()] = [const { AtomicU64::new(0) }; LABELS.len()];

// An absolute cap still applies on large graphs. Keep the original fast
// budget and expose the original fixed threshold for longitudinal comparisons.
const GRAPH_BASE: usize = 256;
const MAX_GRAPH_NODES: usize = 16_384;
static GRAPH_EXTENSIONS: AtomicU64 = AtomicU64::new(0);
static GRAPH_PEAK: AtomicU64 = AtomicU64::new(0);
static COVERED: AtomicU64 = AtomicU64::new(0);
static EQUIVALENT: AtomicU64 = AtomicU64::new(0);
static GRAPH_QUERIES: AtomicU64 = AtomicU64::new(0);
static LIMITED_QUERIES: AtomicU64 = AtomicU64::new(0);
static MAX_SKIPS: AtomicU64 = AtomicU64::new(0);
static NODE_LIMITS: AtomicU64 = AtomicU64::new(0);

fn graph_limit(accuracy: Accuracy, nodes: usize) -> usize {
    let base = match accuracy {
        Accuracy::Fast => GRAPH_BASE,
        _ => nodes.clamp(GRAPH_BASE, MAX_GRAPH_NODES),
    };
    base * accuracy.factor()
}

pub(crate) struct GraphBudget {
    limit: usize,
    steps: usize,
    fixed: usize,
    skipped: u64,
}

impl GraphBudget {
    pub(crate) fn new(nodes: usize) -> Self {
        Self {
            limit: graph_limit(mode(), nodes),
            steps: 0,
            skipped: 0,
            fixed: GRAPH_BASE * mode().factor(),
        }
    }

    pub(crate) fn exhausted(&mut self) -> bool {
        self.steps += 1;
        if self.steps == self.fixed + 1 && self.limit > self.fixed {
            GRAPH_EXTENSIONS.fetch_add(1, Relaxed);
        }
        check(Pass::Path5, self.steps, GRAPH_BASE, self.limit)
    }

    pub(crate) fn note_merge(&self, equal: bool) {
        let counter = if equal { &EQUIVALENT } else { &COVERED };
        counter.fetch_add(1, Relaxed);
    }

    pub(crate) fn note_node_limit(&mut self) {
        self.skipped += 1;
    }
}

impl Drop for GraphBudget {
    fn drop(&mut self) {
        // Commit once on every exit, including early returns. A query may
        // reject many arrivals, even at a single vertex.
        GRAPH_QUERIES.fetch_add(1, Relaxed);
        if self.skipped > 0 {
            NODE_LIMITS.fetch_add(self.skipped, Relaxed);
            LIMITED_QUERIES.fetch_add(1, Relaxed);
            MAX_SKIPS.fetch_max(self.skipped, Relaxed);
        }
        GRAPH_PEAK.fetch_max(self.steps as u64, Relaxed);
    }
}

/// Both checks occur at worklist pops. Count the first extra step once per
/// invocation, including when the fast mode breaks immediately at that step.
#[inline]
pub(crate) fn exceeded(pass: Pass, step: usize, base: usize) -> bool {
    check(pass, step, base, base.saturating_mul(mode().factor()))
}

fn check(pass: Pass, step: usize, base: usize, limit: usize) -> bool {
    if step <= base {
        return false;
    }
    if step == base + 1 {
        BEYOND_FAST[pass as usize].fetch_add(1, Relaxed);
    }
    if step > limit {
        STOPPED[pass as usize].fetch_add(1, Relaxed);
        return true;
    }
    false
}

pub fn snapshot() -> Value {
    let mut passes = serde_json::Map::new();
    let mut hits = 0;
    for (i, label) in LABELS.iter().enumerate() {
        let stopped = STOPPED[i].load(Relaxed);
        hits += stopped;
        passes.insert(
            (*label).to_owned(),
            json!({
                "beyond_fast":BEYOND_FAST[i].load(Relaxed), "cutoffs": stopped
            }),
        );
    }
    json!({"mode":mode().name(),"factor":mode().factor(),"cutoffs":hits,"passes":passes,
        "path_5_work": {
            "fixed_limit": GRAPH_BASE * mode().factor(),
            "maximum_limit": graph_limit(mode(), MAX_GRAPH_NODES),
            "extended_queries": GRAPH_EXTENSIONS.load(Relaxed),
            "peak_pops": GRAPH_PEAK.load(Relaxed),
            "queries": GRAPH_QUERIES.load(Relaxed),
            "visit_limited_queries": LIMITED_QUERIES.load(Relaxed),
            "max_skips_per_query": MAX_SKIPS.load(Relaxed),
            "visit_cap_skips": NODE_LIMITS.load(Relaxed),
            "matching_arrivals": 0, // equivalent states no longer consume admission slots
            "equivalent_merges": EQUIVALENT.load(Relaxed),
            "covered_merges": COVERED.load(Relaxed)
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn graph_budget_is_finite_and_fast_stays_fixed() {
        assert_eq!(graph_limit(Accuracy::Fast, 9000), 256);
        assert_eq!(graph_limit(Accuracy::Precise, 1), 1024);
        assert_eq!(graph_limit(Accuracy::Precise, 500), 2000);
        assert_eq!(graph_limit(Accuracy::Precise, usize::MAX), 65536);
        assert_eq!(graph_limit(Accuracy::Exhaustive, usize::MAX), 262144);
        let mut budget = GraphBudget::new(1);
        for _ in 0..GRAPH_BASE {
            assert!(!budget.exhausted());
        }
        assert!(budget.exhausted());
        assert!(snapshot()["passes"]["path_5"]["cutoffs"].as_u64().unwrap() > 0);
    }

    #[test]
    fn skipped_arrivals_are_counted_per_query() {
        let mut budget = GraphBudget::new(3);
        budget.note_node_limit();
        budget.note_node_limit();
        assert_eq!(budget.skipped, 2);
        drop(budget);
        let work = &snapshot()["path_5_work"];
        assert!(work["queries"].as_u64().unwrap() >= 1);
        assert_eq!(work["visit_limited_queries"], 1);
        assert_eq!(work["visit_cap_skips"], 2);
        assert_eq!(work["max_skips_per_query"], 2);
    }

    #[test]
    fn limits_are_explicit_and_bounded() {
        for (name, multiplier) in [("fast", 1), ("precise", 4), ("exhaustive", 16)] {
            let value = Accuracy::parse(name).unwrap();
            assert_eq!(value.name(), name);
            assert_eq!(value.factor(), multiplier);
        }
        assert!(Accuracy::parse("unknown").is_none());
        assert!(!exceeded(Pass::Zone, 10, 10));
        assert!(exceeded(Pass::Zone, 11, 10));
        assert!(snapshot()["cutoffs"].as_u64().unwrap() > 0);
    }
}
