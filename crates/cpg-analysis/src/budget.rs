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

/// Both checks occur at worklist pops. Count the first extra step once per
/// invocation, including when the fast mode breaks immediately at that step.
#[inline]
pub(crate) fn exceeded(pass: Pass, step: usize, base: usize) -> bool {
    if step <= base {
        return false;
    }
    if step == base + 1 {
        BEYOND_FAST[pass as usize].fetch_add(1, Relaxed);
    }
    if step > base.saturating_mul(mode().factor()) {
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
    json!({"mode":mode().name(),"factor":mode().factor(),"cutoffs":hits,"passes":passes})
}

#[cfg(test)]
mod tests {
    use super::*;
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
