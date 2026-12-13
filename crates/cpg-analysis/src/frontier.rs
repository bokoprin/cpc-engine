//! Per-key frontier for existential graph queries with monotone conjunctions.
//! Each atom has an exact, query-local ID. Never merge incomparable states.
#[derive(Default)]
pub(crate) struct Frontier(Vec<Vec<usize>>);

#[derive(Debug, PartialEq)]
pub(crate) enum Admission {
    New,
    Equivalent,
    Covered,
    Limit,
}

impl Frontier {
    pub(crate) fn admit(&mut self, mut atoms: Vec<usize>, limit: usize) -> Admission {
        atoms.sort_unstable();
        atoms.dedup();
        let subset = |a: &[usize], b: &[usize]| {
            a.len() <= b.len() && a.iter().all(|x| b.binary_search(x).is_ok())
        };
        for seen in &self.0 {
            if seen == &atoms {
                return Admission::Equivalent;
            }
            if subset(seen, &atoms) {
                return Admission::Covered;
            }
        }
        // A weaker arrival supersedes stronger conjunctions even at capacity.
        self.0.retain(|seen| !subset(&atoms, seen));
        if self.0.len() >= limit {
            return Admission::Limit;
        }
        self.0.push(atoms);
        Admission::New
    }
}

#[cfg(test)]
mod tests {
    use super::{Admission::*, Frontier};

    #[test]
    fn bounded_frontier_does_not_discard_distinct_paths_as_duplicates() {
        let mut f = Frontier::default();
        assert_eq!(f.admit(vec![2, 1], 2), New);
        assert_eq!(f.admit(vec![1, 2, 1], 2), Equivalent);
        assert_eq!(f.admit(vec![1, 3, 2], 2), Covered);
        assert_eq!(f.admit(vec![1, 3], 2), New);
        assert_eq!(f.admit(vec![4], 2), Limit);
        assert_eq!(f.admit(vec![1], 2), New);
        assert_eq!(f.admit(vec![4], 2), New);
        assert_eq!(f.admit(vec![], 2), New);
        assert_eq!(f.admit(vec![9], 2), Covered);
    }

    #[test]
    fn merges_preserve_every_valuation() {
        // Compare the disjunction to an exhaustive truth table after every arrival.
        for first in 0u32..16 {
            let mut frontier = Frontier::default();
            let mut seen = Vec::new();
            for i in 0u32..16 {
                let mask = first ^ (15 - i);
                seen.push(mask);
                let atoms = (0..4).filter(|bit| mask & (1 << bit) != 0).collect();
                assert_ne!(frontier.admit(atoms, 16), Limit);
                for valuation in 0u32..16 {
                    assert_eq!(
                        seen.iter().any(|&m| m & valuation == m),
                        frontier
                            .0
                            .iter()
                            .any(|a| a.iter().all(|bit| valuation & (1 << bit) != 0))
                    );
                }
            }
        }
    }

    #[test]
    fn measure_lost_valuations_under_capacity() {
        // Five incomparable states. Count concrete assignments lost, including
        // a control where a later weaker arrival restores full coverage.
        for shift in 0..5 {
            for limit in [4, 5] {
                let mut f = Frontier::default();
                for i in 0..5 {
                    let result = f.admit(vec![(shift + i) % 5], limit);
                    assert_eq!(result, if i < limit { New } else { Limit });
                }
                let uncovered = |states: &Frontier| {
                    (1u32..32)
                        .filter(|v| !states.0.iter().any(|a| a.iter().all(|x| v & (1 << x) != 0)))
                        .collect::<Vec<_>>()
                };
                let expected = if limit == 4 {
                    vec![1 << ((shift + 4) % 5)]
                } else {
                    vec![]
                };
                assert_eq!(uncovered(&f), expected);
                assert_eq!(f.admit(vec![], limit), New);
                assert!(uncovered(&f).is_empty());
            }
        }
    }
}
