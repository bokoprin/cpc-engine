use anyhow::Result;
use cpg_io::Finding;
use rustc_hash::FxHashSet;
use serde::Deserialize;
use std::fs;
use std::path::Path;

#[derive(Debug, Deserialize)]
struct SarifDoc {
    runs: Vec<SarifRun>,
}

#[derive(Debug, Deserialize)]
struct SarifRun {
    results: Vec<SarifResult>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
struct SarifResult {
    rule_id: String,
    message: SarifMsg,
    #[serde(default)]
    locations: Vec<SarifLoc>,
}

#[derive(Debug, Deserialize)]
struct SarifMsg {
    text: String,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
struct SarifLoc {
    physical_location: SarifPhys,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
struct SarifPhys {
    artifact_location: SarifArt,
}

#[derive(Debug, Deserialize)]
struct SarifArt {
    uri: String,
}

#[derive(Debug, Clone)]
pub struct BaselineDiff {
    pub new_findings: Vec<Finding>,
    pub persisting_count: usize,
    pub resolved_count: usize,
}

/// Computes PR/CI baseline diff between a previous SARIF 2.1.0 file and current findings.
pub fn diff_against_baseline(baseline_sarif: &Path, current: &[Finding]) -> Result<BaselineDiff> {
    let text = fs::read_to_string(baseline_sarif)?;
    let doc: SarifDoc = serde_json::from_str(&text)?;

    let mut prev_keys: FxHashSet<(String, String, String)> = FxHashSet::default();
    for run in doc.runs {
        for r in run.results {
            let uri = r
                .locations
                .first()
                .map(|l| l.physical_location.artifact_location.uri.clone())
                .unwrap_or_default();
            prev_keys.insert((r.rule_id, uri, r.message.text));
        }
    }

    let mut cur_keys: FxHashSet<(String, String, String)> = FxHashSet::default();
    let mut new_findings = Vec::new();
    let mut persisting_count = 0usize;

    for f in current {
        let key = (f.rule_id.clone(), f.file_uri.clone(), f.message.clone());
        cur_keys.insert(key.clone());
        if prev_keys.contains(&key) {
            persisting_count += 1;
        } else {
            new_findings.push(f.clone());
        }
    }

    let resolved_count = prev_keys.difference(&cur_keys).count();
    Ok(BaselineDiff {
        new_findings,
        persisting_count,
        resolved_count,
    })
}
