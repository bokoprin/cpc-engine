mod frontier;
pub mod budget;
pub mod abstract_interp;
pub mod audit;
pub mod baseline;
pub mod concurrency;
pub mod config;
pub mod ifds;
pub mod interner;
pub mod lib_models;
pub mod fp_flow;
pub mod linker;
pub mod misra;
mod ownership;
pub mod path_check;
pub mod points_to;
pub mod svfg;

pub use abstract_interp::{run_zone_abstract_interp, ZoneDomain};
pub use audit::{compute_impact, run_audit, run_audit_with_ifds, AuditReport, ImpactReport};
pub use baseline::{diff_against_baseline, BaselineDiff};
pub use concurrency::{run_concurrency_analysis, ConcurrencyReport};
pub use config::{AnalysisConfig, MsgApiRule, RegisterCbRule, StmTableRule};
pub use ifds::{run_ifds_taint, solve_ifds, IfdsFact, IfdsProblem, IfdsSolution, IfdsTaintReport, TaintFindingTrace};
pub use lib_models::{AllocModel, BufferWriteModel, DerefArgModel, FreeModel, LibraryModelDb, LibraryModelsToml, LockApiModel, TaintTransferModel};
pub use linker::{link_whole_program, LinkSummary, LinkedProgram};
pub use misra::{run_misra_cert_rules, MisraReport};
pub use path_check::{run_path_sensitive_checks, run_path_sensitive_checks_with_db, PathCheckReport};
pub use points_to::{solve_andersen_points_to, AndersenResult};
pub use svfg::{Svfg, SvfgEdge, SvfgEdgeKind};

pub mod llvm_ir;
pub mod smt_z3;
pub use llvm_ir::{analyze_llvm_ssa, LlvmSsaSummary};
pub use smt_z3::{check_path_feasible, z3_check_feasible, FeasibilityResult, Interval, LinearConstraint, RelConstraint};

pub mod summary;
pub use summary::{compute_function_summaries, compute_function_summaries_with_db, FunctionSummaries};

pub mod smt_refuter;
pub mod v2_ai;
pub use v2_ai::{analyze_shard_v2, compute_v2_relational_summaries, V2FunctionVerdicts, V2RelationalSummaries, V2Verdict};
