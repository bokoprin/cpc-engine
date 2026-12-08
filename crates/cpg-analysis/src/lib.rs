pub mod audit;
pub mod baseline;
pub mod concurrency;
pub mod config;
pub mod ifds;
pub mod lib_models;
pub mod linker;
pub mod misra;
pub mod path_check;
pub mod points_to;
pub mod svfg;

pub use audit::{compute_impact, run_audit, AuditReport, ImpactReport};
pub use baseline::{diff_against_baseline, BaselineDiff};
pub use concurrency::{run_concurrency_analysis, ConcurrencyReport};
pub use config::{AnalysisConfig, MsgApiRule, RegisterCbRule, StmTableRule};
pub use ifds::{run_ifds_taint, solve_ifds, IfdsFact, IfdsProblem, IfdsSolution, IfdsTaintReport, TaintFindingTrace};
pub use lib_models::{AllocModel, BufferWriteModel, DerefArgModel, FreeModel, LibraryModelDb, LibraryModelsToml, LockApiModel, TaintTransferModel};
pub use linker::{link_whole_program, LinkSummary, LinkedProgram};
pub use misra::{run_misra_cert_rules, MisraReport};
pub use path_check::{run_path_sensitive_checks, PathCheckReport};
pub use points_to::{solve_andersen_points_to, AndersenResult};
pub use svfg::{Svfg, SvfgEdge, SvfgEdgeKind};

pub mod llvm_ir;
pub mod smt_z3;
pub use llvm_ir::{analyze_llvm_ssa, LlvmSsaSummary};
pub use smt_z3::{z3_check_feasible, Interval, LinearConstraint};

pub mod summary;
pub use summary::{compute_function_summaries, compute_function_summaries_with_db, FunctionSummaries};
