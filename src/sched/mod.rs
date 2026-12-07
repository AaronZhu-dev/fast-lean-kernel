//! DAG Dependency-Ready Parallel Work-Stealing Scheduler (M3).
//! OWNER: Role 5 (`perf-racer`).
pub mod dag;
pub use dag::{DagNode, DagStats, DeclDag, DuplicateName, ParallelDagExecutor};
