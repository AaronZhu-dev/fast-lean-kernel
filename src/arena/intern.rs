//! Tier-1 Global Immutable Arena (Role 1 Exclusive Territory).

use crate::types::*;
use num_bigint::BigUint;
use rustc_hash::FxHashMap;

/// Global immutable environment tables populated by `EnvSource`.
#[derive(Default, Debug)]
pub struct GlobalArena {
    pub names: Vec<NameNode>,
    pub levels: Vec<LevelNode>,
    pub expr_hot: Vec<ExprHot>,
    pub cold_binders: Vec<ColdBinder>,
    pub cold_levels: Vec<LevelId>,
    pub cold_bignats: Vec<BigUint>,
    pub cold_strings: Vec<Box<str>>,
    pub decls: Vec<Decl>,
    pub decl_by_name: FxHashMap<NameId, DeclId>,
}

impl GlobalArena {
    pub fn new() -> Self {
        let mut a = Self::default();
        a.names.push(NameNode::Anonymous);
        a.levels.push(LevelNode::Zero);
        a
    }
}
