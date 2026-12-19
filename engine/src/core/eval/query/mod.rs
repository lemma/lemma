//! The query and must of the core: what the answer for a place may still need and
//! what it knows.

pub mod astep;
pub mod decide;
pub mod graph;
pub mod hnf;
pub mod machine;
pub mod table;
pub mod ways;
pub mod world;

#[cfg(test)]
mod tests;
