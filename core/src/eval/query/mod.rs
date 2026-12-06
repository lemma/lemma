//! The query and must of the core (design q5): what the answer for a place may still need and
//! what it knows.

pub mod astep;
pub mod canon;
pub mod decide;
pub mod graph;
pub mod hnf;
pub mod machine;
pub mod table;
pub mod world;

#[cfg(test)]
mod tests;
