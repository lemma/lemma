//! The ranking of a program (`CORE.md` 6.2): the evidence that its evaluation ends.

/// A rank and a layer (6.2).
#[derive(Clone, Copy)]
pub struct Level {
    pub rank: usize,
    pub layer: usize,
}

/// The rank of an implicit parameter, and whether all that binds it is an application.
#[derive(Clone, Copy)]
pub struct ImplicitRank {
    pub rank: usize,
    pub applied: bool,
}

/// The level of every term, the level that what every variable of a scope is bound to is below, and
/// the rank of every implicit parameter and of every unit of a family.
pub struct Ranking {
    pub terms: Vec<Level>,
    pub variables: Vec<Vec<Level>>,
    pub implicits: Vec<ImplicitRank>,
    pub units: Vec<Vec<usize>>,
}
