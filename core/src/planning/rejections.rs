//! What planning rejects (`CORE.md` 6.6).

/// Where a premise does not hold.
#[derive(Clone, Copy)]
pub enum Site {
    Term(usize),
    Definition(usize),
    Implicit(usize),
    Family(usize),
    Program,
}

/// A premise of section 6 that does not hold.
#[derive(Clone, Copy)]
pub enum Premise {
    /// A name or an index is not in scope (6.1).
    Scope,
    /// Something is read that does not have a lower rank (6.2).
    Rank,
    /// The type does not hold (6.3, 6.4).
    Type,
    /// The program is larger than a program can be (6.6).
    Size,
    /// The bound is above the step limit (6.6).
    Steps,
}

#[derive(Clone, Copy)]
pub struct Rejection {
    pub site: Site,
    pub premise: Premise,
}

/// The first premise that does not hold.
pub(crate) fn first(scoped: bool, ranked: bool, typed: bool) -> Option<Premise> {
    if !scoped {
        Some(Premise::Scope)
    } else if !ranked {
        Some(Premise::Rank)
    } else if !typed {
        Some(Premise::Type)
    } else {
        None
    }
}

pub(crate) fn with_premise(
    mut rejections: Vec<Rejection>,
    site: Site,
    premise: Option<Premise>,
) -> Vec<Rejection> {
    match premise {
        None => {}
        Some(premise) => rejections.push(Rejection { site, premise }),
    }
    rejections
}
