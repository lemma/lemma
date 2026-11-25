//! The premises of families (`CORE.md` 6.4).

use crate::ir::program::{Declarer, Program, Scale, Unit};
use crate::ir::types::Kind;
use crate::math::loops::all;
use crate::math::rationals::{is_exact, is_negative, is_zero, Rational};
use crate::planning::operands::has_kind;
use crate::planning::ranking::Ranking;
use crate::planning::ranks::has_rank_below;
use crate::planning::rejections::{first, Premise};
use crate::planning::scopes::has_scope;

fn literal_typed(scale: &Rational) -> bool {
    is_exact(scale) && !is_negative(scale) && !is_zero(scale)
}

/// Every declarer before this one is lower.
fn declarer_scoped(program: &Program, declarers: &[Declarer], i: usize) -> bool {
    declarers[i].definition < program.definitions.len()
        && has_scope(
            program,
            declarers[i].term,
            program.definitions[declarers[i].definition].scope,
        )
        && (i == 0 || declarers[i - 1].definition < declarers[i].definition)
}

fn declarers_scoped(program: &Program, declarers: &[Declarer]) -> bool {
    all(declarers.len(), |i| declarer_scoped(program, declarers, i))
}

fn unit_scoped(program: &Program, units: &[Unit], u: usize) -> bool {
    match &units[u].scale {
        Scale::Literal(_) => true,
        Scale::Dynamic(declarers) => !declarers.is_empty() && declarers_scoped(program, declarers),
    }
}

fn units_scoped(program: &Program, units: &[Unit]) -> bool {
    all(units.len(), |u| unit_scoped(program, units, u))
}

fn declarer_ranked(ranking: &Ranking, declarers: &[Declarer], rank: usize, i: usize) -> bool {
    has_rank_below(ranking, declarers[i].term, rank)
}

fn declarers_ranked(ranking: &Ranking, declarers: &[Declarer], rank: usize) -> bool {
    all(declarers.len(), |i| {
        declarer_ranked(ranking, declarers, rank, i)
    })
}

/// What gives a unit its scale is below it.
fn declared_below(ranking: &Ranking, declarers: &[Declarer], ranks: &[usize], u: usize) -> bool {
    u < ranks.len() && declarers_ranked(ranking, declarers, ranks[u])
}

fn unit_ranked(ranking: &Ranking, units: &[Unit], ranks: &[usize], u: usize) -> bool {
    match &units[u].scale {
        Scale::Literal(_) => true,
        Scale::Dynamic(declarers) => declared_below(ranking, declarers, ranks, u),
    }
}

fn units_ranked(ranking: &Ranking, units: &[Unit], ranks: &[usize]) -> bool {
    all(units.len(), |u| unit_ranked(ranking, units, ranks, u))
}

fn declarer_typed(program: &Program, declarers: &[Declarer], i: usize) -> bool {
    has_kind(program, declarers[i].term, Kind::Number)
}

fn declarers_typed(program: &Program, declarers: &[Declarer]) -> bool {
    all(declarers.len(), |i| declarer_typed(program, declarers, i))
}

fn unit_typed(program: &Program, units: &[Unit], u: usize) -> bool {
    match &units[u].scale {
        Scale::Literal(scale) => literal_typed(scale),
        Scale::Dynamic(declarers) => declarers_typed(program, declarers),
    }
}

fn units_typed(program: &Program, units: &[Unit]) -> bool {
    all(units.len(), |u| unit_typed(program, units, u))
}

fn family_ranked(program: &Program, ranking: &Ranking, f: usize) -> bool {
    f < ranking.units.len() && units_ranked(ranking, &program.families[f].units, &ranking.units[f])
}

pub fn check_family(program: &Program, ranking: &Ranking, f: usize) -> Option<Premise> {
    first(
        units_scoped(program, &program.families[f].units),
        family_ranked(program, ranking, f),
        units_typed(program, &program.families[f].units),
    )
}
