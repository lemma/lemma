//! The size of a program (`CORE.md` 6.6).

use crate::ir::program::{Definition, Node, Parameter, Program, Term, Ty};
use crate::ir::types::{base_measure, length};
use crate::math::loops::all;

/// The greatest number of terms, of scopes, of definitions, of implicits, and of the parts of a
/// term or a definition (6.6).
pub const SIZE: usize = 1_048_576;

fn is_type_sized(ty: &Ty) -> bool {
    match base_measure(&ty.base) {
        None => length(ty) <= SIZE,
        Some(m) => length(ty) <= SIZE && m.units.len() <= SIZE,
    }
}

fn is_term_sized(terms: &[Node], e: usize) -> bool {
    match &terms[e].term {
        Term::Sized(_, operands, _) => operands.len() <= SIZE,
        Term::Primitive(_, operands) => operands.len() <= SIZE,
        Term::Junction(_, operands) => operands.len() <= SIZE,
        Term::Choose(_, branches) => branches.len() <= SIZE,
        Term::List(elements) => elements.len() <= SIZE,
        _ => true,
    }
}

fn is_node_sized(terms: &[Node], e: usize) -> bool {
    is_term_sized(terms, e) && is_type_sized(&terms[e].ty)
}

fn are_terms_sized(terms: &[Node]) -> bool {
    all(terms.len(), |e| is_node_sized(terms, e))
}

fn is_parameter_sized(parameters: &[Parameter], x: usize) -> bool {
    parameters[x].predicates.len() <= SIZE
}

fn are_parameters_sized(parameters: &[Parameter]) -> bool {
    all(parameters.len(), |x| is_parameter_sized(parameters, x))
}

fn is_definition_sized(definitions: &[Definition], d: usize) -> bool {
    definitions[d].parameters.len() <= SIZE
        && definitions[d].outlets.len() <= SIZE
        && are_parameters_sized(&definitions[d].parameters)
}

fn are_definitions_sized(definitions: &[Definition]) -> bool {
    all(definitions.len(), |d| is_definition_sized(definitions, d))
}

pub fn is_sized(program: &Program) -> bool {
    program.terms.len() <= SIZE
        && program.scopes.len() <= SIZE
        && program.definitions.len() <= SIZE
        && program.implicits.len() <= SIZE
        && program.families.len() <= SIZE
        && are_terms_sized(&program.terms)
        && are_definitions_sized(&program.definitions)
}
