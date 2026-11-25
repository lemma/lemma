//! Questions about a program (`CORE.md` 5).

use crate::ir::program::{Argument, Definition, Operator, Program, Scope, Ty};
use crate::math::loops::find_first;

/// The definition whose instance the frames of a scope have.
pub fn definition_of(scope: Scope) -> Option<usize> {
    match scope {
        Scope::Root => None,
        Scope::Definition(d) => Some(d),
        Scope::Provider(d) => Some(d),
        Scope::Predicate(d, _) => Some(d),
        Scope::Body(_, d) => Some(d),
    }
}

/// The definition of a scope, when it is one of the program.
pub fn valid_definition(program: &Program, scope: usize) -> Option<usize> {
    if scope < program.scopes.len() {
        below(
            definition_of(program.scopes[scope]),
            program.definitions.len(),
        )
    } else {
        None
    }
}

fn below(d: Option<usize>, count: usize) -> Option<usize> {
    if let Some(d) = d {
        if d < count {
            return Some(d);
        }
    }
    None
}

/// The number of fields of a definition.
pub fn field_count(definition: &Definition) -> usize {
    definition.parameters.len() + definition.outlets.len()
}

/// The term of a field.
pub fn field_term(definition: &Definition, l: usize) -> usize {
    if l < definition.parameters.len() {
        definition.parameters[l].term
    } else {
        definition.outlets[l - definition.parameters.len()].body
    }
}

/// The label of a field.
pub fn field_label(definition: &Definition, l: usize) -> usize {
    if l < definition.parameters.len() {
        definition.parameters[l].label
    } else {
        definition.outlets[l - definition.parameters.len()].label
    }
}

/// The type of a field.
pub fn field_type(definition: &Definition, l: usize) -> &Ty {
    if l < definition.parameters.len() {
        &definition.parameters[l].declared
    } else {
        &definition.outlets[l - definition.parameters.len()].declared
    }
}

/// The field of a definition with a label.
pub fn find_field(definition: &Definition, label: usize) -> Option<usize> {
    find_first(field_count(definition), |l| field_at(definition, label, l))
}

fn field_at(definition: &Definition, label: usize, l: usize) -> Option<usize> {
    if field_label(definition, l) == label {
        Some(l)
    } else {
        None
    }
}

/// The number of the variables of a scope.
pub fn variable_count(program: &Program, scope: usize) -> usize {
    if scope < program.variables.len() {
        program.variables[scope].len()
    } else {
        0
    }
}

pub fn scope_at(program: &Program, scope: usize) -> Scope {
    if scope < program.scopes.len() {
        program.scopes[scope]
    } else {
        Scope::Root
    }
}

/// The argument that binds a parameter.
pub fn find_argument(arguments: &[Argument], x: usize) -> Option<Argument> {
    find_first(arguments.len(), |i| argument_at(arguments, x, i))
}

fn argument_at(arguments: &[Argument], x: usize, i: usize) -> Option<Argument> {
    if arguments[i].parameter == x {
        Some(arguments[i])
    } else {
        None
    }
}

pub fn is_comparison(operator: Operator) -> bool {
    matches!(
        operator,
        Operator::Less | Operator::AtMost | Operator::Greater | Operator::AtLeast | Operator::Is
    )
}
