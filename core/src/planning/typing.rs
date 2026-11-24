//! The premises of typing of terms (`CORE.md` 6.3).

use crate::ir::program::{
    Application, Argument, Branch, Definition, Each, MeasureType, Node, Owned, Parameter, Path,
    Program, Provider, Root, Scope, Term, Ty, Variable,
};
use crate::ir::queries::{
    field_count, field_type, find_argument, find_field, scope_at, valid_definition, variable_count,
};
use crate::ir::types::{
    base_measure, element_fits, fits, fits_in, has_instance, is, is_free, is_instance, is_item_of,
    is_range, is_row, is_subset, is_text, is_well_formed, list_fits, owned_fits, units_fit, Kind,
    Within,
};
use crate::math::calendar::{is_valid_date, is_valid_time};
use crate::math::rationals::is_exact;
use crate::planning::operands::{
    has_kind, has_type, magnitude_typed, operand_is_instance, operator_typed, primitive_typed,
    quantity_typed, sized_typed,
};
use crate::planning::paths::{root_label, spells};
use crate::planning::scopes::parameter_at;
use crate::vectors::all;

fn own_typed(program: &Program, scope: Scope, x: usize, ty: &Ty) -> bool {
    match scope {
        Scope::Definition(d) => {
            parameter_at(program, scope, x)
                && fits(&program.definitions[d].parameters[x].declared, ty)
        }
        _ => false,
    }
}

fn read_typed(program: &Program, scope: usize, l: usize, ty: &Ty) -> bool {
    match valid_definition(program, scope) {
        None => false,
        Some(d) => {
            l < field_count(&program.definitions[d])
                && fits(field_type(&program.definitions[d], l), ty)
        }
    }
}

fn binder_typed(program: &Program, scope: usize, k: usize, ty: &Ty) -> bool {
    k < variable_count(program, scope) && fits(&program.variables[scope][k].declared, ty)
}

fn own_instance_typed(program: &Program, scope: usize, ty: &Ty) -> bool {
    match valid_definition(program, scope) {
        None => false,
        Some(d) => has_instance(ty, d),
    }
}

fn implicit_typed(program: &Program, g: usize, ty: &Ty) -> bool {
    g < program.implicits.len() && fits(&program.implicits[g].declared, ty)
}

fn same_label_from(a: &[usize], from: usize, b: &[usize], i: usize) -> bool {
    a[from + i] == b[i]
}

/// The last labels of the first are the second.
fn ends_with(a: &[usize], from: usize, b: &[usize]) -> bool {
    all(b.len(), |i| same_label_from(a, from, b, i))
}

/// The path is the term and then the labels (6.3, projection).
fn joins_labels(program: &Program, e: usize, labels: &[usize], path: &Path) -> bool {
    labels.len() <= path.labels.len()
        && ends_with(&path.labels, path.labels.len() - labels.len(), labels)
        && spells(program, e, path, path.labels.len() - labels.len())
}

/// The path is the term, then the label and the labels.
fn joins_label(program: &Program, e: usize, label: usize, labels: &[usize], path: &Path) -> bool {
    labels.len() < path.labels.len()
        && ends_with(&path.labels, path.labels.len() - labels.len(), labels)
        && path.labels[path.labels.len() - labels.len() - 1] == label
        && spells(program, e, path, path.labels.len() - labels.len() - 1)
}

/// The path is the term and then the path of a definition (6.3, projection).
fn joins(program: &Program, e: usize, definition: &Definition, inner: &Path, path: &Path) -> bool {
    match inner.root {
        Root::Own => joins_labels(program, e, &inner.labels, path),
        _ => match root_label(definition, inner.root) {
            None => false,
            Some(label) => joins_label(program, e, label, &inner.labels, path),
        },
    }
}

fn lifted_path_fits(
    program: &Program,
    e: usize,
    definition: &Definition,
    inner: &Path,
    owned: &Owned,
) -> bool {
    match owned {
        Owned::None => false,
        Owned::Several => true,
        Owned::By(path) => {
            is_subset(&inner.definitions, &path.definitions)
                && joins(program, e, definition, inner, path)
        }
    }
}

fn lifted_owned_fits(
    program: &Program,
    e: usize,
    definition: &Definition,
    inner: &Owned,
    owned: &Owned,
) -> bool {
    match inner {
        Owned::By(path) => lifted_path_fits(program, e, definition, path, owned),
        _ => owned_fits(inner, owned),
    }
}

fn lifted_measure_fits(
    program: &Program,
    e: usize,
    definition: &Definition,
    inner: &MeasureType,
    ty: &Ty,
) -> bool {
    match base_measure(&ty.base) {
        None => false,
        Some(m) => {
            units_fit(inner, m) && lifted_owned_fits(program, e, definition, &inner.owned, &m.owned)
        }
    }
}

/// The type of a field, read in an instance that a term is, fits (6.3, projection).
fn lifted_fits(program: &Program, e: usize, definition: &Definition, inner: &Ty, ty: &Ty) -> bool {
    match base_measure(&inner.base) {
        None => fits(inner, ty) && !is_row(ty),
        Some(m) => {
            list_fits(inner.list, ty.list)
                && is_range(&inner.base) == is_range(&ty.base)
                && lifted_measure_fits(program, e, definition, m, ty)
        }
    }
}

fn label_typed(
    program: &Program,
    e: usize,
    definition: &Definition,
    label: usize,
    ty: &Ty,
) -> bool {
    match find_field(definition, label) {
        None => false,
        Some(l) => lifted_fits(program, e, definition, field_type(definition, l), ty),
    }
}

fn field_typed(
    program: &Program,
    e: usize,
    definitions: &[usize],
    label: usize,
    ty: &Ty,
    i: usize,
) -> bool {
    definitions[i] < program.definitions.len()
        && label_typed(program, e, &program.definitions[definitions[i]], label, ty)
}

fn fields_typed(program: &Program, e: usize, definitions: &[usize], label: usize, ty: &Ty) -> bool {
    all(definitions.len(), |i| {
        field_typed(program, e, definitions, label, ty, i)
    })
}

fn is_veto_term(node: &Node) -> bool {
    matches!(&node.term, Term::Veto(_, _))
}

fn is_veto_at(program: &Program, e: usize) -> bool {
    e < program.terms.len() && is_veto_term(&program.terms[e])
}

/// 6.3: a literal argument has the type, and so has another when the type says the same in every
/// instance. A veto has no value. No row parameter is bound.
fn argument_fits(program: &Program, argument: Argument, declared: &Ty) -> bool {
    !is_row(declared)
        && ((has_type(program, argument.term, declared) && (argument.literal || is_free(declared)))
            || is_veto_at(program, argument.term))
}

fn argument_typed(
    program: &Program,
    callee: &Definition,
    arguments: &[Argument],
    i: usize,
) -> bool {
    arguments[i].parameter < callee.parameters.len()
        && argument_fits(
            program,
            arguments[i],
            &callee.parameters[arguments[i].parameter].declared,
        )
}

fn arguments_typed(program: &Program, callee: &Definition, arguments: &[Argument]) -> bool {
    all(arguments.len(), |i| {
        argument_typed(program, callee, arguments, i)
    })
}

fn provider_typed(program: &Program, providers: &[Provider], i: usize) -> bool {
    providers[i].implicit < program.implicits.len()
        && has_type(
            program,
            providers[i].term,
            &program.implicits[providers[i].implicit].declared,
        )
}

pub fn providers_typed(program: &Program, providers: &[Provider]) -> bool {
    all(providers.len(), |i| provider_typed(program, providers, i))
}

/// 6.4, rule 6: a parameter of an instance type has a default term, or is bound.
pub fn is_provided(parameter: &Parameter, bound: bool) -> bool {
    bound || parameter.default.is_some() || !is_instance(&parameter.declared)
}

fn parameter_provided(callee: &Definition, arguments: &[Argument], i: usize) -> bool {
    is_provided(&callee.parameters[i], find_argument(arguments, i).is_some())
}

pub fn all_provided(callee: &Definition, arguments: &[Argument]) -> bool {
    all(callee.parameters.len(), |i| {
        parameter_provided(callee, arguments, i)
    })
}

fn apply_typed(program: &Program, application: &Application, ty: &Ty) -> bool {
    application.definition < program.definitions.len()
        && has_instance(ty, application.definition)
        && arguments_typed(
            program,
            &program.definitions[application.definition],
            &application.arguments,
        )
        && all_provided(
            &program.definitions[application.definition],
            &application.arguments,
        )
        && providers_typed(program, &application.providers)
}

fn operand_boolean(program: &Program, operands: &[usize], i: usize) -> bool {
    has_kind(program, operands[i], Kind::Boolean)
}

fn operands_boolean(program: &Program, operands: &[usize]) -> bool {
    all(operands.len(), |i| operand_boolean(program, operands, i))
}

fn branch_typed(program: &Program, branches: &[Branch], ty: &Ty, i: usize) -> bool {
    has_kind(program, branches[i].condition, Kind::Boolean)
        && has_type(program, branches[i].body, ty)
}

fn branches_typed(program: &Program, branches: &[Branch], ty: &Ty) -> bool {
    all(branches.len(), |i| branch_typed(program, branches, ty, i))
}

fn item_typed(program: &Program, elements: &[usize], ty: &Ty, i: usize) -> bool {
    elements[i] < program.terms.len() && is_item_of(&program.terms[elements[i]].ty, ty)
}

fn items_typed(program: &Program, elements: &[usize], ty: &Ty) -> bool {
    all(elements.len(), |i| item_typed(program, elements, ty, i))
}

/// 6.3: a list literal.
fn list_typed(program: &Program, elements: &[usize], ty: &Ty) -> bool {
    fits_in(elements.len(), ty.list) && items_typed(program, elements, ty)
}

fn variable_typed(outer: &[Variable], inner: &[Variable], k: usize) -> bool {
    k < inner.len() && fits(&outer[k].declared, &inner[k].declared)
}

/// The variables of a scope have the types of those of another.
fn variables_typed(outer: &[Variable], inner: &[Variable]) -> bool {
    all(outer.len(), |k| variable_typed(outer, inner, k))
}

fn last_typed(list: &Ty, inner: &[Variable]) -> bool {
    !inner.is_empty() && element_fits(list, &inner[inner.len() - 1].declared)
}

fn scope_variables(program: &Program, scope: usize) -> &[Variable] {
    &program.variables[scope]
}

fn body_typed(program: &Program, list: &Ty, outer: usize, scope: usize) -> bool {
    outer < program.variables.len()
        && scope < program.variables.len()
        && variables_typed(
            scope_variables(program, outer),
            scope_variables(program, scope),
        )
        && last_typed(list, scope_variables(program, scope))
}

fn each_typed(program: &Program, node: &Node, each: Each) -> bool {
    each.list < program.terms.len()
        && each.body < program.terms.len()
        && program.terms[each.list].ty.list.is_some()
        && body_typed(
            program,
            &program.terms[each.list].ty,
            node.scope,
            each.scope,
        )
        && operator_typed(
            program,
            each.operator,
            &program.terms[each.list].ty,
            each.body,
            &node.ty,
        )
}

/// 6.3: `first` and `last`.
fn end_typed(program: &Program, list: usize, ty: &Ty) -> bool {
    list < program.terms.len() && element_fits(&program.terms[list].ty, ty)
}

fn scope_fields(program: &Program, scope: usize) -> usize {
    match valid_definition(program, scope) {
        None => 0,
        Some(d) => field_count(&program.definitions[d]),
    }
}

/// What a type is well formed in, in a scope.
pub fn within(program: &Program, scope: usize) -> Within<'_> {
    Within {
        count: program.definitions.len(),
        families: &program.families,
        definition: valid_definition(program, scope),
        fields: scope_fields(program, scope),
        variables: variable_count(program, scope),
    }
}

/// 6.3, for one term: it has the type it is written with.
pub fn is_typed(program: &Program, e: usize) -> bool {
    let node = &program.terms[e];
    is_well_formed(&node.ty, within(program, node.scope)) && term_typed(program, node)
}

fn term_typed(program: &Program, node: &Node) -> bool {
    match &node.term {
        Term::Boolean(_) => is(&node.ty, Kind::Boolean),
        Term::Number(q) => is(&node.ty, Kind::Number) && is_exact(q),
        Term::Ratio(q) => is(&node.ty, Kind::Ratio) && is_exact(q),
        Term::Parameter(x) => own_typed(program, scope_at(program, node.scope), *x, &node.ty),
        Term::Read(l) => read_typed(program, node.scope, *l, &node.ty),
        Term::Given(x) => own_typed(program, scope_at(program, node.scope), *x, &node.ty),
        Term::Binder(k) => binder_typed(program, node.scope, *k, &node.ty),
        Term::Implicit(g) => implicit_typed(program, *g, &node.ty),
        Term::Project(a, label, definitions) => {
            operand_is_instance(program, *a, definitions)
                && fields_typed(program, *a, definitions, *label, &node.ty)
        }
        Term::Apply(application) => apply_typed(program, application, &node.ty),
        Term::Primitive(operator, operands) => {
            primitive_typed(program, *operator, operands, &node.ty)
        }
        Term::Junction(_, operands) => {
            is(&node.ty, Kind::Boolean) && operands_boolean(program, operands)
        }
        Term::Choose(default, branches) => {
            has_type(program, *default, &node.ty) && branches_typed(program, branches, &node.ty)
        }
        Term::Veto(_, _) => true,
        Term::Probe(a) => is(&node.ty, Kind::Boolean) && *a < program.terms.len(),
        Term::List(elements) => list_typed(program, elements, &node.ty),
        Term::Each(each) => each_typed(program, node, *each),
        Term::End(_, list) => end_typed(program, *list, &node.ty),
        Term::Own => own_instance_typed(program, node.scope, &node.ty),
        Term::Quantity(q) => quantity_typed(program, q, &node.ty),
        Term::Magnitude(m) => magnitude_typed(program, *m, &node.ty),
        Term::Sized(operator, operands, sizing) => {
            sized_typed(program, *operator, operands, *sizing, &node.ty)
        }
        Term::Text(text) => is(&node.ty, Kind::Text) && is_text(text),
        Term::Date(d) => is(&node.ty, Kind::Date) && is_valid_date(d.date),
        Term::Time(t) => is(&node.ty, Kind::Time) && is_valid_time(t.time),
        Term::Instant => is(&node.ty, Kind::Date),
    }
}
