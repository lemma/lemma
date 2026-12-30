//! Build a graph of occurrences before interning expressions. A use argument
//! precedes both its application and the given it seals. Names and projections
//! depend on the precise member of the selected instance.
use super::{
    error,
    instances::{self, definitions, Instances},
    resolve::{inherited_fallback, span, Scope},
    Error,
};
use crate::compiler::parsing::{
    arena::ExprId, ArithmeticComputation, DataValue, ExpressionKind, ParentType, ParsedValue,
    PrimitiveKind, Reference, UsesBindingRhs,
};
use crate::runtime::{
    ir::syntax::{Elem, Meas, Op},
    math::{
        naturals::from_u128,
        rationals::{ratio, Rational},
    },
};
use crate::runtime::{Artifact, Span};
use crate::DiagnosticKind as Code;
use std::collections::BTreeMap;

pub(crate) mod branch_units;
mod calendar;
mod cells;
mod checks;
mod dates;
mod demand;
pub(crate) mod display;
mod numbered;
use display::Format;
pub(super) mod evidence;
pub(crate) mod formulas;
mod globals;
pub(super) mod history;
mod keys;
mod rounding;
mod row_units;
pub(crate) mod string_distance;
mod units;
mod vetoes;
pub(super) use evidence::build as emit;
pub(crate) use units::builtin_ratio_factor;
type MemberId = (usize, usize);
/// An application of a row, its labels and its arguments.
type RowApplication = (usize, Vec<usize>, Vec<usize>);
pub(super) type Bounds = BTreeMap<MemberId, Option<Vec<crate::compiler::Bound>>>;

enum Form {
    Boolean(bool),
    Text(Vec<u32>),
    Choose,
    Selection(Vec<usize>, usize),
    Uncovered(Vec<usize>),
    Across(Vec<usize>, usize),
    Append,
    Range,
    Endpoint(crate::compiler::parsing::RangeBound),
    Contains(usize),
    Required,
    IsVeto,
    Compare(usize, Op),
    WidthCheck(usize, Op),
    Junction(crate::compiler::parsing::LogicalConnective),
    Number(Rational),
    SelfInstance(usize),
    Unit(usize),
    NamedUnit(units::Unit),
    Compound(usize, Vec<(units::Unit, i64)>),
    Cast(usize),
    CastReadsUnit(usize),
    Date,
    Time,
    AsTime(usize),
    DateCount,
    Additive(usize, Op),
    Shift(Op),
    Calendar(
        usize,
        crate::compiler::parsing::DateCalendarKind,
        crate::compiler::parsing::CalendarPeriodUnit,
    ),
    Violation(usize, usize),
    BooleanViolation(usize),
    DateViolation,
    Rows(MemberId),
    Items(Elem),
    AddedItems(usize),
    Binder(usize, usize),
    Sum,
    Product,
    Filter,
    Sort(bool),
    Top,
    Any,
    All,
    Unique(usize, Vec<usize>),
    Index(usize, Vec<usize>),
    Lookup,
    Find,
    First,
    Last,
    Map,
    Argument(MemberId),
    Primitive(Op),
    Name(MemberId),
    Projection(MemberId),
    Given(MemberId, Option<Elem>),
    Application(usize, usize, Vec<usize>),
}

struct RowCopy {
    template: usize,
    instance: usize,
    source: usize,
}

struct Occurrence {
    at: Span,
    form: Form,
    parts: Vec<usize>,
}

#[derive(Default)]
pub(super) struct Graph {
    measures: units::Measures,
    bare_rounding: BTreeMap<usize, rounding::Bare>,
    cast_sources: BTreeMap<
        usize,
        (
            std::sync::Arc<crate::compiler::parsing::Expression>,
            crate::compiler::parsing::arena::ExprId,
        ),
    >,
    pub(super) bounds: Bounds,
    pub(super) element_bounds: Bounds,
    /// Size guards shared by the full and key-only views of a recursive lookup.
    keyed_sizes: BTreeMap<MemberId, usize>,
    formats: BTreeMap<usize, std::sync::Arc<Format>>,
    durations: std::collections::BTreeSet<MemberId>,
    duration_items: std::collections::BTreeSet<usize>,
    times: std::collections::BTreeSet<MemberId>,
    time_items: std::collections::BTreeSet<usize>,
    messages: BTreeMap<String, usize>,
    history_rules: BTreeMap<usize, String>,
    row_versions: BTreeMap<usize, Vec<usize>>,
    nested_copies: BTreeMap<MemberId, RowCopy>,
    local_bindings: std::collections::BTreeSet<MemberId>,
    clocks: BTreeMap<usize, usize>,
    row_supplied: BTreeMap<MemberId, usize>,
    written_units: BTreeMap<(usize, usize, usize), usize>,
    amount_bindings: std::collections::BTreeSet<MemberId>,
    /// Bindings of an amount to a field without its unit.
    unit_errors: Vec<Error>,
    amount_checks: Vec<(MemberId, MemberId, Span)>,
    amount_copies: Vec<units::AmountCopy>,
    amount_sources: BTreeMap<(usize, usize, usize, usize), (usize, usize)>,
    local_amounts: BTreeMap<MemberId, units::LocalAmount>,
    parents: BTreeMap<MemberId, Vec<checks::ParentCheck>>,
    indexes: BTreeMap<MemberId, usize>,
    checked_self_lists: BTreeMap<usize, MemberId>,
    about: BTreeMap<MemberId, usize>,
    extra: BTreeMap<usize, BTreeMap<usize, String>>,
    arguments: Vec<(MemberId, usize)>,
    nodes: Vec<Occurrence>,
    roots: BTreeMap<MemberId, usize>,
    copied_lists: BTreeMap<MemberId, usize>,
    literal_keys: Vec<keys::LiteralKeys>,
    range_checks: Vec<checks::RangeChecks>,
    key_options: BTreeMap<MemberId, Vec<usize>>,
    choices: BTreeMap<MemberId, display::Choices>,
    written: BTreeMap<(usize, String), usize>,
    sealed_rows: Vec<(usize, String)>,
    row_casts: Vec<row_units::RowCast>,
    row_types: Vec<row_units::RowType>,
    /// Members that a recursive spec gives to the rows of its own list, with that list.
    dictating: Vec<(MemberId, usize, Span)>,
    numbered: numbered::Writes,
    row_names: BTreeMap<usize, BTreeMap<usize, String>>,
    selected_row_names: BTreeMap<String, String>,
    row_references: BTreeMap<(usize, usize, usize), usize>,
    bindings: BTreeMap<MemberId, usize>,
    forwards: BTreeMap<MemberId, Vec<(usize, usize)>>,
    row_assignments: BTreeMap<MemberId, (MemberId, usize)>,
    /// Marker that an application passes when it fills a path of its row.
    row_seals: BTreeMap<(usize, String), usize>,
    /// Application, position in its arguments, and corresponding entry in arguments.
    row_defaults: Vec<(usize, usize, usize)>,
    default_ports: BTreeMap<MemberId, usize>,
    row_inherited: BTreeMap<MemberId, usize>,
    row_amount_labels: BTreeMap<MemberId, usize>,
    row_overrides: BTreeMap<MemberId, (usize, usize)>,
    book_assignments: BTreeMap<(usize, usize, usize), (usize, usize)>,
    book_overrides: BTreeMap<MemberId, (usize, usize)>,
    /// Members that are always a veto, with their declaration.
    polymorphic: BTreeMap<MemberId, Span>,
    /// A node with the type that the first reader of such a member gives it.
    veto_types: BTreeMap<MemberId, usize>,
    book_declarations: BTreeMap<(usize, String), MemberId>,
    /// The list of a global that each shared list input fills.
    book_rows: BTreeMap<MemberId, MemberId>,
    /// The label of a shared input in the storage of a calculated scope.
    storage_inputs: BTreeMap<MemberId, usize>,
    // List member -> (child input, immediate owner member) in source order.
    row_wiring: BTreeMap<MemberId, Vec<(usize, usize)>>,
    book_defaults: BTreeMap<MemberId, usize>,
    book_bindings: BTreeMap<(usize, usize, usize), usize>,
    clock_offsets: BTreeMap<usize, usize>,
    unit_choices: BTreeMap<MemberId, branch_units::Choice>,
    /// The members that hold the rows which rules select in place.
    selected: BTreeMap<usize, String>,
    selection_keys: BTreeMap<usize, usize>,
    selection_window: Option<(u64, u64)>,
    inherited_reads: BTreeMap<usize, (usize, String, Vec<usize>)>,
    /// Reads of one member in rows of several specs, with its path and owners.
    shared_reads: BTreeMap<usize, (String, Vec<usize>)>,
}

// A fallback can change the value supplied by an application. Only the
// constraints on the caller's input are part of its declared interface.
fn check_constraints(
    scopes: &[Scope],
    caller: usize,
    first: MemberId,
    other: MemberId,
    at: &Span,
) -> Result<(), Error> {
    use crate::compiler::parsing::TypeConstraintCommand;
    let constraints = |(owner, label): MemberId| {
        let DataValue::Definition { constraints, .. } = &scopes[owner].spec.data[label].value
        else {
            unreachable!("BUG: a resolved input has a data definition")
        };
        constraints
            .iter()
            .flatten()
            .filter(|c| {
                !matches!(
                    c.command,
                    TypeConstraintCommand::Default
                        | TypeConstraintCommand::Add
                        | TypeConstraintCommand::Suggest
                )
            })
            .map(|c| (c.command, &c.args))
    };
    if constraints(first).ne(constraints(other)) {
        let name = &scopes[first.0].spec.data[first.1].reference.name;
        return Err(error(
            Code::IncompatibleVersions,
            at,
            format!(
                "{} requires common constraints on {name} across {} and {}",
                scopes[caller].identity(),
                scopes[first.0].identity(),
                scopes[other.0].identity()
            ),
        ));
    }
    Ok(())
}

// Each command adds one lexical binder only around its body. The operand,
// lookup keys and top count remain in the surrounding scope.
struct ListBinder<'a> {
    rule: &'a str,
    parent: Option<usize>,
    operand: usize,
    row: Option<(Vec<usize>, &'a str)>,
    qualifier: &'a [String],
}

impl<'a> ListBinder<'a> {
    /// The row definition when all rows have one spec. A unit that a list names
    /// belongs to the spec of its rows.
    fn one_spec(&self, scopes: &[Scope]) -> Option<(usize, &'a str)> {
        let (rows, name) = self.row.as_ref()?;
        (!instances::mixed(scopes, rows)).then_some((rows[0], *name))
    }
}

/// The names inside the list commands around an expression.
struct RowNames<'a> {
    scopes: &'a [Scope<'a>],
    d: usize,
    binders: &'a [ListBinder<'a>],
    context: Option<usize>,
    at: &'a Span,
}

impl instances::Names for RowNames<'_> {
    fn field(&self, path: &Reference) -> Result<Option<instances::Field>, Error> {
        let field = row_field(
            self.scopes,
            self.d,
            self.binders,
            self.context,
            path,
            self.at,
        )?;
        Ok(field.map(|FieldRead { rows, path, .. }| instances::Field { rows, path }))
    }
}

/// The instances of an expression inside the list commands around it.
fn known_instances(
    lists: &mut instances::Expressions,
    binders: &[ListBinder],
    context: Option<usize>,
    id: ExprId,
    at: &Span,
) -> Result<Option<Instances>, Error> {
    let mut names = RowNames {
        scopes: lists.scopes,
        d: lists.d,
        binders,
        context,
        at,
    };
    lists.at(id, at, &mut names)
}

/// The definitions that an instance can have.
struct Versions {
    definitions: Vec<usize>,
    /// The spec that reads instances of several specs.
    user: Option<usize>,
}

impl Versions {
    /// The versions of one use.
    fn of(definitions: Vec<usize>) -> Self {
        Versions {
            definitions,
            user: None,
        }
    }
}

/// Where a named row is written.
struct Placement<'a> {
    /// The instance that receives the row and its import, if another spec writes it.
    caller: Option<(usize, MemberId)>,
    /// The lists that the row holds, by label.
    lists: &'a BTreeMap<usize, usize>,
    /// The fields that the list or the spec around the row fills.
    dictated: &'a [Reference],
}

/// The list that receives named rows.
struct NamedRows {
    /// The spec that writes the names.
    parent: usize,
    /// Its import, if the list belongs to another instance.
    site: Option<MemberId>,
    list: MemberId,
    row: usize,
    /// The number of rows before them.
    first: usize,
}

/// What a recursive spec gives a row of its own list.
#[derive(Default)]
struct Dictated {
    paths: Vec<Reference>,
    /// The arguments, by label.
    values: Vec<(usize, usize)>,
}

/// A written row that holds lists, for the values it gives to their rows.
struct Around {
    instance: usize,
    /// What the template of its own list gives it. The row cannot read this itself.
    template: Option<BTreeMap<usize, usize>>,
}

struct FieldRead {
    operand: usize,
    depth: usize,
    /// The row definitions that the list can hold.
    rows: Vec<usize>,
    path: Reference,
}

/// Whether every name of the path exists, starting at a member of `owner`.
fn resolves(scopes: &[Scope], owner: usize, path: &Reference) -> bool {
    let mut owners = vec![owner];
    for part in &path.segments {
        let mut next = Vec::new();
        for owner in owners {
            let scope = &scopes[owner];
            let Some(label) = scope.labels.get(part.as_str()) else {
                continue;
            };
            if let Some(versions) = scope.alternatives.get(label) {
                next.extend(versions.iter().map(|&(_, version)| version));
            } else {
                next.extend(
                    scope
                        .children
                        .get(label)
                        .into_iter()
                        .chain(scope.row_results.get(label).into_iter().flatten()),
                );
            }
        }
        owners = next;
    }
    owners
        .iter()
        .any(|&owner| scopes[owner].labels.contains_key(path.name.as_str()))
}

/// Whether the path exists in every row that a list can hold.
fn resolves_in(scopes: &[Scope], rows: &[usize], path: &Reference) -> bool {
    definitions(scopes, rows)
        .iter()
        .all(|&row| resolves(scopes, row, path))
}

/// Read a path that starts with the name of a list as a field of its row.
/// The name can also be a member of a row or of the spec, or name the row of
/// another list. The outer option is `None` when no list has the name.
fn list_field(
    scopes: &[Scope],
    d: usize,
    binders: &[ListBinder],
    mut context: Option<usize>,
    reference: &Reference,
    at: &Span,
) -> Result<Option<Option<FieldRead>>, Error> {
    let Some(head) = reference.segments.first() else {
        return Ok(None);
    };
    let mut named = Vec::new();
    let mut members = Vec::new();
    let mut inner = false;
    let mut depth = 0;
    while let Some(index) = context {
        let binding = &binders[index];
        if let Some((rows, name)) = &binding.row {
            let name = *name;
            let field = |skip: usize| FieldRead {
                operand: binding.operand,
                depth,
                rows: rows.clone(),
                path: Reference {
                    segments: reference.segments[skip..].to_vec(),
                    name: reference.name.clone(),
                },
            };
            let prefix = binding.qualifier.len();
            let full = reference.segments.starts_with(binding.qualifier)
                && reference
                    .segments
                    .get(prefix)
                    .is_some_and(|part| part == name);
            if full {
                named.push(field(prefix + 1));
            }
            // An outer list can be written in full, so its short name gives
            // way to the only name of an inner list.
            if prefix != 0 && head == name && !inner {
                named.push(field(1));
            }
            inner |= full;
            members.push(field(0));
        }
        depth += 1;
        context = binding.parent;
    }
    if named.is_empty() {
        return Ok(None);
    }
    let valid = |field: &FieldRead| resolves_in(scopes, &field.rows, &field.path);
    let first = named.iter().position(valid);
    let member = members.iter().position(valid);
    let count = named.iter().chain(&members).filter(|f| valid(f)).count()
        + usize::from(resolves(scopes, d, reference));
    if count > 1 {
        return Err(error(
            Code::AmbiguousProperty,
            at,
            format!("qualify ambiguous row field {reference}"),
        ));
    }
    Ok(Some(match (first, member) {
        (Some(i), _) => Some(named.swap_remove(i)),
        (_, Some(i)) => Some(members.swap_remove(i)),
        _ if count == 1 => None,
        // Report what the row of the innermost list lacks.
        _ => Some(named.swap_remove(0)),
    }))
}

/// The definitions of the instance that a member holds.
pub(super) fn instances_of(scope: &Scope, label: usize) -> Vec<usize> {
    if let Some(versions) = scope.alternatives.get(&label) {
        return versions.iter().map(|&(_, v)| v).collect();
    }
    scope
        .children
        .get(&label)
        .map(|&child| vec![child])
        .or_else(|| scope.row_results.get(&label).cloned())
        .unwrap_or_default()
}

fn row_field(
    scopes: &[Scope],
    d: usize,
    binders: &[ListBinder],
    mut context: Option<usize>,
    reference: &Reference,
    at: &Span,
) -> Result<Option<FieldRead>, Error> {
    if let Some(field) = list_field(scopes, d, binders, context, reference, at)? {
        return Ok(field);
    }
    let head = reference
        .segments
        .first()
        .unwrap_or(&reference.name)
        .as_str();
    let mut depth = 0;
    let mut found = None;
    let mut ambiguous = false;
    while let Some(index) = context {
        let binding = &binders[index];
        if let Some((rows, _)) = &binding.row {
            let rows_with = definitions(scopes, rows);
            let mut has = rows_with
                .iter()
                .map(|&row| scopes[row].labels.contains_key(head));
            // A name that only some rows have is a row member when nothing else
            // has it. The read then reports the spec that lacks it.
            if has.clone().all(|has| has)
                || has.any(|has| has) && !scopes[d].labels.contains_key(head)
            {
                // Inside its own row aggregate the rule itself can only mean
                // the row member. Reading the enclosing rule would be a cycle.
                let recursive = reference.segments.is_empty() && head == binding.rule;
                ambiguous |= found.is_some() || (!recursive && scopes[d].labels.contains_key(head));
                found = Some(FieldRead {
                    operand: binding.operand,
                    depth,
                    rows: rows.clone(),
                    path: reference.clone(),
                });
            }
        }
        depth += 1;
        context = binding.parent;
    }
    if ambiguous {
        return Err(error(
            Code::AmbiguousProperty,
            at,
            format!("qualify ambiguous row field {head}"),
        ));
    }
    Ok(found)
}

// Follow ordinary imports only. Globals already share their inputs, and
// recursive child rows use the definition's own row storage.
pub(super) fn inherited_inputs(
    scopes: &[Scope],
    row: usize,
    bindings: impl Iterator<Item = Reference>,
    include_self_list: bool,
) -> Vec<(MemberId, Reference)> {
    let mut sealed: std::collections::HashSet<_> = bindings.collect();
    let mut inputs = Vec::new();
    let mut pending = vec![(row, Vec::new())];
    while let Some((owner, prefix)) = pending.pop() {
        let scope = &scopes[owner];
        for (field, data) in scope.spec.data.iter().enumerate() {
            if scope
                .open_fields
                .as_ref()
                .is_some_and(|open| !open.contains(&field))
            {
                continue;
            }
            let path = Reference {
                segments: prefix.clone(),
                name: data.reference.name.clone(),
            };
            if sealed.contains(&path) {
                continue;
            }
            match &data.value {
                DataValue::Definition { .. } => {
                    if include_self_list || scope.rows.get(&field) != Some(&owner) {
                        inputs.push(((owner, field), path));
                    }
                }
                DataValue::Import { bindings, .. } => {
                    let Some(&child) = scope.children.get(&field) else {
                        continue;
                    };
                    if scopes[child].global_alias.is_some() {
                        continue;
                    }
                    let mut nested = path.segments;
                    nested.push(path.name);
                    sealed.extend(bindings.iter().map(|binding| {
                        let mut relative = binding.path.clone();
                        relative.segments.splice(..0, nested.clone());
                        relative
                    }));
                    pending.push((child, nested));
                }
                DataValue::ImportList { .. } => unreachable!("BUG: a use selects one instance"),
            }
        }
    }
    inputs
}

/// Whether a recursive spec fills its own rows with values of the row around them.
fn reads_own_fields(scope: &Scope) -> bool {
    scope.recursive_template.is_some_and(|template| {
        let DataValue::Import { bindings, .. } = &scope.spec.data[template].value else {
            unreachable!("BUG: a recursive template is an import")
        };
        bindings
            .iter()
            .any(|binding| matches!(binding.rhs, UsesBindingRhs::References { .. }))
    })
}

fn input_type(base: &ParentType, at: &Span) -> Result<Elem, Error> {
    match base {
        ParentType::Primitive {
            primitive: PrimitiveKind::RatioRange,
        } => Ok(Elem::Range(crate::runtime::ir::syntax::RangeOf::Measure(
            Meas::Ratio,
        ))),
        ParentType::Primitive {
            primitive: PrimitiveKind::DateRange | PrimitiveKind::TimeRange,
        } => Ok(Elem::Range(crate::runtime::ir::syntax::RangeOf::Measure(
            Meas::Dimension(vec![(0, 1)]),
        ))),
        ParentType::Primitive {
            primitive: PrimitiveKind::NumberRange,
        } => Ok(Elem::Range(crate::runtime::ir::syntax::RangeOf::Number)),
        ParentType::Primitive {
            primitive: PrimitiveKind::Number,
        } => Ok(Elem::Number),
        ParentType::Primitive {
            primitive: PrimitiveKind::Ratio,
        } => Ok(Elem::Measure(Meas::Ratio)),
        ParentType::Primitive {
            primitive: PrimitiveKind::Boolean,
        } => Ok(Elem::Boolean),
        ParentType::Primitive {
            primitive: PrimitiveKind::Text,
        } => Ok(Elem::Text),
        ParentType::Primitive {
            primitive: PrimitiveKind::Date | PrimitiveKind::Time,
        } => Ok(dates::duration()),
        _ => Err(error(
            Code::IncompatibleDataTypes,
            at,
            "unsupported input data type",
        )),
    }
}
impl Graph {
    fn push(&mut self, at: &Span, form: Form, parts: Vec<usize>) -> usize {
        let id = self.nodes.len();
        self.nodes.push(Occurrence {
            at: at.clone(),
            form,
            parts,
        });
        id
    }

    fn literal(
        &mut self,
        scopes: &[Scope],
        d: usize,
        v: &ParsedValue,
        at: &Span,
    ) -> Result<usize, Error> {
        self.literal_in(scopes, d, None, v, at)
    }

    fn literal_in(
        &mut self,
        scopes: &[Scope],
        d: usize,
        imported: Option<(usize, usize)>,
        v: &ParsedValue,
        at: &Span,
    ) -> Result<usize, Error> {
        if let ParsedValue::Range(lo, hi) = v {
            let lo = self.literal_endpoint(scopes, d, imported, lo, at)?;
            let hi = self.literal_endpoint(scopes, d, imported, hi, at)?;
            return Ok(self.push(at, Form::Range, vec![lo, hi]));
        }
        self.literal_endpoint(scopes, d, imported, v, at)
    }

    fn literal_endpoint(
        &mut self,
        scopes: &[Scope],
        d: usize,
        imported: Option<(usize, usize)>,
        v: &ParsedValue,
        at: &Span,
    ) -> Result<usize, Error> {
        let n = match v {
            ParsedValue::Time(t) => {
                let micros = t.utc_micros();
                let value = self.push(
                    at,
                    Form::Number(crate::runtime::math::rationals::from_i64(micros)),
                    vec![],
                );
                let unit = self.duration_unit(d, at, 1);
                let id = self.push(at, Form::Time, vec![value, unit]);
                self.formats
                    .insert(id, Format::Time(t.timezone.clone()).into());
                return Ok(id);
            }
            ParsedValue::Range(..) => {
                return Err(error(
                    Code::InvalidRange,
                    at,
                    "a range endpoint must be a scalar",
                ))
            }
            ParsedValue::Boolean(v) => return Ok(self.push(at, Form::Boolean(v.into()), vec![])),
            ParsedValue::Text(v) => {
                return Ok(self.push(at, Form::Text(v.chars().map(u32::from).collect()), vec![]))
            }
            ParsedValue::Date(t) => {
                let date = crate::compiler::resolve::instant(t, at)?;
                let id = self.date(d, at, date);
                self.formats
                    .insert(id, Format::Date(t.granularity, t.timezone.clone()).into());
                return Ok(id);
            }
            ParsedValue::Number(n) => n,
            ParsedValue::NumberWithUnit(n, name) => {
                let owner = imported.map_or(d, |(owner, _)| owner);
                if let Some(factor) = self.ratio_factor(scopes, owner, name, at)? {
                    let magnitude = n.rational();
                    let crate::runtime::math::rationals::Exact::Value(q) =
                        crate::runtime::math::rationals::divide(&magnitude, &factor)
                    else {
                        return Err(error(
                            Code::ExactLimit,
                            at,
                            "the ratio exceeds the exact limit of 32768 bits",
                        ));
                    };
                    let value = self.push(at, Form::Number(q), vec![]);
                    let id = self.push(at, Form::Primitive(Op::ToRatio), vec![value]);
                    self.formats
                        .insert(id, Format::Ratio(name.clone(), factor).into());
                    return Ok(id);
                }
                let amount = self.push(at, Form::Number(n.rational()), vec![]);
                let unit = self.literal_unit(
                    scopes,
                    owner,
                    imported.map(|(_, receiver)| receiver),
                    name,
                    at,
                )?;
                let id = self.push(at, Form::Primitive(Op::Mul), vec![amount, unit]);
                self.amount_format(scopes, d, id, name, unit);
                return Ok(id);
            }
        };
        let q = n.rational();
        Ok(self.push(at, Form::Number(q), vec![]))
    }

    fn reference(
        &mut self,
        scopes: &[Scope],
        d: usize,
        r: &Reference,
        at: &Span,
    ) -> Result<usize, Error> {
        // An option copies the import. Its bindings and selector still belong
        // to the declaration enclosing the list, even when a row has a namesake.
        if let Some(list) = scopes[d].variant_list {
            let parent = scopes[d].parent.expect("BUG: spec list has an owner");
            let arg = if r.name == "now" && r.segments.is_empty() {
                self.clock(scopes, parent, at)
            } else {
                self.path(scopes, parent, r, at, None)?
            };
            return Ok(self.variant_argument(scopes, d, parent, list, arg, at));
        }
        if r.name == "now" {
            if !r.segments.is_empty() {
                return Err(error(
                    Code::InvalidImport,
                    at,
                    "use bare now instead of std.now",
                ));
            }
            return Ok(self.clock(scopes, d, at));
        }
        self.path(scopes, d, r, at, None)
    }

    /// Read a member by name in each definition that an instance can have.
    fn project_versions(
        &mut self,
        scopes: &[Scope],
        instance: Versions,
        mut id: usize,
        r: &Reference,
        mut skip: usize,
        at: &Span,
    ) -> Result<usize, Error> {
        let Versions {
            definitions: mut defs,
            user,
        } = instance;
        let inherited = match self.nodes[id].form {
            Form::Name((d, l)) if scopes[d].inherited(l) => Some(d),
            _ => None,
        };
        loop {
            // Read up to the first member that can hold several definitions.
            let mut last = r.segments.len();
            for &v in &defs {
                let mut owner = v;
                for (n, part) in r.segments.iter().enumerate().take(last).skip(skip) {
                    let target = &scopes[owner];
                    let Some(field) = target.labels.get(part.as_str()) else {
                        break;
                    };
                    if let Some(&child) = target.children.get(field) {
                        owner = child;
                    } else if target.row_results.contains_key(field)
                        || target.alternatives.contains_key(field)
                    {
                        last = n;
                        break;
                    } else {
                        return Err(error(
                            Code::InvalidImport,
                            at,
                            format!("expected a statically selected import at {part}"),
                        ));
                    }
                }
            }
            let export = self.change_label(scopes, &defs);
            let mut owners = Vec::new();
            let mut first_input = None;
            let mut next = Vec::new();
            for &v in &defs {
                let mut owner = v;
                let mut value = None;
                for (n, part) in r
                    .segments
                    .iter()
                    .chain([&r.name])
                    .enumerate()
                    .take(last + 1)
                    .skip(skip)
                {
                    let target = &scopes[owner];
                    let &field = target.labels.get(part.as_str()).ok_or_else(|| {
                        let user = user.unwrap_or_else(|| {
                            scopes[v].parent.expect("BUG: selected use has a caller")
                        });
                        target.missing(&scopes[user], part, at)
                    })?;
                    if n == r.segments.len() {
                        owners.push(owner);
                        if let Some(caller) = inherited.filter(|_| {
                            matches!(
                                target.spec.data.get(field).map(|d| &d.value),
                                Some(DataValue::Definition { .. })
                            )
                        }) {
                            let first = *first_input.get_or_insert((owner, field));
                            check_constraints(scopes, caller, first, (owner, field), at)?;
                        }
                    }
                    let (read, _) = self.member_of(scopes, owner, field, part, at, value)?;
                    value = Some(read);
                    if n == last {
                        for row in instances_of(target, field) {
                            if !next.contains(&row) {
                                next.push(row);
                            }
                        }
                    } else {
                        owner = target.children[&field];
                    }
                }
                self.member(
                    v,
                    export,
                    format!("#projection{export}"),
                    value.expect("BUG: a path has a final member"),
                );
            }
            id = self.push(at, Form::Across(defs, export), vec![id]);
            if last == r.segments.len() {
                if let Some(caller) = inherited {
                    self.inherited_reads
                        .insert(id, (caller, r.to_string(), owners));
                } else if user.is_some() {
                    self.shared_reads.insert(id, (r.to_string(), owners));
                }
                return Ok(id);
            }
            defs = definitions(scopes, &next);
            skip = last + 1;
        }
    }

    /// Read a path from an instance that can have any of these definitions.
    fn read(
        &mut self,
        scopes: &[Scope],
        d: usize,
        rows: &[usize],
        path: &Reference,
        at: &Span,
        receiver: usize,
    ) -> Result<usize, Error> {
        let defs = definitions(scopes, rows);
        match defs[..] {
            [row] => self.path(scopes, row, path, at, Some(receiver)),
            _ if instances::mixed(scopes, rows) => self.project_versions(
                scopes,
                Versions {
                    definitions: defs,
                    user: Some(d),
                },
                receiver,
                path,
                0,
                at,
            ),
            _ => self.project_versions(scopes, Versions::of(defs), receiver, path, 0, at),
        }
    }

    /// Read one member of an instance, and the label that holds the checked value.
    fn member_of(
        &mut self,
        scopes: &[Scope],
        d: usize,
        label: usize,
        name: &str,
        at: &Span,
        base: Option<usize>,
    ) -> Result<(usize, usize), Error> {
        let scope = &scopes[d];
        if scope
            .open_fields
            .as_ref()
            .is_some_and(|open| !open.contains(&label))
        {
            return Err(error(
                Code::InvalidRow,
                at,
                format!("The open row cannot read configured property '{name}'."),
            ));
        }
        if scope.recursive_template == Some(label) {
            return Err(error(
                Code::InvalidRow,
                at,
                format!("{name} configures recursive rows and is not an instance"),
            ));
        }
        let keyed = scope.keyed_rows.contains(&label) && scope.rows.contains_key(&label);
        let self_key = keyed && scope.rows[&label] == d;
        let label = if scope.mapped_list(label) || keyed && !self_key {
            scope.labels.len() + label
        } else {
            label
        };
        let id = match base {
            None => self.push(at, Form::Name((d, label)), vec![]),
            Some(receiver) => self.push(at, Form::Projection((d, label)), vec![receiver]),
        };
        if !self_key {
            return Ok((id, label));
        }
        // The checked expression retains the row type for recursive reads.
        // A second member would widen it to ordinary instances.
        let check = (d, scope.labels.len() + label);
        let valid = match base {
            None => self.push(at, Form::Name(check), vec![]),
            Some(receiver) => self.push(at, Form::Projection(check), vec![receiver]),
        };
        let checked = self.push(at, Form::Choose, vec![id, valid, id]);
        if base.is_none() {
            self.checked_self_lists.insert(checked, (d, label));
        }
        Ok((checked, label))
    }

    fn path(
        &mut self,
        scopes: &[Scope],
        mut d: usize,
        r: &Reference,
        at: &Span,
        mut base: Option<usize>,
    ) -> Result<usize, Error> {
        if let (Some(receiver), Some(defs)) = (base, self.row_versions.get(&d)) {
            return self.project_versions(scopes, Versions::of(defs.clone()), receiver, r, 0, at);
        }
        let user = d;
        let caller = &scopes[d];
        for (position, name) in r.segments.iter().chain([&r.name]).enumerate() {
            let scope = &scopes[d];
            let &label = scope.labels.get(name.as_str()).ok_or_else(|| {
                let mut issue = scope.missing_property(caller, name, at);
                if base.is_none()
                    && r.segments.is_empty()
                    && at.end - at.start == name.len()
                    && name.chars().count() >= 3
                {
                    let candidates = super::resolve::properties(scope.spec)
                        .filter(|(_, loc)| {
                            let site = span(loc);
                            site.file != at.file || site.end <= at.start || at.end <= site.start
                        })
                        .map(|(name, _)| name.as_str());
                    if let Some(candidate) = string_distance::closest_name(name, candidates) {
                        issue.suggest_name(name, candidate, true);
                    }
                }
                Error::from(issue)
            })?;
            let (id, label) = self.member_of(scopes, d, label, name, at, base)?;
            if let Some(versions) = scope.alternatives.get(&label) {
                if position == r.segments.len() {
                    return Ok(id);
                }
                if let Some(rule) = self.history_rules.get(&d) {
                    if r.segments.len() != position + 1 || &r.name != rule {
                        return Err(error(
                            Code::InvalidHistory,
                            at,
                            format!(
                                "this history follows {rule}; use a separate history for {}",
                                r.name
                            ),
                        ));
                    }
                }
                let defs: Vec<_> = versions.iter().map(|&(_, v)| v).collect();
                return self.project_versions(scopes, Versions::of(defs), id, r, position + 1, at);
            }
            base = Some(id);
            if position == r.segments.len() {
                break;
            }
            if let Some(&next) = scope.children.get(&label) {
                d = next;
                continue;
            }
            let Some(rows) = scope.row_results.get(&label) else {
                return Err(error(
                    Code::InvalidImport,
                    at,
                    format!("{name} is not a spec instance"),
                ));
            };
            match definitions(scopes, rows)[..] {
                [next] => d = next,
                ref defs => {
                    let user = instances::mixed(scopes, rows).then_some(user);
                    let defs = defs.to_vec();
                    return self.project_versions(
                        scopes,
                        Versions {
                            definitions: defs,
                            user,
                        },
                        id,
                        r,
                        position + 1,
                        at,
                    );
                }
            }
        }
        Ok(base.expect("BUG: reference has a final member"))
    }

    // Every import, including open row storage, consumes the arguments
    // forwarded through its site before the child reads their ports.
    fn apply_import(
        &mut self,
        at: &Span,
        site: MemberId,
        child: usize,
        application: usize,
    ) -> usize {
        let (labels, args) = self.forwards.remove(&site).into_iter().flatten().unzip();
        self.push(at, Form::Application(child, application, labels), args)
    }

    fn port(
        &mut self,
        scope: &Scope,
        child: usize,
        site: MemberId,
        arg: usize,
        at: &Span,
    ) -> usize {
        let port = self.next_label(scope, child);
        self.bindings.insert((child, port), arg);
        self.forwards.entry(site).or_default().push((port, arg));
        let root = self.push(at, Form::Argument((child, port)), vec![]);
        self.member(child, port, format!("#argument{port}"), root);
        self.push(at, Form::Name((child, port)), vec![])
    }

    // Carry a lazy argument through each import on the path. Only the
    // consumer owns the expression. Intermediate definitions read sealed ports.
    fn bind(
        &mut self,
        scopes: &[Scope],
        application: MemberId,
        mut child: usize,
        path: &Reference,
        mut arg: usize,
        at: &Span,
    ) -> Result<MemberId, Error> {
        if path
            .segments
            .iter()
            .any(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
        {
            return self.bind_position(scopes, application, child, path, arg, at);
        }
        let entry = child;
        let mut route = Vec::new();
        for segment in &path.segments {
            let scope = &scopes[child];
            let Some(&next) = scope
                .labels
                .get(segment.as_str())
                .filter(|l| scope.children.contains_key(l))
            else {
                return Err(error(
                    Code::InvalidImport,
                    at,
                    format!("expected an imported instance at {segment}"),
                ));
            };
            route.push((child, next));
            child = scope.children[&next];
        }
        let target = &scopes[child];
        let name = path.name.as_str();
        let &label = target
            .labels
            .get(name)
            .ok_or_else(|| target.missing_input(name, at))?;
        if !matches!(
            target.spec.data.get(label).map(|d| &d.value),
            Some(DataValue::Definition { .. })
        ) {
            return Err(error(
                Code::InvalidBinding,
                at,
                format!("{name} is not a scalar input"),
            ));
        }
        if target.global_alias.is_some()
            && entry != child
            && scopes[entry].book != scopes[application.0].book
            && route
                .iter()
                .all(|&(i, _)| scopes[i].book == scopes[entry].book)
        {
            if self.book_bindings.keys().any(|&(root, d, l)| {
                root == entry
                    && l == label
                    && scopes[d].global_alias == target.global_alias
                    && std::ptr::eq(scopes[d].spec, target.spec)
            }) {
                return Err(error(
                    Code::DuplicateBinding,
                    at,
                    format!("duplicate binding for {name}"),
                ));
            }
            self.book_bindings.insert((entry, child, label), arg);
            return Ok((child, label));
        }
        let mut site = application;
        for (owner, next) in route {
            arg = self.port(&scopes[owner], owner, site, arg, at);
            site = (owner, next);
        }
        if self.numbered.fixed((child, label))
            || self.row_overrides.contains_key(&(child, label))
            || self.local_amounts.contains_key(&(child, label))
            || self.bindings.insert((child, label), arg).is_some()
        {
            return Err(error(
                Code::DuplicateBinding,
                at,
                format!("duplicate binding for {name}"),
            ));
        }
        if target.storage.is_some() {
            self.local_bindings.insert((child, label));
        }
        if self.amount_table(scopes, (child, label), at)?.is_some() {
            self.amount_bindings.insert((child, label));
        }
        self.forwards.entry(site).or_default().push((label, arg));
        Ok((child, label))
    }

    /// Reject caller data at a path that this application fills. A row that
    /// inherits the path passes the same value and leaves it open.
    fn seal_row_path(
        &mut self,
        scopes: &[Scope],
        row: usize,
        path: &Reference,
        at: &Span,
    ) -> (usize, usize) {
        let id = (row, path.to_string());
        let marker = if let Some(&marker) = self.row_seals.get(&id) {
            marker
        } else {
            let marker = self.change_label(scopes, &[row]);
            let no = self.push(at, Form::Boolean(false), vec![]);
            let root = self.push(
                at,
                Form::Given((row, marker), Some(Elem::Boolean)),
                vec![no],
            );
            self.member(row, marker, format!("#bound{marker}/{path}"), root);
            self.row_seals.insert(id, marker);
            marker
        };
        let yes = self.push(at, Form::Boolean(true), vec![]);
        self.arguments.push(((row, marker), yes));
        (marker, yes)
    }

    // A written field and a field inherited from a named instance both yield
    // to the request, even when it supplies the same value as the default.
    fn inherit_field(&mut self, scopes: &[Scope], at: &Span, target: MemberId) {
        if !self.row_inherited.contains_key(&target) {
            let marker = self.supplied_label(scopes, at, target);
            self.row_inherited.insert(target, marker);
        }
    }

    // A dotted row assignment may be absent on the next row. Pass the
    // presence bit alongside the value through the same chain of imports.
    fn row_assignment(
        &mut self,
        scopes: &[Scope],
        row: usize,
        path: &Reference,
        at: &Span,
    ) -> Result<(usize, usize), Error> {
        let mut owner = row;
        let mut route = Vec::new();
        for segment in &path.segments {
            let scope = &scopes[owner];
            let Some((&field, &child)) = scope
                .labels
                .get(segment.as_str())
                .and_then(|label| Some((label, scope.children.get(label)?)))
            else {
                return Err(error(
                    Code::InvalidImport,
                    at,
                    format!("unknown row import {segment}"),
                ));
            };
            route.push(((owner, field), child));
            owner = child;
        }
        let Some(&member) = scopes[owner].labels.get(path.name.as_str()).filter(|&&m| {
            matches!(
                scopes[owner].spec.data.get(m).map(|d| &d.value),
                Some(DataValue::Definition { .. })
            )
        }) else {
            return Err(error(
                Code::InvalidRow,
                at,
                format!("expected an open row field {path}"),
            ));
        };
        let key = (owner, member);
        if let Some(&((root, port), flag)) = self.row_assignments.get(&key) {
            assert_eq!(root, row, "BUG: assignment belongs to one row");
            return Ok((port, flag));
        }
        let value = self.change_label(scopes, &[row]);
        let root = self.push(at, Form::Argument((row, value)), vec![]);
        self.member(row, value, format!("#override{value}"), root);
        let flag = self.change_label(scopes, &[row]);
        let no = self.push(at, Form::Boolean(false), vec![]);
        let root = self.push(at, Form::Given((row, flag), Some(Elem::Boolean)), vec![no]);
        self.member(row, flag, format!("#bound{flag}"), root);
        self.row_assignments.insert(key, ((row, value), flag));
        if scopes[owner].global_alias.is_some() && route.len() == 1 {
            self.book_assignments
                .insert((row, route[0].0 .1, member), (value, flag));
        } else {
            let mut active = self.push(at, Form::Name((row, flag)), vec![]);
            let mut arg = self.push(at, Form::Name((row, value)), vec![]);
            for (site, child) in route {
                active = self.port(&scopes[child], child, site, active, at);
                arg = self.port(&scopes[child], child, site, arg, at);
            }
            self.row_overrides.insert(key, (active, arg));
        }
        Ok((value, flag))
    }

    // A replacement row has no named source. For a list declared inside
    // an import, forward the optional source instance and project there.
    // The list fallback can only be evaluated in its declaring scope.
    fn nested_list_source(
        &mut self,
        scopes: &[Scope],
        target: MemberId,
        port: MemberId,
        value: usize,
        at: &Span,
    ) -> Result<usize, Error> {
        let (owner, field) = target;
        if owner == port.0 {
            return Ok(value);
        }
        let DataValue::Definition {
            base: Some(base), ..
        } = &scopes[owner].spec.data[field].value
        else {
            return Ok(value);
        };
        if !scopes[owner].rows.contains_key(&field)
            && Self::value_list_type(scopes, owner, base, at)?.is_none()
        {
            return Ok(value);
        }
        let definitions = match &self.nodes[value].form {
            Form::Projection((definition, _)) => vec![*definition],
            Form::Across(definitions, _) => definitions.clone(),
            _ => unreachable!("BUG: a named input is projected from its source"),
        };
        let receiver = self.nodes[value].parts[0];
        let root = self.roots[&port];
        if matches!(self.nodes[root].form, Form::Argument(_)) {
            let absent = self.push(at, Form::Items(Elem::Inst(definitions.clone())), vec![]);
            self.nodes[root].form = Form::Rows(port);
            self.nodes[root].parts.push(absent);
            let (active, sources) = self.row_overrides[&target];
            let instance = self.push(at, Form::First, vec![sources]);
            self.nodes[value].parts[0] = instance;
            self.row_overrides.insert(target, (active, value));
        }
        Ok(self.push(at, Form::Items(Elem::Inst(definitions)), vec![receiver]))
    }

    // A row captures only a named owner member. Materialize a literal
    // or a projection once at its owner, so nested reads retain its frame.
    fn variant_argument(
        &mut self,
        scopes: &[Scope],
        row: usize,
        parent: usize,
        list: usize,
        arg: usize,
        at: &Span,
    ) -> usize {
        let source = self.row_source(scopes, parent, arg);
        let port = self.next_label(&scopes[row], row);
        self.bindings.insert((row, port), arg);
        self.row_wiring
            .entry((parent, list))
            .or_default()
            .push((port, source));
        let root = self.push(at, Form::Argument((row, port)), vec![]);
        self.member(row, port, format!("#argument{port}"), root);
        self.push(at, Form::Name((row, port)), vec![])
    }

    fn row_source(&mut self, scopes: &[Scope], d: usize, arg: usize) -> usize {
        if let Form::Name((owner, source)) = self.nodes[arg].form {
            if owner == d {
                return source;
            }
        }
        let port = self.change_label(scopes, &[d]);
        self.member(d, port, format!("#argument{port}"), arg);
        port
    }

    fn recursive_arguments(&mut self, scopes: &[Scope], d: usize, l: usize) -> Result<(), Error> {
        let scope = &scopes[d];
        let DataValue::Import { bindings, .. } = &scope.spec.data[l].value else {
            unreachable!("BUG: a recursive template is an import")
        };
        let mut assigned = std::collections::BTreeSet::new();
        for binding in bindings {
            let at = span(&binding.source_location);
            let name = &binding.path.name;
            let Some(label) = scope.row_input(&binding.path) else {
                return Err(error(
                    Code::InvalidBinding,
                    &at,
                    format!("expected a direct data binding for {name}"),
                ));
            };
            if !assigned.insert(label) {
                return Err(error(
                    Code::DuplicateBinding,
                    &at,
                    format!("duplicate binding for {name}"),
                ));
            }
            let arg = match &binding.rhs {
                UsesBindingRhs::Literal(v) => self.literal(scopes, d, v, &at)?,
                UsesBindingRhs::References { targets } if targets.len() == 1 => {
                    self.reference(scopes, d, &targets[0], &at)?
                }
                _ => {
                    return Err(error(
                        Code::InvalidBinding,
                        &at,
                        "a scalar binding requires one value",
                    ))
                }
            };
            let source = self.row_source(scopes, d, arg);
            for (&list, &row) in &scope.rows {
                if std::ptr::eq(scope.spec, scopes[row].spec) {
                    self.row_wiring
                        .entry((d, list))
                        .or_default()
                        .push((label, source));
                }
            }
        }
        Ok(())
    }

    fn row_arguments(
        &mut self,
        scopes: &[Scope],
        (parent, row, application): (usize, usize, usize),
        alias: usize,
        inherit_inputs: bool,
        placement: Option<Placement>,
        at: &Span,
    ) -> Result<(Vec<usize>, Vec<usize>), Error> {
        let caller = placement.as_ref().and_then(|p| p.caller);
        let parent_scope = &scopes[parent];
        let versions = parent_scope
            .alternatives
            .get(&alias)
            .filter(|_| parent_scope.inherited(alias));
        let definition = if let Some(versions) = versions {
            let active = versions.partition_point(|(start, _)| *start <= Some(scopes[row].key));
            versions[..active]
                .last()
                .expect("BUG: inherited selection covers the caller")
                .1
        } else {
            *parent_scope
                .children
                .get(&alias)
                .ok_or_else(|| error(Code::InvalidRow, at, "expected a fixed row definition"))?
        };
        if !std::ptr::eq(scopes[definition].spec, scopes[row].spec) {
            return Err(error(
                Code::InvalidRow,
                at,
                "row must be a use of the list element spec",
            ));
        }
        let DataValue::Import { bindings, .. } = &parent_scope.spec.data[alias].value else {
            unreachable!("BUG: a named use is an import")
        };
        let bindings = parent_scope
            .expanded_bindings
            .get(&alias)
            .unwrap_or(bindings);
        // A consumer's binding on the instance also fills the row. Read it from
        // the instance. A numbered path names a row of a list the instance holds.
        let consumer = parent_scope
            .bound_below(alias)
            .map(|(path, _)| path)
            .filter(|path| {
                !path
                    .segments
                    .iter()
                    .any(|s| s.bytes().all(|b| b.is_ascii_digit()))
                    && !bindings.iter().any(|binding| binding.path == *path)
                    && path
                        .segments
                        .iter()
                        .try_fold(definition, |owner, part| {
                            let owner = &scopes[owner];
                            let &child = owner.children.get(owner.labels.get(part.as_str())?)?;
                            (scopes[child].global_alias.is_none()).then_some(child)
                        })
                        .is_some()
            })
            .collect::<Vec<_>>();
        let mut labels = Vec::new();
        let mut args = Vec::new();
        for (path, rhs) in bindings
            .iter()
            .map(|binding| (&binding.path, Some(&binding.rhs)))
            .chain(consumer.iter().map(|path| (path, None)))
        {
            let (label, marker) = if path.segments.is_empty() {
                (
                    *scopes[row].labels.get(path.name.as_str()).ok_or_else(|| {
                        error(Code::InvalidBinding, at, "expected a direct row binding")
                    })?,
                    None,
                )
            } else {
                if let Some(UsesBindingRhs::Literal(v)) = rhs {
                    if let Some(amount) = self.written_row_amount(scopes, row, path, v, at)? {
                        for (port, arg) in amount {
                            labels.push(port);
                            args.push(arg);
                            self.arguments.push(((row, port), arg));
                        }
                        continue;
                    }
                }
                let (value, flag) = self.row_assignment(scopes, row, path, at)?;
                (value, Some(flag))
            };
            if marker.is_none()
                && scopes[row]
                    .open_fields
                    .as_ref()
                    .is_some_and(|open| !open.contains(&label))
            {
                return Err(error(
                    Code::DuplicateBinding,
                    at,
                    format!(
                        "a value is filled once: {} is already bound by the list template",
                        path.name
                    ),
                ));
            }
            if let Some(UsesBindingRhs::Literal(v)) = rhs {
                let alias = &parent_scope.spec.data[alias].reference.name;
                if marker.is_none() && self.local_amount(row, alias, v).is_none() {
                    if let Some(amount) = self.written_row_amount(scopes, row, path, v, at)? {
                        for (port, arg) in amount {
                            labels.push(port);
                            args.push(arg);
                            self.arguments.push(((row, port), arg));
                        }
                        continue;
                    }
                }
            }
            // A named use bound to a list inside an import is a list of one.
            // Its source already holds that list, so read it there.
            let nested_list = path
                .segments
                .iter()
                .try_fold(row, |owner, part| {
                    let owner = &scopes[owner];
                    owner
                        .children
                        .get(owner.labels.get(part.as_str())?)
                        .copied()
                })
                .filter(|_| marker.is_some())
                .and_then(|owner| Some((owner, *scopes[owner].labels.get(path.name.as_str())?)))
                .filter(|target| {
                    scopes[target.0].rows.contains_key(&target.1)
                        && self.row_overrides.contains_key(target)
                });
            if let Some(flag) = marker {
                let yes = self.push(at, Form::Boolean(true), vec![]);
                labels.push(flag);
                args.push(yes);
                self.arguments.push(((row, flag), yes));
                let (seal, yes) = self.seal_row_path(scopes, row, path, at);
                labels.push(seal);
                args.push(yes);
            }
            // The assignment is written in the caller. A reference back to
            // the list owner is local to that owner, so no argument needs
            // to read the application which would receive it.
            let (source, local) = if let Some(&list) =
                placement.as_ref().and_then(|p| p.lists.get(&label))
            {
                (list, true)
            } else {
                match rhs {
                    Some(UsesBindingRhs::Literal(v)) => {
                        if marker.is_none() {
                            if let Some(local) = self.local_amount(
                                row,
                                &parent_scope.spec.data[alias].reference.name,
                                v,
                            ) {
                                for (port, arg) in
                                    self.row_amount(scopes, (row, label), application, &local, at)?
                                {
                                    labels.push(port);
                                    args.push(arg);
                                    self.arguments.push(((row, port), arg));
                                }
                                continue;
                            }
                        }
                        let source = self.literal(scopes, parent, v, at)?;
                        let portable = matches!(
                            self.nodes[source].form,
                            Form::Boolean(_)
                                | Form::Text(_)
                                | Form::Number(_)
                                | Form::Primitive(Op::ToRatio)
                        );
                        if let Some((child, site)) = caller
                            .filter(|_| matches!(self.nodes[source].form, Form::Primitive(Op::Mul)))
                        {
                            let unit = self.nodes[source].parts[1];
                            if matches!(self.nodes[unit].form, Form::NamedUnit(_))
                                && matches!(self.nodes[self.nodes[unit].parts[0]].form, Form::Name(m) if m==site)
                            {
                                self.nodes[unit].parts[0] =
                                    self.push(at, Form::SelfInstance(child), vec![]);
                                (source, true)
                            } else {
                                (source, false)
                            }
                        } else {
                            (source, portable)
                        }
                    }
                    Some(UsesBindingRhs::References { targets })
                        if targets.len() == 1
                            && nested_list.is_none()
                            && !scopes[definition].rows.contains_key(&label) =>
                    {
                        let target = &targets[0];
                        if let Some((child, _)) = caller.filter(|(_, (_, host))| {
                            target.segments.first()
                                == Some(&parent_scope.spec.data[*host].reference.name)
                        }) {
                            let mut local = target.clone();
                            local.segments.remove(0);
                            (self.reference(scopes, child, &local, at)?, true)
                        } else {
                            (self.reference(scopes, parent, target, at)?, false)
                        }
                    }
                    _ => (
                        self.reference(
                            scopes,
                            parent,
                            &Reference {
                                segments: std::iter::once(
                                    parent_scope.spec.data[alias].reference.name.clone(),
                                )
                                .chain(path.segments.iter().cloned())
                                .collect(),
                                name: path.name.clone(),
                            },
                            at,
                        )?,
                        false,
                    ),
                }
            };
            let source = match nested_list {
                Some(target) => {
                    self.nested_list_source(scopes, target, (row, label), source, at)?
                }
                None => source,
            };
            for (port, value) in self.row_rebound_amount(scopes, row, path, source, at)? {
                let value = match caller {
                    Some((child, site)) if !local => {
                        self.port(&scopes[child], child, site, value, at)
                    }
                    _ => value,
                };
                self.arguments.push(((row, port), value));
                labels.push(port);
                args.push(value);
            }
            let arg = match caller {
                Some((child, site)) if !local => self.port(&scopes[child], child, site, source, at),
                _ => source,
            };
            if !path.segments.is_empty() {
                self.bindings.entry((row, label)).or_insert(arg);
            }
            self.arguments.push(((row, label), arg));
            labels.push(label);
            args.push(arg);
        }

        // A named source supplies defaults for its open fields. The presence
        // marker distinguishes a row override from a declaration fallback.
        if inherit_inputs
            && scopes[row].storage.is_none()
            && !scopes[parent]
                .templates
                .iter()
                .chain(&scopes[parent].fixed_templates)
                .any(|(list, &template)| template == alias && scopes[parent].rows[list] == row)
        {
            let sealed = bindings
                .iter()
                .map(|binding| binding.path.clone())
                .chain(placement.iter().flat_map(|p| p.dictated).cloned())
                .chain(consumer.iter().cloned());
            for (target, path) in inherited_inputs(scopes, row, sealed, false) {
                let (port, flag) = self.row_assignment(scopes, row, &path, at)?;
                let receiver = self.push(at, Form::Name((parent, alias)), vec![]);
                let value = if let Some(versions) = versions {
                    let defs = versions.iter().map(|&(_, v)| v).collect();
                    self.project_versions(scopes, Versions::of(defs), receiver, &path, 0, at)?
                } else {
                    self.path(scopes, definition, &path, at, Some(receiver))?
                };
                for (port, coefficient) in self.row_rebound_amount(scopes, row, &path, value, at)? {
                    let coefficient = if let Some((child, site)) = caller {
                        self.port(&scopes[child], child, site, coefficient, at)
                    } else {
                        coefficient
                    };
                    self.arguments.push(((row, port), coefficient));
                    labels.push(port);
                    args.push(coefficient);
                }
                let value = self.nested_list_source(scopes, target, (row, port), value, at)?;
                let value = if let Some((child, site)) = caller {
                    self.port(&scopes[child], child, site, value, at)
                } else {
                    value
                };
                let yes = self.push(at, Form::Boolean(true), vec![]);
                self.inherit_field(scopes, at, target);
                self.bindings.entry((row, port)).or_insert(value);
                for (label, arg) in [(port, value), (flag, yes)] {
                    self.arguments.push(((row, label), arg));
                    labels.push(label);
                    args.push(arg);
                }
            }
        }
        Ok((labels, args))
    }

    /// What a recursive spec gives the rows of its own list, for rows that a parent
    /// writes. `around` is the written row that holds the list.
    fn dictated_values(
        &mut self,
        scopes: &[Scope],
        child: usize,
        (owner, list): MemberId,
        row: usize,
        around: Option<&Around>,
    ) -> Result<Dictated, Error> {
        let scope = &scopes[owner];
        let Some(template) = scope
            .recursive_template
            .filter(|_| std::ptr::eq(scope.spec, scopes[row].spec))
        else {
            return Ok(Dictated::default());
        };
        let DataValue::Import { bindings, .. } = &scope.spec.data[template].value else {
            unreachable!("BUG: a recursive template is an import")
        };
        let mut values = Vec::new();
        for binding in bindings {
            let at = span(&binding.source_location);
            let Some(label) = scope.row_input(&binding.path) else {
                return Err(error(
                    Code::InvalidBinding,
                    &at,
                    format!("expected a direct data binding for {}", binding.path.name),
                ));
            };
            let value = match (&binding.rhs, around) {
                (UsesBindingRhs::Literal(v), _) => {
                    if let Some(amount) =
                        self.written_row_amount(scopes, row, &binding.path, v, &at)?
                    {
                        for (port, arg) in amount {
                            self.arguments.push(((row, port), arg));
                            values.push((port, arg));
                        }
                        continue;
                    }
                    // The list owner and the row have the same spec, so a constant
                    // unit is the same in both.
                    self.literal(scopes, child, v, &at)?
                }
                (UsesBindingRhs::References { targets }, None) if targets.len() == 1 => {
                    self.reference(scopes, owner, &targets[0], &at)?
                }
                (UsesBindingRhs::References { targets }, Some(around)) if targets.len() == 1 => {
                    let target = &targets[0];
                    let first = target.segments.first().unwrap_or(&target.name);
                    let member = scope.labels.get(first.as_str()).copied();
                    let given = member
                        .filter(|_| target.segments.is_empty())
                        .and_then(|member| around.template.as_ref()?.get(&member).copied());
                    if let Some(value) = given {
                        value
                    } else if around.template.is_some()
                        && member.is_some_and(|member| {
                            member >= scope.spec.data.len()
                                || scope
                                    .open_fields
                                    .as_ref()
                                    .is_some_and(|open| !open.contains(&member))
                        })
                    {
                        return Err(error(Code::InvalidBinding,
                            &at,
                            format!("{target} can depend on a list template and cannot fill the rows of a written row"),
                        ));
                    } else {
                        if let Some(member) = member {
                            self.dictating.push(((owner, member), list, at.clone()));
                        }
                        self.path(scopes, owner, target, &at, Some(around.instance))?
                    }
                }
                _ => {
                    return Err(error(
                        Code::InvalidBinding,
                        &at,
                        "a scalar binding requires one value",
                    ))
                }
            };
            self.arguments.push(((row, label), value));
            values.push((label, value));
        }
        Ok(Dictated {
            paths: bindings.iter().map(|b| b.path.clone()).collect(),
            values,
        })
    }

    fn copied_rows(
        &mut self,
        scopes: &[Scope],
        site: MemberId,
        destination: MemberId,
        targets: &[Reference],
        at: &Span,
    ) -> Result<bool, Error> {
        let (parent, _) = site;
        let (child, field) = destination;
        let Some(&row) = scopes[child].rows.get(&field) else {
            return Ok(false);
        };
        let target = NamedRows {
            parent,
            site: Some(site),
            list: destination,
            row,
            first: 0,
        };
        let Some((items, keys)) = self.named_rows(scopes, target, targets, at)? else {
            return Ok(false);
        };
        let items = items
            .into_iter()
            .map(|(app, labels, args)| self.push(at, Form::Application(row, app, labels), args))
            .collect();
        self.literal_keys.push(keys);
        let list = self.push(at, Form::Items(Elem::Inst(vec![row])), items);
        if self.numbered.fixed(destination) || self.copied_lists.insert(destination, list).is_some()
        {
            return Err(error(Code::DuplicateBinding, at, "duplicate list binding"));
        }
        Ok(true)
    }

    /// The applications of named rows: the application, its labels and its arguments.
    /// `None` if a target is not a use of the spec that writes it.
    fn named_rows(
        &mut self,
        scopes: &[Scope],
        target: NamedRows,
        targets: &[Reference],
        at: &Span,
    ) -> Result<Option<(Vec<RowApplication>, keys::LiteralKeys)>, Error> {
        let NamedRows {
            parent,
            site,
            list: (child, field),
            row,
            first,
        } = target;
        let caller = site.map(|site| (child, site));
        let parent_scope = &scopes[parent];
        // A named source's own written lists have fresh positions as
        // well. Assemble the applications bottom up without recursion.
        let mut pending = vec![(
            row,
            targets,
            scopes[child].spec.data[field].reference.name.clone(),
            first,
            None,
        )];
        let mut prepared = Vec::new();
        let mut owners = Vec::new();
        let local_alias = |r: &Reference| {
            parent_scope
                .labels
                .get(r.name.as_str())
                .filter(|l| r.segments.is_empty() && parent_scope.children.contains_key(l))
                .copied()
        };
        while let Some((definition, sources, prefix, first, owner)) = pending.pop() {
            let mut aliases = Vec::new();
            let mut children = Vec::new();
            for (position, reference) in sources.iter().enumerate() {
                let Some(alias) = local_alias(reference) else {
                    return Ok(None);
                };
                aliases.push(alias);
                let DataValue::Import { bindings, .. } = &parent_scope.spec.data[alias].value
                else {
                    unreachable!("BUG: a named use is an import")
                };
                for binding in bindings {
                    let UsesBindingRhs::References { targets } = &binding.rhs else {
                        continue;
                    };
                    let path = &binding.path;
                    let Some(&label) = scopes[definition]
                        .labels
                        .get(path.name.as_str())
                        .filter(|_| path.segments.is_empty())
                    else {
                        continue;
                    };
                    let Some(&nested) = scopes[definition].rows.get(&label) else {
                        continue;
                    };
                    // The row that receives the list applies its template.
                    let nested = scopes[definition].written_row(scopes, label, nested);
                    if !targets.is_empty() && targets.iter().all(|r| local_alias(r).is_some()) {
                        children.push((position, label));
                        pending.push((
                            nested,
                            targets,
                            format!("{prefix}.{}.{}", first + position + 1, path.name),
                            0,
                            Some((prepared.len(), position, label)),
                        ));
                    }
                }
            }
            prepared.push((definition, prefix, aliases, children));
            owners.push(owner);
        }
        // What a recursive spec gives its own rows also fills these rows. A nested
        // row reads it from the row around it, so start at the outer rows.
        let mut dictated = Vec::<Dictated>::new();
        let mut enclosing = BTreeMap::new();
        for (index, (row, prefix, aliases, children)) in prepared.iter().enumerate() {
            let (owner, list, around) = match owners[index] {
                None => (child, field, None),
                Some((entry, position, label)) => {
                    (prepared[entry].0, label, enclosing.get(&(entry, position)))
                }
            };
            let mut values = self.dictated_values(scopes, child, (owner, list), *row, around)?;
            if let Some(&template) = scopes[child].row_template(field).filter(|_| index == 0) {
                let DataValue::Import { bindings, .. } = &scopes[child].spec.data[template].value
                else {
                    unreachable!("BUG: a template is an import");
                };
                values.paths.extend(bindings.iter().map(|b| b.path.clone()));
            }
            for (position, &alias) in aliases.iter().enumerate() {
                let empty = children
                    .iter()
                    .filter(|&&(p, _)| p == position)
                    .map(|&(_, label)| {
                        let scope = &scopes[*row];
                        let written = scope.written_row(scopes, label, scope.rows[&label]);
                        let rows = Elem::Inst(vec![written]);
                        (label, self.push(at, Form::Items(rows), vec![]))
                    })
                    .collect::<BTreeMap<_, _>>();
                if empty.is_empty() || !reads_own_fields(&scopes[*row]) {
                    continue;
                }
                let names = self.row_names.entry(child).or_default();
                let app = 2 * scopes[child].labels.len() + names.len();
                let first = if index == 0 { first } else { 0 };
                let name = format!("{prefix}.{}", first + position + 1);
                let internal = format!("{name}#around");
                names.insert(app, internal.clone());
                self.selected_row_names.insert(internal, name);
                let (mut labels, mut args) = self.row_arguments(
                    scopes,
                    (parent, *row, app),
                    alias,
                    true,
                    Some(Placement {
                        caller,
                        lists: &empty,
                        dictated: &values.paths,
                    }),
                    at,
                )?;
                for &(label, arg) in &values.values {
                    labels.push(label);
                    args.push(arg);
                }
                let mut template = None;
                if index == 0 {
                    if let Some(&alias) = scopes[child].row_template(field) {
                        let (fixed, values) =
                            self.row_arguments(scopes, (child, *row, app), alias, false, None, at)?;
                        labels.extend(fixed);
                        args.extend(values);
                    } else if let Some(&alias) = scopes[child].templates.get(&field) {
                        let row = scopes[child].rows[&field];
                        let (fixed, values) =
                            self.row_arguments(scopes, (child, row, app), alias, false, None, at)?;
                        template = Some(fixed.into_iter().zip(values).collect());
                    }
                }
                // Several nested rows can read this row, so it is a member of its own.
                let instance = self.push(at, Form::Application(*row, app, labels), args);
                let port = self.change_label(scopes, &[child]);
                self.member(child, port, format!("#around{port}"), instance);
                let instance = self.push(at, Form::Name((child, port)), vec![]);
                enclosing.insert((index, position), Around { instance, template });
            }
            dictated.push(values);
        }
        let mut complete = Vec::new();
        let mut result = None;
        for (index, (row, prefix, aliases, children)) in prepared.into_iter().enumerate().rev() {
            let mut nested = vec![BTreeMap::new(); aliases.len()];
            for (position, label) in children.into_iter().rev() {
                nested[position].insert(label, complete.pop().expect("BUG: completed nested list"));
            }
            let mut keys = keys::LiteralKeys::default();
            let mut items = Vec::new();
            let first = if index == 0 { first } else { 0 };
            for (alias, lists) in aliases.into_iter().zip(&nested) {
                let names = self.row_names.entry(child).or_default();
                let app = 2 * scopes[child].labels.len() + names.len();
                names.insert(app, format!("{prefix}.{}", first + items.len() + 1));

                let (mut labels, mut args) = self.row_arguments(
                    scopes,
                    (parent, row, app),
                    alias,
                    true,
                    Some(Placement {
                        caller,
                        lists,
                        dictated: &dictated[index].paths,
                    }),
                    at,
                )?;
                let (mut fixed, mut values): (Vec<_>, Vec<_>) =
                    dictated[index].values.iter().copied().unzip();
                if index == 0 {
                    if let Some(&template) = scopes[child].row_template(field) {
                        let (template, arguments) = self.row_arguments(
                            scopes,
                            (child, row, app),
                            template,
                            false,
                            None,
                            at,
                        )?;
                        fixed.extend(template);
                        values.extend(arguments);
                    }
                }
                if fixed.iter().any(|label| labels.contains(label)) {
                    return Err(error(
                        Code::DuplicateBinding,
                        at,
                        "a value is filled once: duplicate row and template binding",
                    ));
                }
                labels.extend(fixed);
                args.extend(values);
                if !scopes[row].fields.is_empty() {
                    keys.record(row, &scopes[row].fields, &labels, &args, at);
                }
                items.push((app, labels, args));
            }
            if index == 0 {
                result = Some((items, keys));
                break;
            }
            let items = items
                .into_iter()
                .map(|(app, labels, args)| self.push(at, Form::Application(row, app, labels), args))
                .collect();
            self.literal_keys.push(keys);
            complete.push(self.push(at, Form::Items(Elem::Inst(vec![row])), items));
        }
        Ok(result)
    }

    fn data(&mut self, scopes: &[Scope], d: usize, l: usize) -> Result<usize, Error> {
        if let Some(&list) = self.copied_lists.get(&(d, l)) {
            return Ok(list);
        }
        if scopes[d].rows.contains_key(&l) && self.bindings.contains_key(&(d, l)) {
            let at = span(&scopes[d].spec.data[l].source_location);
            return Ok(self.push(&at, Form::Argument((d, l)), vec![]));
        }
        let scope = &scopes[d];
        let (source, field) = scope.selection_inputs.get(&l).copied().unwrap_or((d, l));
        let data = &scopes[source].spec.data[field];
        let at = span(&data.source_location);
        let shared = match data.value {
            DataValue::Definition { .. } => scope.global_alias.is_some(),
            DataValue::ImportList { .. } => false,
            DataValue::Import { .. } => scope
                .children
                .get(&l)
                .is_some_and(|&child| scopes[child].global_alias.is_some()),
        };
        if scope.storage.is_some()
            && !shared
            && !scope.nested_selection(scopes, l)
            && !self.local_bindings.contains(&(d, l))
            && !self.nested_copies.contains_key(&(d, l))
        {
            return Ok(self.push(&at, Form::Argument((d, l)), vec![]));
        }
        if let Some(&row) = scope.rows.get(&l) {
            if row == d {
                let empty = self.push(&at, Form::Items(Elem::Row(d)), vec![]);
                return Ok(self.push(&at, Form::Rows((d, l)), vec![empty]));
            }
            let row = scope.written_row(scopes, l, row);
            let mut items = Vec::new();
            let DataValue::Definition { list, .. } = &data.value else {
                unreachable!("BUG: list declaration")
            };
            let mut row_errors = Vec::new();
            let mut keys = keys::LiteralKeys::default();
            let fixed = self.numbered.fixed((d, l));
            for (j, (site, index, alias)) in scope.fallback[&l].iter().enumerate() {
                if let Some(alias) = alias {
                    let target = NamedRows {
                        parent: d,
                        site: None,
                        list: (d, l),
                        row,
                        first: j,
                    };
                    let source = scope.spec.data[*alias].reference.clone();
                    let (mut rows, _) = self
                        .named_rows(scopes, target, &[source], site)?
                        .expect("BUG: a named row is a local use");
                    let (id, mut labels, mut args) = rows.pop().expect("BUG: one named row");
                    self.add_writes(
                        scopes,
                        (d, l),
                        j,
                        row,
                        (&mut labels, &mut args),
                        &mut Vec::new(),
                    )?;
                    if scope.keyed_rows.contains(&l) {
                        keys.record(row, &scopes[row].fields, &labels, &args, site);
                    }
                    items.push(self.push(site, Form::Application(row, id, labels), args));
                    continue;
                }
                let names = self.row_names.entry(d).or_default();
                let id = 2 * scope.labels.len() + names.len();
                names.insert(id, format!("{}.{}", data.reference.name, j + 1));
                let mut labels = Vec::new();
                let mut args = Vec::new();
                let mut defaults = Vec::new();
                if let crate::compiler::parsing::InstanceListRow::Fields { bindings, .. } = &list
                    .as_ref()
                    .expect("BUG: written row requires a list")
                    .rows[*index]
                {
                    let child = &scopes[row];
                    let mut assigned = std::collections::BTreeSet::new();
                    for b in bindings {
                        let at = span(&b.source_location);
                        if !assigned.insert(b.path.to_string()) {
                            return Err(error(
                                Code::DuplicateBinding,
                                &at,
                                "duplicate row assignment",
                            ));
                        }
                        let template = [
                            &scope.templates,
                            &scope.fixed_templates,
                            &scope.direct_templates,
                        ]
                        .into_iter()
                        .find_map(|templates| templates.get(&l))
                        .filter(|&&alias| alias != l);
                        if !b.path.segments.is_empty()
                            && template.is_some_and(|&alias| {
                                scope
                                    .bound_on(alias)
                                    .iter()
                                    .any(|(path, _)| *path == b.path)
                            })
                        {
                            return Err(error(
                                Code::DuplicateBinding,
                                &at,
                                format!(
                                    "a value is filled once: {} is bound by the list template",
                                    b.path
                                ),
                            ));
                        }
                        if !b.path.segments.is_empty() {
                            if let Some(target) = Self::row_field_key(scopes, row, &b.path) {
                                self.inherit_field(scopes, &at, target);
                            }
                            if let crate::compiler::parsing::WithRhs::Literal(v) = &b.rhs {
                                if let Some(amount) =
                                    self.row_default_amount(scopes, row, &b.path, v, &at)?
                                {
                                    for (port, arg) in amount {
                                        labels.push(port);
                                        args.push(arg);
                                        self.arguments.push(((row, port), arg));
                                    }
                                    continue;
                                }
                            }
                            let (value, flag) = self.row_assignment(scopes, row, &b.path, &at)?;
                            let arg = match &b.rhs {
                                crate::compiler::parsing::WithRhs::Literal(v) => {
                                    self.binding_literal(scopes, (d, l), &b.path, v, &at)?
                                }
                                crate::compiler::parsing::WithRhs::Reference { target } => {
                                    self.reference(scopes, d, target, &at)?
                                }
                            };
                            for (port, amount) in
                                self.row_rebound_amount(scopes, row, &b.path, arg, &at)?
                            {
                                self.arguments.push(((row, port), amount));
                                labels.push(port);
                                args.push(amount);
                            }
                            let yes = self.push(&at, Form::Boolean(true), vec![]);
                            self.bindings.entry((row, value)).or_insert(arg);
                            // A numbered binding can replace the value and presence
                            // of this assignment together.
                            for (port, source) in [(value, arg), (flag, yes)] {
                                defaults.push((labels.len(), self.arguments.len()));
                                labels.push(port);
                                args.push(source);
                                self.arguments.push(((row, port), source));
                            }
                            continue;
                        }
                        let Some(&l) = child.labels.get(b.path.name.as_str()).filter(|&&l| {
                            b.path.segments.is_empty()
                                && (l < child.spec.data.len()
                                    || child.selection_inputs.contains_key(&l))
                                && !child.children.contains_key(&l)
                                && !child.rows.contains_key(&l)
                                && child
                                    .open_fields
                                    .as_ref()
                                    .is_none_or(|open| open.contains(&l))
                        }) else {
                            row_errors.push(error(
                                Code::InvalidRow,
                                &at,
                                format!("expected an open row field {}", b.path.name),
                            ));
                            continue;
                        };
                        if let crate::compiler::parsing::WithRhs::Literal(v) = &b.rhs {
                            if let Some(local) = self.local_amount(row, &data.reference.name, v) {
                                self.inherit_field(scopes, &at, (row, l));
                                for (port, arg) in
                                    self.row_amount(scopes, (row, l), id, &local, &at)?
                                {
                                    labels.push(port);
                                    args.push(arg);
                                    self.arguments.push(((row, port), arg));
                                }
                                continue;
                            }
                            if let Some(amount) =
                                self.row_default_amount(scopes, row, &b.path, v, &at)?
                            {
                                self.inherit_field(scopes, &at, (row, l));
                                for (port, arg) in amount {
                                    labels.push(port);
                                    args.push(arg);
                                    self.arguments.push(((row, port), arg));
                                }
                                continue;
                            }
                        }
                        let arg = match &b.rhs {
                            crate::compiler::parsing::WithRhs::Literal(v) => {
                                self.literal(scopes, d, v, &at)?
                            }
                            crate::compiler::parsing::WithRhs::Reference { target } => {
                                self.reference(scopes, d, target, &at)?
                            }
                        };
                        for (port, value) in self.rebound_amount(scopes, (row, l), arg, &at)? {
                            labels.push(port);
                            args.push(value);
                            self.arguments.push(((row, port), value));
                        }
                        defaults.push((labels.len(), self.arguments.len()));
                        self.arguments.push(((row, l), arg));
                        labels.push(l);
                        args.push(arg);
                    }
                    if let Some(&template) = scope.direct_templates.get(&l) {
                        let (fixed, values) =
                            self.row_arguments(scopes, (d, row, id), template, false, None, site)?;
                        if fixed.iter().any(|label| labels.contains(label)) {
                            return Err(error(
                                Code::DuplicateBinding,
                                site,
                                "a value is filled once: duplicate row and template binding",
                            ));
                        }
                        labels.extend(fixed);
                        args.extend(values);
                    }
                    self.add_writes(
                        scopes,
                        (d, l),
                        j,
                        row,
                        (&mut labels, &mut args),
                        &mut defaults,
                    )?;
                    // Imported defaults already use private arguments and a
                    // presence marker. Only direct fields need a fallback port.
                    defaults.retain(|&(position, _)| {
                        labels[position] < child.spec.data.len()
                            || child.selection_inputs.contains_key(&labels[position])
                    });
                    let fields = &scopes[scope.rows[&l]].fields;
                    if scope.keyed_rows.contains(&l) {
                        keys.record(row, fields, &labels, &args, site);
                    }
                }
                for i in 0..labels.len() {
                    let field = labels[i];
                    if scopes[row].selected_defaults.contains(&field) {
                        let marker = self.supplied_label(scopes, site, (row, field));
                        let yes = self.push(site, Form::Boolean(true), vec![]);
                        if defaults.iter().any(|&(position, _)| position == i) {
                            defaults.push((labels.len(), self.arguments.len()));
                        }
                        self.arguments.push(((row, marker), yes));
                        labels.push(marker);
                        args.push(yes);
                    }
                }
                let app = self.push(site, Form::Application(row, id, labels), args);
                self.row_defaults.extend(
                    defaults
                        .into_iter()
                        .map(|(position, argument)| (app, position, argument)),
                );
                items.push(app);
            }
            Error::check_sources(row_errors)?;
            self.literal_keys.push(keys);
            let fallback = self.push(&at, Form::Items(Elem::Inst(vec![row])), items);
            if fixed {
                return Ok(fallback);
            }
            return Ok(self.push(&at, Form::Rows((d, l)), vec![fallback]));
        }
        let list_type = match &data.value {
            DataValue::Definition {
                base: Some(base),
                value: None,
                ..
            } => Self::value_list_type(scopes, source, base, &at)?,
            _ => None,
        };
        if let Some((inner, parents)) = list_type {
            let elem = self.field_type(scopes, source, Some(field), inner, &at)?.0;
            if self.durations.contains(&(source, field)) {
                self.durations.insert((d, l));
            }
            if self.times.contains(&(source, field)) {
                self.times.insert((d, l));
            }
            let mut values = Vec::new();
            if !scope.selection_storage {
                // Inherit authored defaults, never the supplied value of
                // the parent field. Child rows are appended in source order.
                for declaration in parents.into_iter().chain([field]) {
                    let DataValue::Definition {
                        constraints, list, ..
                    } = &scopes[source].spec.data[declaration].value
                    else {
                        unreachable!("BUG: a list declaration is a definition")
                    };
                    for c in constraints.iter().flatten() {
                        use crate::compiler::parsing::TypeConstraintCommand as Command;
                        match c.command {
                            Command::Help
                            | Command::Minimum
                            | Command::Maximum
                            | Command::Suggest
                            | Command::Option
                            | Command::Options => continue,
                            Command::Add => {}
                            _ => {
                                return Err(error(
                                    Code::InvalidList,
                                    &span(&c.source_location),
                                    "invalid constraint on a list",
                                ))
                            }
                        }
                        let site = span(&c.source_location);
                        for arg in &c.args {
                            let crate::compiler::parsing::CommandArg::Literal(v) = arg else {
                                return Err(error(
                                    Code::InvalidList,
                                    &site,
                                    "expected a list literal",
                                ));
                            };
                            values.push(self.literal(scopes, d, v, &site)?);
                        }
                    }
                    if let Some(body) = list {
                        if body.key.is_some() || !body.option_rows.is_empty() {
                            return Err(error(
                                Code::InvalidList,
                                &at,
                                "expected an unkeyed value list without options",
                            ));
                        }
                        for row in &body.rows {
                            let crate::compiler::parsing::InstanceListRow::Values {
                                values: items,
                                source_location,
                            } = row
                            else {
                                return Err(error(Code::InvalidList, &at, "expected list values"));
                            };
                            let site = span(source_location);
                            for v in items {
                                values.push(match v {
                                    crate::compiler::parsing::WithRhs::Literal(v) => {
                                        self.literal(scopes, d, v, &site)?
                                    }
                                    crate::compiler::parsing::WithRhs::Reference { target } => {
                                        self.reference(scopes, d, target, &site)?
                                    }
                                });
                            }
                        }
                    }
                }
            }
            let fallback = self.push(&at, Form::Items(elem), values);
            if self.durations.contains(&(d, l)) {
                self.duration_items.insert(fallback);
            }
            if self.times.contains(&(d, l)) {
                self.time_items.insert(fallback);
            }
            return Ok(self.push(&at, Form::Rows((d, l)), vec![fallback]));
        }
        match &data.value {
            DataValue::Definition {
                base,
                value,
                list: None,
                ..
            } => {
                let ty = match base {
                    Some(base) => Some(self.field_type(scopes, source, Some(field), base, &at)?.0),
                    None if value.is_some() => None,
                    _ => {
                        return Err(error(
                            Code::IncompatibleDataTypes,
                            &at,
                            "unsupported input data type",
                        ))
                    }
                };
                let fallback = if scope.selection_storage && ty.is_some() {
                    None
                } else {
                    match inherited_fallback(scopes, source, data)? {
                        Some((owner, v, site)) => {
                            let imported = if owner == source {
                                None
                            } else {
                                self.import_receiver(scopes, source, owner, &site)?
                                    .map(|id| (owner, id))
                            };
                            Some(self.literal_in(scopes, d, imported, v, &site)?)
                        }
                        None => None,
                    }
                };
                if self.durations.contains(&(source, field)) {
                    self.durations.insert((d, l));
                }
                if self.times.contains(&(source, field))
                    || (ty.is_none()
                        && fallback.is_some_and(|id| matches!(self.nodes[id].form, Form::Time)))
                {
                    self.times.insert((d, l));
                }
                Ok(self.push(&at, Form::Given((d, l), ty), fallback.into_iter().collect()))
            }
            DataValue::Import {
                bindings,
                effective_ref,
                ..
            } => {
                if scope.open_fields.is_some() {
                    if let Some(&raw) = scope
                        .children
                        .get(&l)
                        .filter(|&&c| scopes[c].open_fields.is_some())
                    {
                        return Ok(self.apply_import(&at, (d, l), raw, l));
                    }
                }
                let mut values = Vec::new();
                let mut assigned = BTreeMap::new();
                for b in scope.expanded_bindings.get(&l).unwrap_or(bindings) {
                    let source = span(&b.source_location);
                    if let Some(previous) =
                        assigned.insert((&b.path.segments, &b.path.name), source.clone())
                    {
                        return Err(error(
                            Code::DuplicateBinding,
                            &source,
                            format!(
                                "duplicate binding for {} (previously bound at {}:{}..{})",
                                b.path.name, previous.file, previous.start, previous.end
                            ),
                        ));
                    }
                    if let UsesBindingRhs::References { targets } = &b.rhs {
                        if let Some(&child) = scope
                            .children
                            .get(&l)
                            .filter(|_| b.path.segments.is_empty())
                        {
                            // Reading a sibling of the bound input runs inside
                            // the child. Passing the projection as an argument
                            // would make the application depend on itself.
                            if let [target] = targets.as_slice() {
                                if target.segments.first() == Some(&data.reference.name) {
                                    let local = Reference {
                                        segments: target.segments[1..].to_vec(),
                                        name: target.name.clone(),
                                    };
                                    let value = self.reference(scopes, child, &local, &source)?;
                                    if self
                                        .bind_local_input(scopes, child, &b.path, value, &source)?
                                    {
                                        continue;
                                    }
                                }
                            }
                        }
                        if let Some(&child) = scope.children.get(&l) {
                            let mut route = Vec::new();
                            let owner = b.path.segments.iter().try_fold(child, |owner, part| {
                                let field = *scopes[owner].labels.get(part.as_str())?;
                                route.push((owner, field));
                                scopes[owner].children.get(&field).copied()
                            });
                            if let Some(destination) = owner.and_then(|d| {
                                Some((d, *scopes[d].labels.get(b.path.name.as_str())?))
                            }) {
                                let site = (d, l);
                                let start = self.forwards.get(&site).map_or(0, Vec::len);
                                if self.copied_rows(scopes, site, destination, targets, &source)? {
                                    if !route.is_empty() {
                                        let args =
                                            self.forwards.entry(site).or_default().split_off(start);
                                        for (label, mut arg) in args {
                                            let mut previous = site;
                                            for &next in &route {
                                                arg = self.port(
                                                    &scopes[next.0],
                                                    next.0,
                                                    previous,
                                                    arg,
                                                    &source,
                                                );
                                                previous = next;
                                            }
                                            // The ports so far carry the value through the
                                            // imports. The receiver reads the last of them.
                                            self.bindings.insert((destination.0, label), arg);
                                            self.forwards
                                                .entry(previous)
                                                .or_default()
                                                .push((label, arg));
                                        }
                                    }
                                    continue;
                                }
                            }
                        }
                    }
                    if let UsesBindingRhs::Literal(v) = &b.rhs {
                        if self.bind_local_amount(scopes, (d, l), &b.path, v, &source)? {
                            continue;
                        }
                    }
                    let arg = match &b.rhs {
                        UsesBindingRhs::Literal(v) => {
                            self.binding_literal(scopes, (d, l), &b.path, v, &source)?
                        }
                        UsesBindingRhs::References { targets } if targets.len() == 1 => {
                            let value = self.reference(scopes, d, &targets[0], &source)?;
                            let singleton = scope
                                .children
                                .get(&l)
                                .and_then(|&child| {
                                    super::resolve::binding_member(scopes, child, &b.path)
                                })
                                .filter(|&(owner, label)| scopes[owner].rows.contains_key(&label))
                                .and_then(|_| {
                                    super::resolve::binding_member(scopes, d, &targets[0])
                                })
                                .and_then(|(owner, label)| {
                                    scopes[owner].singleton_source(label, &targets[0])
                                });
                            match singleton {
                                Some(rows) => self.push(
                                    &source,
                                    Form::Items(Elem::Inst(rows.to_vec())),
                                    vec![value],
                                ),
                                None => value,
                            }
                        }
                        _ => {
                            return Err(error(
                                Code::InvalidBinding,
                                &source,
                                "a scalar binding requires one value",
                            ))
                        }
                    };
                    values.push((&b.path, arg, source));
                }
                let mut bound = BTreeMap::new();
                let mut apply = |g: &mut Graph, child: usize, app: usize| -> Result<usize, Error> {
                    if scope.spec.name == "#family" && scopes[child].needs_selection_key(scopes) {
                        let key = g.port(&scopes[child], child, (d, l), g.selection_keys[&d], &at);
                        g.selection_keys.insert(child, key);
                    }
                    for (path, arg, source) in &values {
                        let field = g.bind(scopes, (d, l), child, path, *arg, source)?;
                        if effective_ref.is_none() && scope.alternatives.contains_key(&l) {
                            let first = *bound.entry((&path.segments, &path.name)).or_insert(field);
                            check_constraints(scopes, d, first, field, source)?;
                        }
                    }
                    let app = if let Some(copy) = g.nested_copies.remove(&(d, l)) {
                        g.copy_fields(scopes, (d, l), child, copy, &at)?;
                        let names = g.row_names.entry(d).or_default();
                        let name = 2 * scope.labels.len() + names.len();
                        names.insert(name, data.reference.name.clone());
                        name
                    } else {
                        app
                    };
                    Ok(g.apply_import(&at, (d, l), child, app))
                };
                let Some(versions) = scope.alternatives.get(&l) else {
                    return apply(self, scope.children[&l], l);
                };
                self.selection(
                    scopes,
                    (d, &data.reference.name),
                    versions,
                    effective_ref.as_ref(),
                    &at,
                    apply,
                )
            }
            DataValue::Definition { .. } => Err(error(
                Code::InvalidList,
                &at,
                "Declare a list before adding rows.",
            )),
            DataValue::ImportList { .. } => unreachable!("BUG: a use names one spec"),
        }
    }

    fn shared_rows(
        &mut self,
        scopes: &[Scope],
        d: usize,
        name: String,
        joined: usize,
        at: &Span,
    ) -> usize {
        let label = self.change_label(scopes, &[d]);
        self.member(d, label, name, joined);
        self.push(at, Form::Name((d, label)), vec![])
    }

    fn written_row(
        &mut self,
        scopes: &[Scope],
        (d, row): (usize, usize),
        name: String,
        at: &Span,
        mut apply: impl FnMut(&mut Self, usize, usize) -> Result<usize, Error>,
    ) -> Result<usize, Error> {
        let versions = &scopes[row].catalog_versions;
        if !versions.is_empty() {
            return self.selection(
                scopes,
                (d, &name),
                versions,
                None,
                at,
                |graph, child, site| {
                    let application = graph.row_names[&d][&site].clone();
                    graph.selected_row_names.insert(application, name.clone());
                    apply(graph, child, site)
                },
            );
        }
        let names = self.row_names.entry(d).or_default();
        let site = 2 * scopes[d].labels.len() + names.len();
        names.insert(site, name);
        apply(self, row, site)
    }

    fn selection(
        &mut self,
        scopes: &[Scope],
        (d, name): (usize, &str),
        versions: &[(Option<u64>, usize)],
        selector: Option<&Reference>,
        at: &Span,
        mut apply: impl FnMut(&mut Self, usize, usize) -> Result<usize, Error>,
    ) -> Result<usize, Error> {
        let scope = &scopes[d];
        let defs: Vec<_> = versions.iter().map(|&(_, v)| v).collect();
        let key = match selector {
            Some(selector) => self.reference(scopes, d, selector, at)?,
            None => self.selection_keys[&d],
        };
        let mut parts = Vec::new();
        if versions[0].0.is_some() {
            parts.push(self.push(at, Form::Uncovered(defs.clone()), vec![]));
        }
        for &(start, child) in versions {
            if let Some(t) = start {
                let date = self.date(d, at, t);
                let condition = self.push(at, Form::Primitive(Op::Ge), vec![key, date]);
                parts.push(condition);
            }
            let names = self.row_names.entry(d).or_default();
            let app = 2 * scope.labels.len() + names.len();
            names.insert(
                app,
                format!(
                    "{}@{}",
                    name,
                    start.map_or_else(|| "-".into(), |t| t.to_string())
                ),
            );
            parts.push(apply(self, child, app)?);
        }
        Ok(self.push(at, Form::Selection(defs, key), parts))
    }

    // Each row supplies the open arguments to the very same selection
    // expression as its template. The applications themselves are fresh.
    fn selectable_rows(
        &mut self,
        scopes: &[Scope],
        d: usize,
        l: usize,
        alias: usize,
    ) -> Result<(), Error> {
        let s = &scopes[d];
        let at = span(&s.spec.data[l].source_location);
        let raw = s.rows[&l];
        let operand = self.push(&at, Form::Name((d, l)), vec![]);
        let item = self.push(&at, Form::Binder(operand, 0), vec![]);
        let body = if alias == l {
            let inputs = self.selection_inputs(scopes, raw, item, &at);
            let versions = &s.alternatives[&l];
            self.row_versions
                .insert(raw, versions.iter().map(|&(_, v)| v).collect());
            self.selection(
                scopes,
                (d, &s.spec.data[l].reference.name),
                versions,
                None,
                &at,
                |g, target, app| {
                    g.copy_book_rows(scopes, (d, alias), raw, item, target, &at);
                    let (labels, args) = g
                        .selected_arguments(scopes, (d, alias), target, &inputs, &at)?
                        .into_iter()
                        .unzip();
                    Ok(g.push(&at, Form::Application(target, app, labels), args))
                },
            )?
        } else {
            self.selected_copy(scopes, (d, alias), raw, item, &at, true)?
        };
        let map = self.push(&at, Form::Map, vec![operand, body]);
        self.roots.insert((d, s.labels.len() + l), map);
        Ok(())
    }

    fn selection_inputs(
        &mut self,
        scopes: &[Scope],
        raw: usize,
        item: usize,
        at: &Span,
    ) -> Vec<(Reference, usize, Option<usize>)> {
        let mut pending = vec![(raw, item, Vec::new())];
        let mut inputs = Vec::new();
        while let Some((owner, receiver, path)) = pending.pop() {
            let storage = &scopes[owner];
            for &field in storage.open_fields.as_ref().expect("BUG: row storage") {
                let (source, label) = storage
                    .selection_inputs
                    .get(&field)
                    .copied()
                    .unwrap_or((owner, field));
                let name = scopes[source].spec.data[label].reference.name.clone();
                let arg = self.push(at, Form::Projection((owner, field)), vec![receiver]);
                if let Some(&child) = storage.children.get(&field) {
                    // The inputs of a global are inputs of the request.
                    if scopes[child].global_alias.is_some() {
                        continue;
                    }
                    let mut nested = path.clone();
                    nested.push(name);
                    pending.push((child, arg, nested));
                } else {
                    let supplied = storage.selected_defaults.contains(&field).then(|| {
                        let marker = self.supplied_label(scopes, at, (owner, field));
                        self.push(at, Form::Projection((owner, marker)), vec![receiver])
                    });
                    inputs.push((
                        Reference {
                            segments: path.clone(),
                            name,
                        },
                        arg,
                        supplied,
                    ));
                }
            }
        }
        inputs
    }

    fn selected_arguments(
        &mut self,
        scopes: &[Scope],
        (d, alias): MemberId,
        target: usize,
        inputs: &[(Reference, usize, Option<usize>)],
        at: &Span,
    ) -> Result<Vec<(usize, usize)>, Error> {
        let mut supplied_args = Vec::new();
        for (path, raw_arg, supplied) in inputs {
            let Some(owner) = path.segments.iter().try_fold(target, |owner, part| {
                let scope = &scopes[owner];
                scope
                    .labels
                    .get(part.as_str())
                    .and_then(|l| scope.children.get(l))
                    .copied()
            }) else {
                continue;
            };
            let candidate = &scopes[owner];
            let Some(&label) = candidate
                .labels
                .get(path.name.as_str())
                .filter(|&&l| l < candidate.spec.data.len())
            else {
                continue;
            };
            let arg = *raw_arg;
            if let Some(marker) = supplied {
                if super::resolve::selected_fallback(scopes, owner, &candidate.spec.data[label])? {
                    let mut marker = *marker;
                    let mut site = (d, alias);
                    let mut receiver = target;
                    for part in &path.segments {
                        let scope = &scopes[receiver];
                        marker = self.port(scope, receiver, site, marker, at);
                        let field = scope.labels[part.as_str()];
                        site = (receiver, field);
                        receiver = scope.children[&field];
                    }
                    let present = self.port(candidate, owner, site, marker, at);
                    assert!(
                        self.row_supplied.insert((owner, label), present).is_none(),
                        "BUG: each row input has one supply marker"
                    );
                }
            }
            if path.segments.is_empty() && !candidate.mapped_children.contains_key(&label) {
                self.arguments.push(((target, label), arg));
                supplied_args.push((label, arg));
            } else {
                self.bind(scopes, (d, alias), target, path, arg, at)?;
            }
        }
        for (label, arg) in self.forwards.remove(&(d, alias)).into_iter().flatten() {
            supplied_args.push((label, arg));
        }
        Ok(supplied_args)
    }

    fn mapped_child_list(
        &mut self,
        scopes: &[Scope],
        d: usize,
        list: usize,
        raw: usize,
    ) -> Result<(), Error> {
        let s = &scopes[d];
        let at = span(&s.spec.data[list].source_location);
        let target = s.rows[&list];
        let operand = self.push(&at, Form::Name((d, list)), vec![]);
        let item = self.push(&at, Form::Binder(operand, 0), vec![]);
        let inputs = self.selection_inputs(scopes, raw, item, &at);
        let (mut labels, mut args) = if let Some(&alias) = s.templates.get(&list) {
            self.row_arguments(
                scopes,
                (d, target, s.labels.len() + list),
                alias,
                true,
                None,
                &at,
            )?
        } else {
            (Vec::new(), Vec::new())
        };
        for (label, arg) in self.selected_arguments(scopes, (d, list), target, &inputs, &at)? {
            labels.push(label);
            args.push(arg);
        }
        let derived = s.labels.len() + list;
        let body = self.push(&at, Form::Application(target, derived, labels), args);
        let map = self.push(&at, Form::Map, vec![operand, body]);
        self.roots.insert((d, derived), map);
        Ok(())
    }

    fn selected_copy(
        &mut self,
        scopes: &[Scope],
        (d, alias): MemberId,
        raw: usize,
        item: usize,
        at: &Span,
        fresh: bool,
    ) -> Result<usize, Error> {
        let s = &scopes[d];
        let selection = &self.nodes[self.roots[&(d, alias)]];
        let Form::Selection(defs, key) = &selection.form else {
            unreachable!("BUG: dynamic template has a selector")
        };
        let key = *key;
        let copies = &scopes[raw].row_candidates;
        let separate = fresh && !copies.is_empty();
        let defs = if separate {
            defs.iter().map(|d| copies[d]).collect()
        } else {
            defs.clone()
        };
        let mut parts = selection.parts.clone();
        let inputs = self.selection_inputs(scopes, raw, item, at);
        for part in &mut parts {
            let original = &self.nodes[*part];
            let Form::Application(target, application, labels) = &original.form else {
                if separate && matches!(original.form, Form::Uncovered(_)) {
                    *part = self.push(at, Form::Uncovered(defs.clone()), vec![]);
                }
                continue;
            };
            let target = if separate { copies[target] } else { *target };
            let application = *application;
            let mut labels = labels.clone();
            let mut args = original.parts.clone();
            if separate {
                let DataValue::Import { bindings, .. } = &s.spec.data[alias].value else {
                    unreachable!("BUG: a selectable template is an import")
                };
                assert_eq!(
                    bindings.len(),
                    args.len(),
                    "BUG: each explicit binding supplies one argument"
                );
                for (binding, arg) in bindings.iter().zip(args.drain(..)) {
                    self.bind(
                        scopes,
                        (d, alias),
                        target,
                        &binding.path,
                        arg,
                        &span(&binding.source_location),
                    )?;
                }
                labels.clear();
            }
            self.copy_book_rows(scopes, (d, alias), raw, item, target, at);
            for (label, arg) in self.selected_arguments(scopes, (d, alias), target, &inputs, at)? {
                labels.push(label);
                args.push(arg);
            }
            let app = if fresh {
                let names = self.row_names.entry(d).or_default();
                let app = 2 * s.labels.len() + names.len();
                names.insert(app, format!("#selected{app}"));
                app
            } else {
                application
            };
            *part = self.push(at, Form::Application(target, app, labels), args);
        }
        if fresh {
            self.row_versions.insert(raw, defs.clone());
        }
        Ok(self.push(at, Form::Selection(defs, key), parts))
    }

    // A configured list is a map over open storage. Read the bound field
    // through the original use. Each open field comes from the current row.
    fn configured(
        &mut self,
        scopes: &[Scope],
        d: usize,
        l: usize,
        alias: Option<usize>,
    ) -> Result<(), Error> {
        let scope = &scopes[d];
        let at = span(&scope.spec.data[l].source_location);
        let row = scope.rows[&l];
        let operand = self.push(&at, Form::Name((d, l)), vec![]);
        let derived = scope.labels.len() + l;
        let item = self.push(&at, Form::Binder(operand, 0), vec![]);
        let (template, source) = if let Some(alias) = alias {
            (
                scope.children[&alias],
                self.push(&at, Form::Name((d, alias)), vec![]),
            )
        } else {
            (
                scopes[row].storage.expect("BUG: book row has storage"),
                item,
            )
        };
        let copy = RowCopy {
            template,
            instance: item,
            source,
        };
        self.copy_fields(scopes, (d, l), row, copy, &at)?;
        let body = self.apply_import(&at, (d, l), row, derived);
        let map = self.push(&at, Form::Map, vec![operand, body]);
        self.roots.insert((d, derived), map);
        Ok(())
    }

    /// Carry what a written row fills on a global to the calculated row. The
    /// selected version of the row can order its fields differently.
    fn copy_book_rows(
        &mut self,
        scopes: &[Scope],
        site: MemberId,
        raw: usize,
        instance: usize,
        target: usize,
        at: &Span,
    ) {
        let scope = &scopes[target];
        let assignments = self
            .book_assignments
            .range((raw, 0, 0)..=(raw, usize::MAX, usize::MAX))
            .filter_map(|(&(_, field, member), &ports)| {
                let from = &scopes[raw];
                let input = &scopes[from.children[&field]].spec.data[member];
                let label = scope
                    .labels
                    .get(from.spec.data[field].reference.name.as_str())?;
                let &global = scope.children.get(label)?;
                let &member = scopes[global].labels.get(input.reference.name.as_str())?;
                Some(((global, member), ports))
            })
            .collect::<Vec<_>>();
        for (destination, (value, flag)) in assignments {
            let [source, present] = [value, flag].map(|port| {
                let read = self.push(at, Form::Projection((raw, port)), vec![instance]);
                self.port(scope, target, site, read, at)
            });
            self.book_overrides.insert(destination, (source, present));
        }
    }

    // Child applications run in their calculated parent. Carry both the
    // open instance and the original template down a split child path so
    // its local rules can depend on either, without capturing the outer binder.
    fn copy_fields(
        &mut self,
        scopes: &[Scope],
        site: MemberId,
        target: usize,
        copy: RowCopy,
        at: &Span,
    ) -> Result<(), Error> {
        let scope = &scopes[target];
        let raw = scope.storage.expect("BUG: configured rows have storage");
        let open = scopes[raw]
            .open_fields
            .as_ref()
            .expect("BUG: storage fields");
        self.copy_book_rows(scopes, site, raw, copy.instance, target, at);
        for field in 0..scope.spec.data.len() {
            if scope.recursive_template == Some(field) {
                continue;
            }
            // A shared input reaches its global at the request, unless the
            // template binds it.
            if scope.global_alias.is_some()
                && !open.contains(&field)
                && !scope.children.contains_key(&field)
                && !self.bindings.contains_key(&(copy.template, field))
            {
                continue;
            }
            if let Some(&child) = scope
                .children
                .get(&field)
                .filter(|&&c| scopes[c].global_alias.is_some() && scopes[c].storage.is_none())
            {
                if copy.template != raw {
                    let original = scopes[copy.template].children[&field];
                    for l in 0..scopes[original].spec.data.len() {
                        if self.bindings.contains_key(&(original, l)) {
                            let instance = self.push(
                                at,
                                Form::Projection((copy.template, field)),
                                vec![copy.source],
                            );
                            let value =
                                self.push(at, Form::Projection((original, l)), vec![instance]);
                            let arg = self.port(scope, target, site, value, at);
                            self.bindings.insert((child, l), arg);
                            self.forwards
                                .entry((target, field))
                                .or_default()
                                .push((l, arg));
                        }
                    }
                }
                continue;
            }
            if self.bindings.contains_key(&(target, field)) {
                continue;
            }
            let (owner, receiver) = if open.contains(&field) {
                (
                    scopes[site.0]
                        .forwarded_rows
                        .get(&site.1)
                        .copied()
                        .unwrap_or(raw),
                    copy.instance,
                )
            } else {
                (copy.template, copy.source)
            };
            let arg = self.push(at, Form::Projection((owner, field)), vec![receiver]);
            if scope
                .children
                .get(&field)
                .is_some_and(|&child| scopes[child].storage.is_some())
            {
                let source = self.push(
                    at,
                    Form::Projection((copy.template, field)),
                    vec![copy.source],
                );
                let nested = RowCopy {
                    template: scopes[copy.template].children[&field],
                    instance: self.port(scope, target, site, arg, at),
                    source: self.port(scope, target, site, source, at),
                };
                self.nested_copies.insert((target, field), nested);
                continue;
            }
            let label = if scope.nested_selection(scopes, field) {
                let port = scope.labels.len() + field;
                let root = self.push(at, Form::Argument((target, port)), vec![]);
                self.member(target, port, format!("#template{field}"), root);
                port
            } else {
                field
            };
            if open.contains(&field) && self.amount_table(scopes, (target, label), at)?.is_some() {
                self.amount_bindings.insert((target, label));
            }
            self.bindings.insert((target, label), arg);
            self.forwards.entry(site).or_default().push((label, arg));
        }
        Ok(())
    }

    fn check_unique(&mut self, at: &Span, fields: &[usize], row: usize, raw: usize) -> usize {
        if fields.is_empty() {
            return raw;
        }
        self.when_unique(at, fields, row, raw, raw)
    }

    fn when_unique(
        &mut self,
        at: &Span,
        fields: &[usize],
        row: usize,
        raw: usize,
        value: usize,
    ) -> usize {
        let unique = self.push(at, Form::Unique(row, fields.to_vec()), vec![raw]);
        let duplicate = self.push(at, Form::Primitive(Op::Not), vec![unique]);
        let failure = self.push(
            at,
            Form::Violation(crate::runtime::goal::DUPLICATE_KEY, value),
            vec![],
        );
        self.push(at, Form::Choose, vec![value, duplicate, failure])
    }

    /// A row cannot take a value from a member that reads the rows of the list it is in.
    fn check_dictating(&self, dependencies: &[Vec<usize>]) -> Result<(), Error> {
        for ((d, member), list, at) in &self.dictating {
            let rows = self.roots[&(*d, *list)];
            let mut seen = vec![false; self.nodes.len()];
            let mut pending = vec![self.roots[&(*d, *member)]];
            while let Some(id) = pending.pop() {
                if id == rows {
                    return Err(Error::cycle(vec![at.clone(), self.nodes[rows].at.clone()]));
                }
                if !std::mem::replace(&mut seen[id], true) {
                    pending.extend(&dependencies[id]);
                }
            }
        }
        Ok(())
    }

    fn check_sealed(&self, scopes: &[Scope], dependencies: &[Vec<usize>]) -> Result<(), Error> {
        if self.sealed_rows.is_empty() {
            return Ok(());
        }
        let mut demanded = vec![false; self.nodes.len()];
        let mut pending = self
            .roots
            .iter()
            .filter_map(|(&(d, _), &id)| (d == scopes[d].request_root).then_some(id))
            .collect::<Vec<_>>();
        while let Some(id) = pending.pop() {
            if !std::mem::replace(&mut demanded[id], true) {
                match &self.nodes[id].form {
                    // A unit reads its size, not the whole instance.
                    Form::NamedUnit(unit) => {
                        pending.extend(self.measures.size_ids(self.nodes[id].parts[0], unit));
                    }
                    Form::Compound(_, factors) => {
                        for ((unit, _), &receiver) in factors.iter().zip(&self.nodes[id].parts) {
                            pending.extend(self.measures.size_ids(receiver, unit));
                        }
                    }
                    _ => pending.extend(&dependencies[id]),
                }
            }
        }
        for (root, name) in &self.sealed_rows {
            let mut work = vec![*root];
            let mut seen = std::collections::BTreeSet::new();
            while let Some(app) = work.pop() {
                if !seen.insert(app) {
                    continue;
                }
                let Form::Application(d, _, bound) = &self.nodes[app].form else {
                    unreachable!("BUG: written row is an application")
                };
                let members = self.roots.range((*d, 0)..=(*d, usize::MAX));
                // A nested instance used as a whole (including a written
                // default row) must be closed. For a projection we know
                // which members the consumer actually needs.
                let projected = app == *root || members.clone().any(|(_, &id)| demanded[id]);
                for (&(_, label), &id) in members {
                    if bound.contains(&label)
                        || (projected
                            && !demanded[id]
                            && !matches!(self.nodes[id].form, Form::Rows(_)))
                    {
                        continue;
                    }
                    let mut nodes = vec![id];
                    let mut visited = std::collections::BTreeSet::new();
                    while let Some(n) = nodes.pop() {
                        if !visited.insert(n) {
                            continue;
                        }
                        let item = &self.nodes[n];
                        let open = match &item.form {
                            // Book inputs are shared across rows. Lists always
                            // have a fallback, whose rows we still visit via parts.
                            Form::Given((owner, _), _) => {
                                item.parts.is_empty() && scopes[*owner].global_alias.is_none()
                            }
                            // A list that another spec declares fills these fields only
                            // in its own rows.
                            Form::Argument((owner, input)) => {
                                owner == d && *input == label && *input < scopes[*d].spec.data.len()
                            }
                            _ => false,
                        };
                        match &item.form {
                            Form::Given((owner, input), _) | Form::Argument((owner, input))
                                if open =>
                            {
                                let field = scopes[*owner]
                                    .spec
                                    .data
                                    .get(*input)
                                    .map(|data| &data.reference.name)
                                    .or_else(|| self.extra.get(owner)?.get(input))
                                    .expect("BUG: unbound input has a declaration");
                                return Err(error(
                                    Code::InvalidBinding,
                                    &self.nodes[*root].at,
                                    format!("{name} leaves {field} open"),
                                ));
                            }
                            Form::Application(..) => work.push(n),
                            _ => {}
                        }
                        nodes.extend_from_slice(&item.parts);
                    }
                }
            }
        }
        Ok(())
    }

    fn expression(
        &mut self,
        scopes: &[Scope],
        d: usize,
        rule: &str,
        e: &crate::compiler::parsing::Expression,
        at: &Span,
    ) -> Result<usize, Error> {
        use crate::compiler::parsing::{ListCommand as List, ListPredicate::Instance};
        let label = scopes[d].labels[rule];
        let mut lists = instances::Expressions {
            scopes,
            d,
            rule: label,
            table: &e.table,
            known: BTreeMap::new(),
        };
        // Cast and rounding diagnostics share a table and render only on failure.
        let mut diagnostic_source = None;
        let mut source = || {
            diagnostic_source
                .get_or_insert_with(|| std::sync::Arc::new(e.clone()))
                .clone()
        };
        let mut written_keys = BTreeMap::<_, keys::LiteralKeys>::new();
        let mut views = std::collections::BTreeSet::new();
        let mut written = self
            .written
            .get(&(d, rule.to_owned()))
            .copied()
            .unwrap_or_default();
        let mut row_lists = BTreeMap::new();
        let mut last_row = BTreeMap::new();
        let mut named_lists = BTreeMap::new();
        let mut shared_rows = std::collections::BTreeSet::new();
        for i in e.table.ids() {
            if let ExpressionKind::ListCommand { list, command } = e.table.kind(i) {
                let origin = row_lists.get(list).copied().unwrap_or(*list);
                row_lists.insert(i, origin);
                match command {
                    List::Add { .. } => {
                        named_lists.entry(origin).or_insert(i);
                        last_row.insert(origin, i);
                    }
                    // Average reads the same rows for the total and the count.
                    // Positional find also reads them for the bounds check.
                    List::Avg { .. } | List::Find { .. } => {
                        if let Some(row) = last_row.remove(&origin) {
                            shared_rows.insert(row);
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut binders = Vec::new();
        let mut contexts = vec![None; e.table.len()];
        let mut stack = vec![e.at(e.root)];
        while let Some(node) = stack.pop() {
            let context = contexts[node.id.index()];
            let start = stack.len();
            node.push_children(&mut stack);
            for child in &stack[start..] {
                contexts[child.id.index()] = context;
            }
            let ExpressionKind::ListCommand { list, command } = node.kind() else {
                continue;
            };
            let (arg, instance) = match command {
                List::Any {
                    form: crate::compiler::parsing::ListPredicate::Value { expr },
                }
                | List::All {
                    form: crate::compiler::parsing::ListPredicate::Value { expr },
                }
                | List::Where {
                    form: crate::compiler::parsing::ListPredicate::Value { expr },
                } => (*expr, false),
                List::Avg {
                    argument: Some(arg),
                }
                | List::Min {
                    argument: Some(arg),
                }
                | List::Max {
                    argument: Some(arg),
                }
                | List::Sum {
                    argument: Some(arg),
                }
                | List::Product {
                    argument: Some(arg),
                }
                | List::Sort {
                    argument: Some(arg),
                    ..
                }
                | List::Any {
                    form: Instance { expr: arg },
                }
                | List::All {
                    form: Instance { expr: arg },
                }
                | List::Where {
                    form: Instance { expr: arg },
                } => (*arg, true),
                _ => continue,
            };
            let mut qualifier: &[String] = &[];
            let row = if instance {
                let origin = row_lists[&node.id];
                let location = e.table.source(origin).map(span);
                let at = location.as_ref().unwrap_or(at);
                let name = match e.table.kind(origin) {
                    ExpressionKind::Reference(reference) => {
                        qualifier = &reference.segments;
                        reference.name.as_str()
                    }
                    ExpressionKind::ListType { .. } | ExpressionKind::List => rule,
                    _ => return Err(error(Code::InvalidList, at, "expected a row list")),
                };
                let rows = known_instances(&mut lists, &binders, context, *list, at)?
                    .filter(|found| found.list && !found.rows.is_empty())
                    .ok_or_else(|| error(Code::InvalidList, at, "expected a list of instances"))?
                    .rows;
                Some((rows, name))
            } else {
                None
            };
            contexts[arg.index()] = Some(binders.len());
            binders.push(ListBinder {
                rule,
                qualifier,
                parent: context,
                operand: list.index(),
                row,
            });
        }
        let mut ids = Vec::new();
        for i in e.table.ids() {
            let location = e.table.source(i).map(span);
            let at = location.as_ref().unwrap_or(at);
            let id = match e.table.kind(i) {
                ExpressionKind::ListType { element } => {
                    let ParentType::List { inner } = element else {
                        unreachable!("BUG: a list type has an element")
                    };
                    let row = instances::typed_list(element)
                        .and_then(|name| scopes[d].typed_rows.get(&(label, name)));
                    let (ty, duration) = match row {
                        Some(&row) => (
                            Elem::Inst(
                                self.row_versions
                                    .get(&row)
                                    .cloned()
                                    .unwrap_or_else(|| vec![row]),
                            ),
                            false,
                        ),
                        None => self.field_type(scopes, d, None, inner, at)?,
                    };
                    let items = self.push(at, Form::Items(ty), vec![]);
                    if duration {
                        self.duration_items.insert(items);
                    }
                    items
                }
                ExpressionKind::List => {
                    // The instances that the list starts with give its rows their type.
                    let named = match named_lists.get(&i) {
                        Some(&with) => {
                            known_instances(&mut lists, &binders, contexts[i.index()], with, at)?
                        }
                        None => None,
                    };
                    let rows = named
                        .map(|found| found.rows)
                        .filter(|rows| !rows.is_empty())
                        .ok_or_else(|| {
                            error(Code::InvalidList,
                                at,
                                "`spec list` holds the instances that it names, as in `spec list -> add alpha, beta`. For other lists, specify the data type of the elements, as in `number list`",
                            )
                        })?;
                    let rows = definitions(scopes, &rows);
                    self.push(at, Form::Items(Elem::Inst(rows)), vec![])
                }
                ExpressionKind::UnitConversion(arg, target) => {
                    let value = ids[arg.index()];
                    match target {
                        crate::compiler::parsing::ConversionTarget::Unit { unit_name } => {
                            let mut context = contexts[i.index()];
                            let mut depth = 0;
                            let mut selected = None;
                            while let Some(index) = context {
                                let binding = &binders[index];
                                if let Some((row, alias)) = binding.one_spec(scopes) {
                                    if let Some(path) = unit_name
                                        .strip_prefix(alias)
                                        .and_then(|tail| tail.strip_prefix('.'))
                                    {
                                        if selected.is_some() {
                                            return Err(error(
                                                Code::AmbiguousUnit,
                                                at,
                                                format!("ambiguous row unit {unit_name}"),
                                            ));
                                        }
                                        selected = Some((row, binding.operand, depth, path));
                                    }
                                }
                                depth += 1;
                                context = binding.parent;
                            }
                            // Another list of the same spec names the rows of the
                            // nearest list command.
                            if selected.is_none() {
                                let mut context = contexts[i.index()];
                                let mut depth = 0;
                                while let Some(index) = context.filter(|_| selected.is_none()) {
                                    let binding = &binders[index];
                                    selected = binding.one_spec(scopes).and_then(|(row, _)| {
                                        let path = Self::row_unit(scopes, d, row, unit_name)?;
                                        Some((row, binding.operand, depth, path))
                                    });
                                    depth += 1;
                                    context = binding.parent;
                                }
                            }
                            let factor = match selected {
                                Some((row, _, _, path)) => {
                                    self.ratio_factor(scopes, row, path, at)?
                                }
                                None => self.ratio_factor(scopes, d, unit_name, at)?,
                            };
                            if let Some(factor) = factor {
                                let id = self.push(at, Form::Primitive(Op::ToRatio), vec![value]);
                                self.formats
                                    .insert(id, Format::Ratio(unit_name.clone(), factor).into());
                                id
                            } else {
                                let unit = if let Some((row, operand, depth, path)) = selected {
                                    let binder =
                                        self.push(at, Form::Binder(ids[operand], depth), vec![]);
                                    self.literal_unit(scopes, row, Some(binder), path, at)?
                                } else if Self::names_rows(scopes, d, unit_name) {
                                    // Resolved in `row_casts`.
                                    self.push(
                                        at,
                                        Form::Number(crate::runtime::math::rationals::from_i64(0)),
                                        vec![],
                                    )
                                } else {
                                    self.conversion_unit(scopes, d, value, unit_name, at)?
                                };
                                let id = self.push(at, Form::Cast(d), vec![value, unit]);
                                self.cast_sources.insert(id, (source(), i));
                                if selected.is_none() && Self::names_rows(scopes, d, unit_name) {
                                    self.row_casts.push(row_units::RowCast {
                                        d,
                                        cast: id,
                                        path: unit_name.clone(),
                                    });
                                } else {
                                    self.amount_format(scopes, d, id, unit_name, unit);
                                }
                                id
                            }
                        }
                        crate::compiler::parsing::ConversionTarget::Type(
                            crate::compiler::parsing::ConversionTypeKind::Time,
                        ) => self.push(at, Form::AsTime(d), vec![value]),
                        crate::compiler::parsing::ConversionTarget::Type(
                            crate::compiler::parsing::ConversionTypeKind::Number,
                        ) => {
                            let operand = &self.nodes[value];
                            // An explicit rounding step also fixes the result's unit.
                            // The literal is magnitude * unit, so divide by the unit
                            // alone, not by the size of the rounding increment.
                            let unit = match (&operand.form, operand.parts.as_slice()) {
                                (Form::Cast(_), [_, unit]) => Some(*unit),
                                (Form::Primitive(Op::Round | Op::Floor | Op::Ceil), [_, step])
                                    if matches!(
                                        self.nodes[*step].form,
                                        Form::Primitive(Op::Mul)
                                    ) =>
                                {
                                    Some(self.nodes[*step].parts[1])
                                }
                                _ => None,
                            };
                            if let Some(unit) = unit {
                                self.push(at, Form::Primitive(Op::Div), vec![value, unit])
                            } else {
                                self.push(at, Form::Primitive(Op::ToNumber), vec![value])
                            }
                        }
                        crate::compiler::parsing::ConversionTarget::Type(
                            crate::compiler::parsing::ConversionTypeKind::Ratio,
                        ) => self.push(at, Form::Primitive(Op::ToRatio), vec![value]),
                        crate::compiler::parsing::ConversionTarget::Type(
                            target @ (crate::compiler::parsing::ConversionTypeKind::Date
                            | crate::compiler::parsing::ConversionTypeKind::Boolean
                            | crate::compiler::parsing::ConversionTypeKind::Measure),
                        ) => {
                            return Err(error(
                                Code::InvalidConversion,
                                at,
                                format!("cannot convert a value to {target}"),
                            ))
                        }
                    }
                }
                ExpressionKind::ImplicitRowValue => {
                    let index = contexts[i.index()]
                        .filter(|&j| binders[j].row.is_none())
                        .ok_or_else(|| {
                            error(Code::InvalidList, at, "expected a value list predicate")
                        })?;
                    self.push(at, Form::Binder(ids[binders[index].operand], 0), vec![])
                }
                ExpressionKind::ResultIsVeto(operand) => {
                    self.push(at, Form::IsVeto, vec![ids[operand.index()]])
                }
                ExpressionKind::Literal(v) => {
                    let mut context = contexts[i.index()];
                    let mut depth = 0;
                    let mut receiver = None;
                    if let ParsedValue::NumberWithUnit(_, name) = v {
                        while let Some(index) = context {
                            let binding = &binders[index];
                            if let Some((row, alias)) = binding.one_spec(scopes) {
                                if let Some(local) = self.local_amount(row, alias, v) {
                                    if receiver.is_some() {
                                        return Err(error(
                                            Code::AmbiguousUnit,
                                            at,
                                            format!("qualify ambiguous row unit {name}"),
                                        ));
                                    }
                                    receiver = Some((row, binding.operand, depth, local));
                                }
                            }
                            depth += 1;
                            context = binding.parent;
                        }
                    }
                    if receiver.is_none() {
                        let mut context = contexts[i.index()];
                        let mut depth = 0;
                        while let Some(index) = context.filter(|_| receiver.is_none()) {
                            let binding = &binders[index];
                            receiver = binding.one_spec(scopes).and_then(|(row, _)| {
                                let local = self.row_literal(scopes, d, row, v, at)?;
                                Some((row, binding.operand, depth, local))
                            });
                            depth += 1;
                            context = binding.parent;
                        }
                    }
                    if let Some((row, operand, depth, local)) = receiver {
                        let binder = self.push(at, Form::Binder(ids[operand], depth), vec![]);
                        self.literal_in(scopes, d, Some((row, binder)), &local, at)?
                    } else {
                        self.literal(scopes, d, v, at)?
                    }
                }
                ExpressionKind::Reference(r) => {
                    if let Some(field) = row_field(scopes, d, &binders, contexts[i.index()], r, at)?
                    {
                        self.row_references.insert(
                            (d, at.start, at.end),
                            r.segments.len() - field.path.segments.len(),
                        );
                        let operand = ids[field.operand];
                        let binder = self.push(at, Form::Binder(operand, field.depth), vec![]);
                        self.read(scopes, d, &field.rows, &field.path, at, binder)?
                    } else {
                        self.reference(scopes, d, r, at)?
                    }
                }
                ExpressionKind::ListCommand { list, command } => {
                    let is_view = views.contains(list);
                    if is_view {
                        views.insert(i);
                    }
                    let operand = ids[list.index()];
                    let (form, arg) = match command {
                        List::Sum { argument: None }
                        | List::Product { argument: None }
                        | List::Sort { argument: None, .. } => {
                            let item = self.push(at, Form::Binder(operand, 0), vec![]);
                            let form = match command {
                                List::Sum { .. } => Form::Sum,
                                List::Product { .. } => Form::Product,
                                List::Sort { descending, .. } => Form::Sort(*descending),
                                _ => unreachable!("BUG: direct list operation"),
                            };
                            (form, Some(item))
                        }
                        List::Avg { argument }
                        | List::Min { argument }
                        | List::Max { argument } => {
                            let value = if let Some(arg) = argument {
                                ids[arg.index()]
                            } else {
                                self.push(at, Form::Binder(operand, 0), vec![])
                            };
                            if matches!(command, List::Avg { .. }) {
                                let sum = self.push(at, Form::Sum, vec![operand, value]);
                                let one = self.push(
                                    at,
                                    Form::Number(crate::runtime::math::rationals::from_i64(1)),
                                    vec![],
                                );
                                let count = self.push(at, Form::Sum, vec![operand, one]);
                                let zero = self.push(
                                    at,
                                    Form::Number(crate::runtime::math::rationals::from_i64(0)),
                                    vec![],
                                );
                                let empty =
                                    self.push(at, Form::Primitive(Op::Is), vec![count, zero]);
                                let mean =
                                    self.push(at, Form::Primitive(Op::Div), vec![sum, count]);
                                let violation = self.push(
                                    at,
                                    Form::Violation(crate::runtime::goal::LIST_EMPTY, mean),
                                    vec![],
                                );
                                ids.push(self.push(at, Form::Choose, vec![mean, empty, violation]));
                            } else {
                                let values = if argument.is_some() {
                                    self.push(at, Form::Map, vec![operand, value])
                                } else {
                                    operand
                                };
                                let item = self.push(at, Form::Binder(values, 0), vec![]);
                                let sorted = self.push(
                                    at,
                                    Form::Sort(matches!(command, List::Max { .. })),
                                    vec![values, item],
                                );
                                ids.push(self.push(at, Form::First, vec![sorted]));
                            }
                            continue;
                        }
                        List::Sum {
                            argument: Some(arg),
                        } => (Form::Sum, Some(ids[arg.index()])),
                        List::Product {
                            argument: Some(arg),
                        } => (Form::Product, Some(ids[arg.index()])),
                        List::Count => (
                            Form::Sum,
                            Some(self.push(
                                at,
                                Form::Number(crate::runtime::math::rationals::from_i64(1)),
                                vec![],
                            )),
                        ),
                        List::Any {
                            form:
                                Instance { expr }
                                | crate::compiler::parsing::ListPredicate::Value { expr },
                        } => (Form::Any, Some(ids[expr.index()])),
                        List::All {
                            form:
                                Instance { expr }
                                | crate::compiler::parsing::ListPredicate::Value { expr },
                        } => (Form::All, Some(ids[expr.index()])),
                        List::Where {
                            form:
                                Instance { expr }
                                | crate::compiler::parsing::ListPredicate::Value { expr },
                        } => (Form::Filter, Some(ids[expr.index()])),
                        List::Sort {
                            argument: Some(arg),
                            descending,
                        } => (Form::Sort(*descending), Some(ids[arg.index()])),
                        List::Top { n } => (Form::Top, Some(ids[n.index()])),
                        List::Add {
                            rows: crate::compiler::parsing::ListAddRows::Values(values),
                        } => {
                            let context = contexts[i.index()];
                            let rows = known_instances(&mut lists, &binders, context, *list, at)?
                                .filter(|found| found.list)
                                .map(|found| found.rows);
                            let result = known_instances(&mut lists, &binders, context, i, at)?;
                            if matches!(
                                e.table.kind(row_lists[&i]),
                                ExpressionKind::ListType { .. }
                            ) && result
                                .as_ref()
                                .is_some_and(|found| instances::mixed(scopes, &found.rows))
                            {
                                return Err(error(Code::InvalidList, at, "A typed list takes rows of one spec. Write `spec list` to combine instances of different specs."));
                            }
                            let keyed = result.is_some_and(|found| {
                                found.rows.iter().any(|&row| !scopes[row].fields.is_empty())
                            });
                            if let [value] = values.as_slice() {
                                if matches!(e.table.kind(*value), ExpressionKind::Reference(_)) {
                                    let added =
                                        known_instances(&mut lists, &binders, context, *value, at)?;
                                    if rows.is_some() && added.is_some_and(|added| added.list) {
                                        ids.push(self.push(
                                            at,
                                            Form::Append,
                                            vec![operand, ids[value.index()]],
                                        ));
                                        continue;
                                    }
                                }
                            }
                            let before = written;
                            let mut extra = Vec::new();
                            for value in values {
                                let arg = ids[value.index()];
                                if let (Some(rows), Form::Name((owner, alias))) =
                                    (&rows, &self.nodes[arg].form)
                                {
                                    if *owner == d
                                        && (scopes[d].children.contains_key(alias)
                                            || (scopes[d].inherited(*alias)
                                                && scopes[d].alternatives.contains_key(alias)))
                                    {
                                        let alias = *alias;
                                        let sources = instances_of(&scopes[d], alias);
                                        let row = lists.row(rows, &sources);
                                        written += 1;
                                        extra.push(self.written_row(
                                            scopes,
                                            (d, row),
                                            format!("{rule}.{written}"),
                                            at,
                                            |g, child, site| {
                                                let (labels, args) = g.row_arguments(
                                                    scopes,
                                                    (d, child, site),
                                                    alias,
                                                    true,
                                                    None,
                                                    at,
                                                )?;
                                                Ok(g.push(
                                                    at,
                                                    Form::Application(child, site, labels),
                                                    args,
                                                ))
                                            },
                                        )?);
                                        continue;
                                    }
                                }
                                extra.push(arg);
                            }
                            assert!(!extra.is_empty(), "BUG: add requires at least one value");
                            let extra = self.push(at, Form::AddedItems(operand), extra);
                            if written != before
                                && contexts[i.index()].is_none()
                                && (shared_rows.contains(&i) || keyed)
                            {
                                let joined = self.push(at, Form::Append, vec![operand, extra]);
                                ids.push(self.shared_rows(
                                    scopes,
                                    d,
                                    format!("{rule}#rows{written}"),
                                    joined,
                                    at,
                                ));
                                continue;
                            }
                            (Form::Append, Some(extra))
                        }
                        List::Key { .. } => {
                            let row = match e.table.kind(row_lists[&i]) {
                                ExpressionKind::Reference(r) if !r.segments.is_empty() => None,
                                ExpressionKind::Reference(_)
                                | ExpressionKind::ListType { .. }
                                | ExpressionKind::List => known_instances(
                                    &mut lists,
                                    &binders,
                                    contexts[i.index()],
                                    i,
                                    at,
                                )?,
                                _ => None,
                            }
                            .and_then(|found| found.rows.first().copied())
                            .filter(|&row| !scopes[row].fields.is_empty())
                            .ok_or_else(|| {
                                error(
                                    Code::InvalidList,
                                    at,
                                    "expected a local list of instances for a key",
                                )
                            })?;
                            views.insert(i);
                            let checked = self.check_unique(at, &scopes[row].fields, row, operand);
                            ids.push(checked);
                            continue;
                        }
                        List::Add {
                            rows: crate::compiler::parsing::ListAddRows::FieldPairs(pairs),
                        } => {
                            let (row, declared_key) = {
                                let context = contexts[i.index()];
                                let start = row_lists[&i];
                                let Instances { rows, keyed, .. } =
                                    known_instances(&mut lists, &binders, context, start, at)?
                                        .filter(|found| found.list)
                                        .ok_or_else(|| {
                                            error(
                                                Code::InvalidList,
                                                at,
                                                "expected a list of instances",
                                            )
                                        })?;
                                if rows.is_empty() || instances::mixed(scopes, &rows) {
                                    return Err(error(Code::InvalidRow,
                                        at,
                                        "a row of values needs the spec that it fills. Start the list with that spec, as in `alpha list`, or name an instance",
                                    ));
                                }
                                (rows[0], keyed)
                            };
                            let target = &scopes[row];
                            written += 1;
                            let keyed = match e.table.kind(row_lists[&i]) {
                                ExpressionKind::ListType { .. } => {
                                    scopes[d].keyed_rows.contains(&label)
                                }
                                _ => is_view || declared_key,
                            };
                            let fields = if keyed { target.fields.as_slice() } else { &[] };
                            let representative = row;
                            let apply = |g: &mut Graph, row: usize, site: usize| {
                                let target = &scopes[row];
                                let mut labels = Vec::new();
                                let mut args = Vec::new();
                                if let Some(raw) = target.storage {
                                    if let ExpressionKind::Reference(r) =
                                        e.table.kind(row_lists[&i])
                                    {
                                        if let Some(alias) = scopes[d]
                                            .labels
                                            .get(r.name.as_str())
                                            .and_then(|l| scopes[d].templates.get(l))
                                        {
                                            let template = scopes[d].children[alias];
                                            let receiver =
                                                g.push(at, Form::Name((d, *alias)), vec![]);
                                            let open = scopes[raw]
                                                .open_fields
                                                .as_ref()
                                                .expect("BUG: configured row has storage");
                                            for field in 0..target.spec.data.len() {
                                                if !open.contains(&field) {
                                                    let value = g.push(
                                                        at,
                                                        Form::Projection((template, field)),
                                                        vec![receiver],
                                                    );
                                                    labels.push(field);
                                                    args.push(value);
                                                    g.arguments.push(((row, field), value));
                                                }
                                            }
                                        }
                                    }
                                }
                                if let ExpressionKind::ListType {
                                    element: ParentType::List { inner },
                                } = e.table.kind(row_lists[&i])
                                {
                                    if let ParentType::Custom { name } = inner.as_ref() {
                                        if let Some(&alias) = scopes[d]
                                            .labels
                                            .get(name.as_str())
                                            .filter(|l| scopes[d].children.contains_key(l))
                                        {
                                            let (fixed, values) = g.row_arguments(
                                                scopes,
                                                (d, row, site),
                                                alias,
                                                false,
                                                None,
                                                at,
                                            )?;
                                            labels.extend(fixed);
                                            args.extend(values);
                                        }
                                    }
                                }
                                let sealed = labels.len();
                                for (field, expr) in pairs {
                                    let Some(&label) =
                                        target.labels.get(field.name.as_str()).filter(|&&l| {
                                            field.segments.is_empty()
                                                && matches!(
                                                    target.spec.data.get(l).map(|d| &d.value),
                                                    Some(DataValue::Definition { .. })
                                                )
                                        })
                                    else {
                                        return Err(error(
                                            Code::InvalidRow,
                                            at,
                                            format!("expected an open row field {}", field.name),
                                        ));
                                    };
                                    if labels[..sealed].contains(&label) {
                                        return Err(error(Code::DuplicateBinding, at,format!("a value is filled once: {} is bound by the list template", field.name)));
                                    }
                                    if labels.contains(&label) {
                                        return Err(error(
                                            Code::DuplicateBinding,
                                            at,
                                            format!("duplicate row field {}", field.name),
                                        ));
                                    }
                                    if row != representative {
                                        let first =
                                            scopes[representative].labels[field.name.as_str()];
                                        check_constraints(
                                            scopes,
                                            d,
                                            (representative, first),
                                            (row, label),
                                            at,
                                        )?;
                                    }
                                    let arg = ids[expr.index()];
                                    labels.push(label);
                                    args.push(arg);
                                    g.arguments.push(((row, label), arg));
                                }
                                if !fields.is_empty() && row == representative {
                                    written_keys
                                        .entry(row_lists[&i])
                                        .or_default()
                                        .record(row, fields, &labels, &args, at);
                                }
                                let app = g.push(at, Form::Application(row, site, labels), args);
                                g.sealed_rows.push((app, format!("{rule} row {written}")));
                                Ok(app)
                            };
                            let app = self.written_row(
                                scopes,
                                (d, row),
                                format!("{rule}.{written}"),
                                at,
                                apply,
                            )?;
                            let items = self.push(at, Form::AddedItems(operand), vec![app]);
                            // A rule constructs a row only after all its written
                            // fields have values. Read the bound fields on that
                            // same application, including fields a later sum ignores.
                            let item = self.push(at, Form::Binder(items, 0), vec![]);
                            let mut checks = Vec::new();
                            for (field, _) in pairs {
                                let field = if target.catalog_versions.is_empty() {
                                    self.push(
                                        at,
                                        Form::Projection((row, target.labels[field.name.as_str()])),
                                        vec![item],
                                    )
                                } else {
                                    self.path(scopes, row, field, at, Some(item))?
                                };
                                checks.push(self.push(at, Form::Required, vec![field]));
                            }
                            let required = self.push(at, Form::Items(Elem::Boolean), checks);
                            let ready = self.push(at, Form::First, vec![required]);
                            let items = self.push(at, Form::Filter, vec![items, ready]);
                            let joined = self.push(at, Form::Append, vec![operand, items]);
                            // Give each written row one Core application site even
                            // when several operands consume the same list.
                            let source = if (!fields.is_empty() || shared_rows.contains(&i))
                                && contexts[i.index()].is_none()
                            {
                                self.shared_rows(
                                    scopes,
                                    d,
                                    format!("{rule}#rows{written}"),
                                    joined,
                                    at,
                                )
                            } else {
                                joined
                            };
                            let result = self.check_unique(at, fields, row, source);
                            ids.push(result);
                            continue;
                        }
                        List::Find { keys } => {
                            let context = contexts[i.index()];
                            let start = row_lists[&i];
                            let (declared, name) = match e.table.kind(start) {
                                ExpressionKind::Reference(r) => (false, r.name.as_str()),
                                ExpressionKind::ListType { .. } | ExpressionKind::List => {
                                    (true, rule)
                                }
                                ExpressionKind::Member { path, .. } => (false, path.name.as_str()),
                                _ => (false, rule),
                            };
                            let from = known_instances(&mut lists, &binders, context, start, at)?;
                            let keyed = is_view || declared || from.is_some_and(|from| from.keyed);
                            let target = known_instances(&mut lists, &binders, context, *list, at)?
                                .filter(|found| {
                                    keyed
                                        && !found.rows.is_empty()
                                        && !instances::mixed(scopes, &found.rows)
                                })
                                .map(|found| found.rows[0]);
                            let Some(row) =
                                target.filter(|&row| is_view || !scopes[row].fields.is_empty())
                            else {
                                let [key] = keys.as_slice() else {
                                    return Err(error(
                                        Code::InvalidListKey,
                                        at,
                                        "numbered find requires one position",
                                    ));
                                };
                                let n = ids[key.index()];
                                let one = self.push(
                                    at,
                                    Form::Number(crate::runtime::math::rationals::from_i64(1)),
                                    vec![],
                                );
                                let prefix = self.push(at, Form::Top, vec![operand, n]);
                                let value = self.push(at, Form::Last, vec![prefix]);
                                let count = self.push(at, Form::Sum, vec![operand, one]);
                                let after = self.push(at, Form::Primitive(Op::Lt), vec![count, n]);
                                let before = self.push(at, Form::Primitive(Op::Lt), vec![n, one]);
                                let missing = self.push(
                                    at,
                                    Form::Violation(crate::runtime::goal::NO_ROW, value),
                                    vec![n],
                                );
                                let bounded = self.push(
                                    at,
                                    Form::Choose,
                                    vec![value, after, missing, before, missing],
                                );
                                let zero = self.push(
                                    at,
                                    Form::Number(crate::runtime::math::rationals::from_i64(0)),
                                    vec![],
                                );
                                let remainder =
                                    self.push(at, Form::Primitive(Op::Mod), vec![n, one]);
                                let whole =
                                    self.push(at, Form::Primitive(Op::Is), vec![remainder, zero]);
                                ids.push(self.push(at, Form::Choose, vec![value, whole, bounded]));
                                continue;
                            };
                            let fields = &scopes[row].fields;
                            if fields.len() != keys.len() {
                                return Err(error(
                                    Code::InvalidListKey,
                                    at,
                                    "find requires one argument per declared key field",
                                ));
                            }
                            let source = match self.nodes[operand].form {
                                Form::Name(member) => Some(member),
                                _ => self.checked_self_lists.get(&operand).copied(),
                            };
                            let index = if let Some(member) = source {
                                let label = if let Some(&label) = self.indexes.get(&member) {
                                    label
                                } else {
                                    let label = self.change_label(scopes, &[d]);
                                    let table = self.push(
                                        at,
                                        Form::Index(row, fields.clone()),
                                        vec![operand],
                                    );
                                    self.member(d, label, format!("{name}#key"), table);
                                    self.indexes.insert(member, label);
                                    label
                                };
                                self.push(at, Form::Name((d, label)), vec![])
                            } else {
                                self.push(at, Form::Index(row, fields.clone()), vec![operand])
                            };
                            let mut args = vec![index];
                            args.extend(keys.iter().map(|k| ids[k.index()]));
                            ids.push(self.push(at, Form::Lookup, args));
                            continue;
                        }
                        List::First => (Form::First, None),
                        List::Last => (Form::Last, None),
                    };
                    let mut parts = vec![operand];
                    parts.extend(arg);
                    self.push(at, form, parts)
                }
                ExpressionKind::Member { base, path } => {
                    if !row_lists.contains_key(base) {
                        return Err(error(Code::InvalidRow, at, "expected a selected row"));
                    }
                    let rows =
                        known_instances(&mut lists, &binders, contexts[i.index()], *base, at)?
                            .filter(|found| !found.list)
                            .ok_or_else(|| {
                                error(
                                    Code::InvalidList,
                                    at,
                                    "Reading a property requires a list of spec instances.",
                                )
                            })?
                            .rows;
                    self.read(scopes, d, &rows, path, at, ids[base.index()])?
                }
                ExpressionKind::DateCalendar(kind, unit, x) => {
                    let now = self.clock(scopes, d, at);
                    self.push(
                        at,
                        Form::Calendar(d, *kind, *unit),
                        vec![now, ids[x.index()]],
                    )
                }
                ExpressionKind::DateRelative(kind, x)
                | ExpressionKind::PastFutureRange(kind, x) => {
                    let now = self.clock(scopes, d, at);
                    let past = matches!(kind, crate::compiler::parsing::DateRelativeKind::InPast);
                    if matches!(e.table.kind(i), ExpressionKind::DateRelative(..)) {
                        self.push(
                            at,
                            Form::Primitive(if past { Op::Lt } else { Op::Gt }),
                            vec![ids[x.index()], now],
                        )
                    } else {
                        let shifted = self.push(
                            at,
                            Form::Additive(d, if past { Op::Sub } else { Op::Add }),
                            vec![now, ids[x.index()]],
                        );
                        self.push(
                            at,
                            Form::Range,
                            if past {
                                vec![shifted, now]
                            } else {
                                vec![now, shifted]
                            },
                        )
                    }
                }
                ExpressionKind::RangeLiteral(lo, hi) => {
                    self.push(at, Form::Range, vec![ids[lo.index()], ids[hi.index()]])
                }
                ExpressionKind::RangeBound(bound, r) => {
                    self.push(at, Form::Endpoint(*bound), vec![ids[r.index()]])
                }
                ExpressionKind::RangeContainment(x, r) => {
                    if matches!(e.table.kind(*r), ExpressionKind::PastFutureRange(..)) {
                        let bounds = &self.nodes[ids[r.index()]].parts;
                        let (lo, hi) = (bounds[0], bounds[1]);
                        let lower =
                            self.push(at, Form::Primitive(Op::Ge), vec![ids[x.index()], lo]);
                        let upper =
                            self.push(at, Form::Primitive(Op::Le), vec![ids[x.index()], hi]);
                        self.push(
                            at,
                            Form::Junction(crate::compiler::parsing::LogicalConnective::And),
                            vec![lower, upper],
                        )
                    } else {
                        self.push(at, Form::Contains(d), vec![ids[x.index()], ids[r.index()]])
                    }
                }
                ExpressionKind::Comparison(a, cmp, b) => {
                    use crate::compiler::parsing::ComparisonComputation::*;
                    let op = match cmp {
                        GreaterThan => Op::Gt,
                        GreaterThanOrEqual => Op::Ge,
                        LessThan => Op::Lt,
                        LessThanOrEqual => Op::Le,
                        Is | IsNot => Op::Is,
                    };
                    let test = self.push(
                        at,
                        Form::Compare(d, op),
                        vec![ids[a.index()], ids[b.index()]],
                    );
                    if matches!(cmp, IsNot) {
                        self.push(at, Form::Primitive(Op::Not), vec![test])
                    } else {
                        test
                    }
                }
                ExpressionKind::MathematicalComputation(function, arg) => {
                    use crate::compiler::parsing::MathematicalComputation as Math;
                    let op = match function {
                        Math::Abs => Op::Abs,
                        Math::Sqrt => Op::Sqrt,
                        Math::Sin => Op::Sin,
                        Math::Cos => Op::Cos,
                        Math::Tan => Op::Tan,
                        Math::Asin => Op::Asin,
                        Math::Acos => Op::Acos,
                        Math::Atan => Op::Atan,
                        Math::Log => Op::Log,
                        Math::Exp => Op::Exp,
                    };
                    self.push(at, Form::Primitive(op), vec![ids[arg.index()]])
                }
                ExpressionKind::StepRounding {
                    operand,
                    mode,
                    step,
                } => {
                    let mut args = vec![ids[operand.index()]];
                    if let Some(step) = step {
                        match e.table.kind(*step) {
                            ExpressionKind::Literal(
                                ParsedValue::Number(n) | ParsedValue::NumberWithUnit(n, _),
                            ) if !n.is_sign_negative() && !n.is_zero() => {}
                            ExpressionKind::Literal(
                                ParsedValue::Number(_) | ParsedValue::NumberWithUnit(..),
                            ) => {
                                return Err(error(
                                    Code::InvalidRounding,
                                    &self.nodes[ids[step.index()]].at,
                                    "the rounding step must be greater than zero",
                                ))
                            }
                            _ => {
                                return Err(error(
                                    Code::InvalidRounding,
                                    &self.nodes[ids[step.index()]].at,
                                    "the rounding step must be a literal",
                                ))
                            }
                        }
                        args.push(ids[step.index()]);
                    }
                    let op = match mode {
                        crate::compiler::parsing::RoundingMode::Round => Op::Round,
                        crate::compiler::parsing::RoundingMode::Floor => Op::Floor,
                        crate::compiler::parsing::RoundingMode::Ceil => Op::Ceil,
                    };
                    let id = self.push(at, Form::Primitive(op), args);
                    if step.is_none() {
                        self.bare_rounding.insert(
                            id,
                            rounding::Bare {
                                owner: d,
                                source: source(),
                                operand: *operand,
                                mode: *mode,
                            },
                        );
                    }
                    id
                }
                ExpressionKind::LogicalNegation(arg, _) => {
                    self.push(at, Form::Primitive(Op::Not), vec![ids[arg.index()]])
                }
                ExpressionKind::Logical {
                    connective,
                    first,
                    steps,
                } => {
                    let args = std::iter::once(ids[first.index()])
                        .chain(steps.iter().map(|s| ids[s.operand.index()]))
                        .collect();
                    self.push(at, Form::Junction(*connective), args)
                }
                ExpressionKind::Arithmetic { first, steps } => {
                    let mut acc = ids[first.index()];
                    for step in steps {
                        use ArithmeticComputation::*;
                        let op = match step.op {
                            Add => Op::Add,
                            Subtract => Op::Sub,
                            Multiply => Op::Mul,
                            Divide => Op::Div,
                            Modulo => Op::Mod,
                            Power => Op::Pow,
                        };
                        acc = self.push(
                            &span(&step.source_location),
                            if matches!(op, Op::Add | Op::Sub) {
                                Form::Additive(d, op)
                            } else {
                                Form::Primitive(op)
                            },
                            vec![acc, ids[step.operand.index()]],
                        );
                    }
                    acc
                }
                ExpressionKind::Veto(..) => {
                    return Err(error(
                        Code::UnresolvedDataType,
                        at,
                        "a veto needs a typed value in another branch of the rule",
                    ))
                }
            };
            ids.push(id);
        }
        if written > 0 {
            self.written.insert((d, rule.to_owned()), written);
        }
        self.literal_keys.extend(written_keys.into_values());
        Ok(ids[e.root.index()])
    }
}

pub(super) fn lower(scopes: &[Scope]) -> Result<Graph, Error> {
    let mut graph = declarations(scopes)?;
    graph.selection_window = Some(Scope::selection_window(scopes));
    graph.share_inputs(scopes)?;
    Ok(graph)
}

fn declarations(scopes: &[Scope]) -> Result<Graph, Error> {
    let mut graph = Graph::default();
    graph.declare_measures(scopes)?;
    let root = &scopes[0];
    for (row, scope) in scopes.iter().enumerate() {
        if !scope.catalog_versions.is_empty() {
            graph.row_versions.insert(
                row,
                scope.catalog_versions.iter().map(|&(_, v)| v).collect(),
            );
        }
    }
    if root.needs_selection_key(scopes) {
        let label = graph.change_label(scopes, &[0]);
        let date = graph.date(0, &root.at, root.key);
        let given = graph.push(&root.at, Form::Given((0, label), None), vec![date]);
        graph.member(0, label, "#effective".into(), given);
        let key = graph.push(&root.at, Form::Name((0, label)), vec![]);
        graph.selection_keys.insert(0, key);
    }
    for (d, s) in scopes.iter().enumerate() {
        let count = if s.selection_storage {
            s.labels.len()
        } else {
            s.spec.data.len()
        };
        for l in 0..count {
            if s.open_fields
                .as_ref()
                .is_some_and(|open| !open.contains(&l))
            {
                continue;
            }
            if s.recursive_template == Some(l) {
                graph.recursive_arguments(scopes, d, l)?;
                continue;
            }
            let id = graph.data(scopes, d, l)?;
            if l >= s.spec.data.len() + s.spec.rules.len() {
                let (owner, label) = s.selection_inputs[&l];
                graph.member(
                    d,
                    l,
                    scopes[owner].spec.data[label].reference.name.clone(),
                    id,
                );
            } else {
                graph.roots.insert((d, l), id);
            }
        }
        if s.open_fields.is_some() {
            continue;
        }
        for &list in s.variant_rows.keys() {
            let at = span(&s.spec.data[list].source_location);
            let raw = s.rows[&list];
            let operand = graph.push(&at, Form::Name((d, list)), vec![]);
            let item = graph.push(&at, Form::Binder(operand, 0), vec![]);
            let tag = graph.push(&at, Form::Projection((raw, 0)), vec![item]);
            let mut branches = Vec::new();
            for (label, import) in scopes[raw].spec.data.iter().enumerate().skip(1) {
                let text = graph.push(
                    &at,
                    Form::Text(import.reference.name.chars().map(u32::from).collect()),
                    vec![],
                );
                branches.push(graph.push(&at, Form::Primitive(Op::Is), vec![tag, text]));
                branches.push(graph.push(&at, Form::Projection((raw, label)), vec![item]));
            }
            let missing = graph.push(
                &at,
                Form::Violation(crate::runtime::goal::NO_ROW, branches[1]),
                vec![],
            );
            let body = graph.ordered_choice(&at, missing, &branches);
            let map = graph.push(&at, Form::Map, vec![operand, body]);
            graph.roots.insert((d, s.labels.len() + list), map);
        }
        for (&list, &alias) in &s.direct_templates {
            let at = span(&s.spec.data[list].source_location);
            let (labels, args) =
                graph.row_arguments(scopes, (d, s.rows[&list], list), alias, false, None, &at)?;
            for (label, arg) in labels.into_iter().zip(args) {
                let source = graph.row_source(scopes, d, arg);
                graph
                    .row_wiring
                    .entry((d, list))
                    .or_default()
                    .push((label, source));
            }
        }
        for (&list, &raw) in &s.mapped_children {
            graph.mapped_child_list(scopes, d, list, raw)?;
        }
        for &list in &s.book_rows {
            graph.configured(scopes, d, list, None)?;
        }
        for (&list, &alias) in &s.templates {
            if s.mapped_children.contains_key(&list) {
                continue;
            }
            if s.alternatives.contains_key(&alias) {
                graph.selectable_rows(scopes, d, list, alias)?;
            } else {
                graph.configured(scopes, d, list, Some(alias))?;
            }
        }
        // Each mapped list needs the original selection before we attach the
        // standalone template's storage. No list reads that template's inputs.
        if let Some(storage) = s.storage {
            for &alias in s
                .alternatives
                .keys()
                .filter(|&&l| s.nested_selection(scopes, l))
            {
                let at = span(&s.spec.data[alias].source_location);
                let item = graph.push(&at, Form::Name((d, s.labels.len() + alias)), vec![]);
                let raw = scopes[storage].children[&alias];
                let selected = graph.selected_copy(scopes, (d, alias), raw, item, &at, false)?;
                graph.roots.insert((d, alias), selected);
            }
        }
        for (&l, &row) in &s.rows {
            let fields = &scopes[row].fields;
            if !s.keyed_rows.contains(&l) {
                continue;
            }
            let at = span(&s.spec.data[l].source_location);
            let derived = s.labels.len() + l;
            let raw = if s.mapped_list(l) {
                let value = graph.roots[&(d, derived)];
                let label = graph.change_label(scopes, &[d]);
                graph.member(
                    d,
                    label,
                    format!("{}#rows", s.spec.data[l].reference.name),
                    value,
                );
                graph.push(&at, Form::Name((d, label)), vec![])
            } else {
                graph.push(&at, Form::Name((d, l)), vec![])
            };
            let checked = if row == d {
                let yes = graph.push(&at, Form::Boolean(true), vec![]);
                graph.when_unique(&at, fields, row, raw, yes)
            } else {
                graph.check_unique(&at, fields, row, raw)
            };
            if s.mapped_list(l) {
                graph.roots.insert((d, derived), checked);
            } else {
                graph.about.insert((d, derived), l);
                graph.member(
                    d,
                    derived,
                    format!("{}#checked", s.spec.data[l].reference.name),
                    checked,
                );
            }
        }
        rules(&mut graph, scopes, d, s.spec)?;
    }
    graph.row_types(scopes)?;
    graph.row_casts(scopes)?;
    graph.rebind_amounts(scopes)?;
    // A list that a parent fills has no request rows to give arguments to.
    graph.row_wiring.retain(|key, _| {
        matches!(
            graph.nodes[graph.roots[key]].form,
            Form::Rows(_) | Form::Given(..)
        )
    });
    if !graph.sealed_rows.is_empty() || !graph.dictating.is_empty() {
        let dependencies = evidence::dependencies(&graph, scopes);
        graph.check_sealed(scopes, &dependencies)?;
        graph.check_dictating(&dependencies)?;
    }
    graph.prepare_book_defaults(scopes);
    graph.check_inputs(scopes)?;
    graph.value_cells(scopes);
    graph.row_cells(scopes);
    graph.selected_unit_sizes(scopes)?;
    let inputs = graph.arguments.iter().map(|&(member, _)| member).collect();
    for keys in &graph.literal_keys {
        keys.check(&graph, &inputs)?;
    }
    Ok(graph)
}

impl Graph {
    // A suspended Choose retries its guards from the end. Bound the number
    // revisited per miss. Later clauses take priority over the entire prefix.
    fn ordered_choice(&mut self, at: &Span, mut id: usize, branches: &[usize]) -> usize {
        for guards in branches.chunks(32) {
            let mut choice = Vec::with_capacity(1 + guards.len());
            choice.push(id);
            choice.extend_from_slice(guards);
            id = self.push(at, Form::Choose, choice);
        }
        id
    }

    fn rule_choice(
        &mut self,
        rule: &crate::compiler::parsing::LemmaRule,
        at: &Span,
        parts: &[usize],
    ) -> usize {
        let default = parts[0];
        let branches = &parts[1..];
        if branches.len() <= 32 {
            return self.ordered_choice(at, default, branches);
        }
        // Comparisons of the same local scalar to distinct numeric literals
        // are mutually exclusive. Group equal keys in declaration order.
        // Leave the last guard first so an absent selector, or an immediate
        // match, has exactly the original first read.
        let mut keys = BTreeMap::<_, Vec<usize>>::new();
        let mut selector = None;
        for (clause, pair) in rule.unless_clauses.iter().zip(branches.chunks_exact(2)) {
            let condition = &clause.condition;
            let ExpressionKind::Comparison(
                _,
                crate::compiler::parsing::ComparisonComputation::Is,
                right,
            ) = condition.root_kind()
            else {
                return self.ordered_choice(at, default, branches);
            };
            let ExpressionKind::Literal(ParsedValue::Number(key)) = condition.table.kind(*right)
            else {
                return self.ordered_choice(at, default, branches);
            };
            let guard = &self.nodes[pair[0]];
            let Form::Name(member) = self.nodes[guard.parts[0]].form else {
                return self.ordered_choice(at, default, branches);
            };
            if *selector.get_or_insert(member) != member {
                return self.ordered_choice(at, default, branches);
            }
            keys.entry(key).or_default().extend_from_slice(pair);
        }
        let last = branches[branches.len() - 2];
        let mut level = Vec::new();
        let mut group = Vec::new();
        for mut pairs in keys.into_values() {
            if pairs[pairs.len() - 2] == last {
                pairs.truncate(pairs.len() - 2);
            }
            if pairs.is_empty() {
                continue;
            }
            if !group.is_empty() && group.len() + pairs.len() > 16 {
                level.push((group[0], self.ordered_choice(at, default, &group)));
                group.clear();
            }
            group.extend(pairs);
        }
        if !group.is_empty() {
            level.push((group[0], self.ordered_choice(at, default, &group)));
        }
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len().div_ceil(2));
            for chunk in level.chunks(2) {
                let (first, left) = chunk[0];
                if let Some(&(split, right)) = chunk.get(1) {
                    let comparison =
                        self.push(at, Form::Primitive(Op::Lt), self.nodes[split].parts.clone());
                    let result = self.push(at, Form::Choose, vec![right, comparison, left]);
                    next.push((first, result));
                } else {
                    next.push((first, left));
                }
            }
            level = next;
        }
        self.ordered_choice(at, level[0].1, &branches[branches.len() - 2..])
    }
}

fn rules(
    graph: &mut Graph,
    scopes: &[Scope],
    d: usize,
    spec: &crate::compiler::parsing::LemmaSpec,
) -> Result<(), Error> {
    for r in &spec.rules {
        let at = span(&r.source_location);
        let result =
            std::iter::once(&r.expression).chain(r.unless_clauses.iter().map(|c| &c.result));
        // A violation is polymorphic. Its result type comes from an authored
        // value branch, without introducing a read of that branch at runtime.
        let mut values = Vec::new();
        let mut witness = None;
        for expr in result {
            if let ExpressionKind::Veto(veto) = expr.table.kind(expr.root) {
                let goal = if let Some(message) = &veto.message {
                    let n = graph.messages.len();
                    crate::runtime::goal::FIRST_MESSAGE
                        + *graph.messages.entry(message.clone()).or_insert(n)
                } else {
                    crate::runtime::goal::VETO
                };
                values.push(Err((
                    goal,
                    expr.table
                        .source(expr.root)
                        .map(span)
                        .unwrap_or_else(|| at.clone()),
                )));
            } else {
                let value = graph.expression(scopes, d, &r.name, expr, &at)?;
                witness.get_or_insert(value);
                values.push(Ok(value));
            }
        }
        let mut parts = Vec::new();
        for (i, value) in values.into_iter().enumerate() {
            if i > 0 {
                let clause = &r.unless_clauses[i - 1];
                parts.push(graph.expression(
                    scopes,
                    d,
                    &r.name,
                    &clause.condition,
                    &span(&clause.source_location),
                )?);
            }
            parts.push(value.unwrap_or_else(|(goal, site)| {
                let form = match witness {
                    Some(raw) => Form::Violation(goal, raw),
                    None => Form::BooleanViolation(goal),
                };
                graph.push(&site, form, vec![])
            }));
        }
        if witness.is_none() {
            graph
                .polymorphic
                .insert((d, scopes[d].labels[r.name.as_str()]), at.clone());
        }
        let id = graph.rule_choice(r, &at, &parts);
        graph
            .roots
            .insert((d, scopes[d].labels[r.name.as_str()]), id);
    }
    Ok(())
}
