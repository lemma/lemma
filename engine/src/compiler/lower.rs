//! Build a graph of occurrences before interning expressions. A use argument
//! precedes both its application and the given it seals. Names and projections
//! depend on the precise member of the selected instance.
use super::{
    error,
    resolve::{scalar_fallback, span, Scope},
    Error,
};
use crate::compiler::parsing::{
    ArithmeticComputation, DataValue, ExpressionKind, ParentType, ParsedValue, PrimitiveKind,
    Reference, UsesBindingRhs,
};
use crate::runtime::{
    ir::syntax::{Elem, Meas, Op},
    math::{
        naturals::from_u128,
        rationals::{ratio, Rational},
    },
};
use crate::runtime::{Artifact, Span};
use std::collections::BTreeMap;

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
pub(crate) mod string_distance;
mod units;
pub(super) use evidence::build as emit;
pub(crate) use units::builtin_ratio_factor;
type MemberId = (usize, usize);
type UntypedRule = (Span, Vec<(usize, usize)>);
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
    DateViolation(usize),
    Rows(MemberId),
    Items(Elem),
    AddedItems(usize),
    Binder(usize),
    OuterBinder(usize, usize),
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
    numbered: numbered::Writes,
    row_names: BTreeMap<usize, BTreeMap<usize, String>>,
    selected_row_names: BTreeMap<String, String>,
    row_references: BTreeMap<(usize, usize, usize), usize>,
    bindings: BTreeMap<MemberId, usize>,
    forwards: BTreeMap<MemberId, Vec<(usize, usize)>>,
    row_assignments: BTreeMap<MemberId, (MemberId, usize)>,
    row_inherited: BTreeMap<MemberId, usize>,
    row_amount_labels: BTreeMap<MemberId, usize>,
    row_overrides: BTreeMap<MemberId, (usize, usize)>,
    repository_assignments: BTreeMap<(usize, usize, usize), (usize, usize)>,
    repository_overrides: BTreeMap<MemberId, (usize, usize)>,
    polymorphic: BTreeMap<MemberId, UntypedRule>,
    repository_declarations: BTreeMap<(usize, String), MemberId>,
    // List member -> (child input, immediate owner member) in source order.
    row_wiring: BTreeMap<MemberId, Vec<(usize, usize)>>,
    repository_defaults: BTreeMap<MemberId, usize>,
    repository_bindings: BTreeMap<(usize, usize, usize), usize>,
    clock_offsets: BTreeMap<usize, usize>,
    selection_keys: BTreeMap<usize, usize>,
    selection_window: Option<(u64, u64)>,
    inherited_reads: BTreeMap<usize, (usize, String, Vec<usize>)>,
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
                    TypeConstraintCommand::With | TypeConstraintCommand::Suggest
                )
            })
            .map(|c| (c.command, &c.args))
    };
    if constraints(first).ne(constraints(other)) {
        let name = &scopes[first.0].spec.data[first.1].reference.name;
        return Err(error(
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
    row: Option<(usize, &'a str)>,
    qualifier: &'a [String],
}

struct FieldRead {
    operand: usize,
    depth: usize,
    row: usize,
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
                        .or_else(|| scope.row_results.get(label)),
                );
            }
        }
        owners = next;
    }
    owners
        .iter()
        .any(|&owner| scopes[owner].labels.contains_key(path.name.as_str()))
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
        if let Some((row, name)) = binding.row {
            let field = |skip: usize| FieldRead {
                operand: binding.operand,
                depth,
                row,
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
    let valid = |field: &FieldRead| resolves(scopes, field.row, &field.path);
    let first = named.iter().position(valid);
    let member = members.iter().position(valid);
    let count = named.iter().chain(&members).filter(|f| valid(f)).count()
        + usize::from(resolves(scopes, d, reference));
    if count > 1 {
        return Err(error(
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
        if let Some((row, _)) = binding.row {
            if scopes[row].labels.contains_key(head) {
                // Inside its own row aggregate the rule itself can only mean
                // the row member. Reading the enclosing rule would be a cycle.
                let recursive = reference.segments.is_empty() && head == binding.rule;
                ambiguous |= found.is_some() || (!recursive && scopes[d].labels.contains_key(head));
                found = Some(FieldRead {
                    operand: binding.operand,
                    depth,
                    row,
                    path: reference.clone(),
                });
            }
        }
        depth += 1;
        context = binding.parent;
    }
    if ambiguous {
        return Err(error(at, format!("qualify ambiguous row field {head}")));
    }
    Ok(found)
}

// Follow ordinary imports only. Globals already share their inputs, and
// recursive child rows use the definition's own row storage.
fn inherited_inputs(
    scopes: &[Scope],
    row: usize,
    bindings: impl Iterator<Item = Reference>,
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
                    if scope.rows.get(&field) != Some(&owner) {
                        inputs.push(((owner, field), path));
                    }
                }
                DataValue::Import { bindings, .. } => {
                    let Some(&child) = scope.children.get(&field) else {
                        continue;
                    };
                    if scopes[child].spec.global {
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

fn row_type(
    scopes: &[Scope],
    d: usize,
    binders: &[ListBinder],
    context: Option<usize>,
    reference: &Reference,
    at: &Span,
) -> Result<Option<usize>, Error> {
    Ok(row_declaration(scopes, d, binders, context, reference, at)?.map(|(row, _)| row))
}

fn row_declaration(
    scopes: &[Scope],
    d: usize,
    binders: &[ListBinder],
    context: Option<usize>,
    reference: &Reference,
    at: &Span,
) -> Result<Option<(usize, bool)>, Error> {
    let field = row_field(scopes, d, binders, context, reference, at)?;
    let (mut owner, path) = match field.as_ref() {
        Some(field) => (field.row, &field.path),
        None => (d, reference),
    };
    for part in &path.segments {
        let scope = &scopes[owner];
        owner = *scope
            .labels
            .get(part.as_str())
            .and_then(|l| scope.children.get(l).or_else(|| scope.row_results.get(l)))
            .ok_or_else(|| error(at, format!("expected an imported instance at {part}")))?;
    }
    let scope = &scopes[owner];
    Ok(scope.labels.get(path.name.as_str()).and_then(|l| {
        scope
            .rows
            .get(l)
            .or_else(|| scope.catalogs.get(l))
            .map(|&row| (row, scope.keyed_rows.contains(l)))
    }))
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
        _ => Err(error(at, "unsupported input type")),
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
            ParsedValue::Range(..) => return Err(error(at, "a range endpoint must be a scalar")),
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
                        return Err(error(at, "the ratio exceeds the exact limit of 32768 bits"));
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
        if r.name == "now" {
            if !r.segments.is_empty() {
                return Err(error(at, "use bare now instead of std.now"));
            }
            return Ok(self.clock(scopes, d, at));
        }
        self.path(scopes, d, r, at, None)
    }

    fn project_versions(
        &mut self,
        scopes: &[Scope],
        defs: Vec<usize>,
        id: usize,
        r: &Reference,
        skip: usize,
        at: &Span,
    ) -> Result<usize, Error> {
        let export = self.change_label(scopes, &defs);
        let inherited = match self.nodes[id].form {
            Form::Name((d, l)) if scopes[d].inherited(l) => Some(d),
            _ => None,
        };
        let mut owners = Vec::new();
        let mut first_input = None;
        for &v in &defs {
            let mut owner = v;
            let mut value = None;
            for (n, part) in r.segments.iter().chain([&r.name]).enumerate().skip(skip) {
                let target = &scopes[owner];
                let &field = target.labels.get(part.as_str()).ok_or_else(|| {
                    target.missing(
                        &scopes[scopes[v].parent.expect("BUG: selected use has a caller")],
                        part,
                        at,
                    )
                })?;
                if let Some(caller) = inherited.filter(|_| n == r.segments.len()) {
                    owners.push(owner);
                    if matches!(
                        target.spec.data.get(field).map(|d| &d.value),
                        Some(DataValue::Definition { .. })
                    ) {
                        let first = *first_input.get_or_insert((owner, field));
                        check_constraints(scopes, caller, first, (owner, field), at)?;
                    }
                }
                value = Some(match value {
                    None => self.push(at, Form::Name((owner, field)), vec![]),
                    Some(receiver) => {
                        self.push(at, Form::Projection((owner, field)), vec![receiver])
                    }
                });
                if n < r.segments.len() {
                    owner = *target.children.get(&field).ok_or_else(|| {
                        error(
                            at,
                            format!("expected a statically selected import at {part}"),
                        )
                    })?;
                }
            }
            self.member(
                v,
                export,
                format!("#projection{export}"),
                value.expect("BUG: a path has a final member"),
            );
        }
        let read = self.push(at, Form::Across(defs, export), vec![id]);
        if let Some(caller) = inherited {
            self.inherited_reads
                .insert(read, (caller, r.to_string(), owners));
        }
        Ok(read)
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
            return self.project_versions(scopes, defs.clone(), receiver, r, 0, at);
        }
        let caller = &scopes[d];
        for (position, name) in r.segments.iter().chain([&r.name]).enumerate() {
            let scope = &scopes[d];
            let &label = scope
                .labels
                .get(name.as_str())
                .ok_or_else(|| scope.missing(caller, name, at))?;
            if scope
                .open_fields
                .as_ref()
                .is_some_and(|open| !open.contains(&label))
            {
                return Err(error(
                    at,
                    format!("the open row cannot read configured member {name}"),
                ));
            }
            if scope.recursive_template == Some(label) {
                return Err(error(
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
            // The checked expression retains the row type for recursive reads.
            // A second member would widen it to ordinary instances.
            let id = if self_key {
                let check = (d, scope.labels.len() + label);
                let valid = match base {
                    None => self.push(at, Form::Name(check), vec![]),
                    Some(receiver) => self.push(at, Form::Projection(check), vec![receiver]),
                };
                let checked = self.push(at, Form::Choose, vec![id, valid, id]);
                if base.is_none() {
                    self.checked_self_lists.insert(checked, (d, label));
                }
                checked
            } else {
                id
            };
            if let Some(versions) = scope.alternatives.get(&label) {
                if position == r.segments.len() {
                    return Ok(id);
                }
                if let Some(rule) = self.history_rules.get(&d) {
                    if r.segments.len() != position + 1 || &r.name != rule {
                        return Err(error(
                            at,
                            format!(
                                "this history follows {rule}; use a separate history for {}",
                                r.name
                            ),
                        ));
                    }
                }
                let defs: Vec<_> = versions.iter().map(|&(_, v)| v).collect();
                return self.project_versions(scopes, defs, id, r, position + 1, at);
            }
            base = Some(id);
            if let Some(&next) = scope
                .children
                .get(&label)
                .or_else(|| scope.row_results.get(&label))
            {
                if position < r.segments.len() {
                    if let Some(defs) = self.row_versions.get(&next) {
                        return self.project_versions(
                            scopes,
                            defs.clone(),
                            id,
                            r,
                            position + 1,
                            at,
                        );
                    }
                }
                d = next
            } else if position < r.segments.len() {
                return Err(error(at, format!("{name} is not a spec instance")));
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
                    at,
                    format!("expected an imported instance at {segment}"),
                ));
            };
            route.push((child, next));
            child = scope.children[&next];
        }
        let target = &scopes[child];
        let name = path.name.as_str();
        let &label = target.labels.get(name).ok_or_else(|| {
            let inputs = target.spec.data.iter().filter_map(|data| {
                matches!(data.value, DataValue::Definition { .. })
                    .then_some(data.reference.name.as_str())
            });
            let mut message = format!("unknown input {name}");
            if target.effective.is_some() {
                message.push_str(&format!(" on {}", target.identity()));
            }
            if let Some(key) = string_distance::closest_name(name, inputs) {
                message.push_str(&format!(". Did you mean `{key}`?"));
            }
            error(at, message)
        })?;
        if !matches!(
            target.spec.data.get(label).map(|d| &d.value),
            Some(DataValue::Definition { .. })
        ) {
            return Err(error(at, format!("{name} is not a scalar input")));
        }
        if target.spec.global
            && entry != child
            && scopes[entry].repo != scopes[application.0].repo
            && route
                .iter()
                .all(|&(i, _)| scopes[i].repo == scopes[entry].repo)
        {
            if self.repository_bindings.keys().any(|&(root, d, l)| {
                root == entry && l == label && std::ptr::eq(scopes[d].spec, target.spec)
            }) {
                return Err(error(at, format!("duplicate binding for {name}")));
            }
            self.repository_bindings.insert((entry, child, label), arg);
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
            return Err(error(at, format!("duplicate binding for {name}")));
        }
        if target.storage.is_some() {
            self.local_bindings.insert((child, label));
        }
        if self.measures.tables.contains_key(&child) {
            self.amount_bindings.insert((child, label));
        }
        self.forwards.entry(site).or_default().push((label, arg));
        Ok((child, label))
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
                return Err(error(at, format!("unknown row import {segment}")));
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
            return Err(error(at, format!("expected an open row field {path}")));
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
        if scopes[owner].spec.global && route.len() == 1 {
            self.repository_assignments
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
                    &at,
                    format!("expected a direct data binding for {name}"),
                ));
            };
            if !assigned.insert(label) {
                return Err(error(&at, format!("duplicate binding for {name}")));
            }
            let arg = match &binding.rhs {
                UsesBindingRhs::Literal(v) => self.literal(scopes, d, v, &at)?,
                UsesBindingRhs::References { targets } if targets.len() == 1 => {
                    self.reference(scopes, d, &targets[0], &at)?
                }
                _ => return Err(error(&at, "a scalar binding requires one value")),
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
        placement: Option<(usize, MemberId, &BTreeMap<usize, usize>)>,
        at: &Span,
    ) -> Result<(Vec<usize>, Vec<usize>), Error> {
        let caller = placement.map(|(child, site, _)| (child, site));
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
                .ok_or_else(|| error(at, "expected a fixed row definition"))?
        };
        if !std::ptr::eq(scopes[definition].spec, scopes[row].spec) {
            return Err(error(at, "row must be a use of the list element spec"));
        }
        let DataValue::Import { bindings, .. } = &parent_scope.spec.data[alias].value else {
            unreachable!("BUG: a named use is an import")
        };
        let mut labels = Vec::new();
        let mut args = Vec::new();
        for binding in bindings {
            let path = &binding.path;
            let (label, marker) = if path.segments.is_empty() {
                (
                    *scopes[row]
                        .labels
                        .get(path.name.as_str())
                        .ok_or_else(|| error(at, "expected a direct row binding"))?,
                    None,
                )
            } else {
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
                    at,
                    format!(
                        "a value is filled once: {} is already bound by the list template",
                        path.name
                    ),
                ));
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
            }
            // The assignment is written in the caller. A reference back to
            // the list owner is local to that owner, so no argument needs
            // to read the application which would receive it.
            let (source, local) = if let Some(&list) =
                placement.and_then(|(_, _, lists)| lists.get(&label))
            {
                (list, true)
            } else {
                match &binding.rhs {
                    UsesBindingRhs::Literal(v) => {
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
                    UsesBindingRhs::References { targets }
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
            if marker.is_none() {
                for (port, value) in self.rebound_amount(scopes, (row, label), source, at)? {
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
        let template_bindings = caller.and_then(|(child, _)| {
            let owner = &scopes[child];
            let (_, alias) = owner
                .fixed_templates
                .iter()
                .find(|(list, _)| owner.rows[list] == row)?;
            let DataValue::Import { bindings, .. } = &owner.spec.data[*alias].value else {
                unreachable!("BUG: a template is an import");
            };
            Some(bindings)
        });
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
                .chain(template_bindings.into_iter().flatten())
                .map(|binding| binding.path.clone());
            for (target, path) in inherited_inputs(scopes, row, sealed) {
                let (port, flag) = self.row_assignment(scopes, row, &path, at)?;
                let receiver = self.push(at, Form::Name((parent, alias)), vec![]);
                let value = if let Some(versions) = versions {
                    let defs = versions.iter().map(|&(_, v)| v).collect();
                    self.project_versions(scopes, defs, receiver, &path, 0, at)?
                } else {
                    self.path(scopes, definition, &path, at, Some(receiver))?
                };
                for (port, coefficient) in self.rebound_amount(scopes, target, value, at)? {
                    let port = self.row_amount_label(scopes, row, (target.0, port), at)?;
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
                if !self.row_inherited.contains_key(&target) {
                    let marker = self.supplied_label(scopes, at, target);
                    self.row_inherited.insert(target, marker);
                }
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
        let parent_scope = &scopes[parent];
        // A named source's own written lists have fresh positions as
        // well. Assemble the applications bottom up without recursion.
        let mut pending = vec![(
            row,
            targets,
            scopes[child].spec.data[field].reference.name.clone(),
        )];
        let mut prepared = Vec::new();
        let local_alias = |r: &Reference| {
            parent_scope
                .labels
                .get(r.name.as_str())
                .filter(|l| r.segments.is_empty() && parent_scope.children.contains_key(l))
                .copied()
        };
        while let Some((definition, sources, prefix)) = pending.pop() {
            let mut aliases = Vec::new();
            let mut children = Vec::new();
            for (position, reference) in sources.iter().enumerate() {
                let Some(alias) = local_alias(reference) else {
                    return Ok(false);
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
                    if !targets.is_empty() && targets.iter().all(|r| local_alias(r).is_some()) {
                        children.push((position, label));
                        pending.push((
                            nested,
                            targets,
                            format!("{prefix}.{}.{}", position + 1, path.name),
                        ));
                    }
                }
            }
            prepared.push((definition, prefix, aliases, children));
        }
        let mut complete = Vec::new();
        for (row, prefix, aliases, children) in prepared.into_iter().rev() {
            let mut nested = vec![BTreeMap::new(); aliases.len()];
            for (position, label) in children.into_iter().rev() {
                nested[position].insert(label, complete.pop().expect("BUG: completed nested list"));
            }
            let mut keys = keys::LiteralKeys::default();
            let mut items = Vec::new();
            for (alias, lists) in aliases.into_iter().zip(&nested) {
                let names = self.row_names.entry(child).or_default();
                let app = 2 * scopes[child].labels.len() + names.len();
                names.insert(app, format!("{prefix}.{}", items.len() + 1));

                let (mut labels, mut args) = self.row_arguments(
                    scopes,
                    (parent, row, app),
                    alias,
                    true,
                    Some((child, site, lists)),
                    at,
                )?;
                if row == scopes[child].rows[&field] {
                    if let Some(&template) = scopes[child].fixed_templates.get(&field) {
                        let (fixed, values) = self.row_arguments(
                            scopes,
                            (child, row, app),
                            template,
                            false,
                            None,
                            at,
                        )?;
                        if fixed.iter().any(|label| labels.contains(label)) {
                            return Err(error(
                                at,
                                "a value is filled once: duplicate row and template binding",
                            ));
                        }
                        labels.extend(fixed);
                        args.extend(values);
                    }
                }
                if !scopes[row].fields.is_empty() {
                    keys.record(row, &scopes[row].fields, &labels, &args, at);
                }
                items.push(self.push(at, Form::Application(row, app, labels), args));
            }
            self.literal_keys.push(keys);
            complete.push(self.push(at, Form::Items(Elem::Inst(vec![row])), items));
        }
        let list = complete.pop().expect("BUG: completed named rows");
        if self.numbered.fixed(destination) || self.copied_lists.insert(destination, list).is_some()
        {
            return Err(error(at, "duplicate list binding"));
        }
        Ok(true)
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
            DataValue::Definition { .. } => scope.spec.global,
            DataValue::ImportList { .. } => false,
            DataValue::Import { .. } => scope
                .children
                .get(&l)
                .is_some_and(|&child| scopes[child].spec.global),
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
            let row = scopes[row].storage.unwrap_or(row);
            let mut items = Vec::new();
            let DataValue::Definition { list, .. } = &data.value else {
                unreachable!("BUG: list declaration")
            };
            let mut row_errors = Vec::new();
            let mut keys = keys::LiteralKeys::default();
            let fixed = self.numbered.fixed((d, l));
            for (j, (site, index, alias)) in scope.fallback[&l].iter().enumerate() {
                let names = self.row_names.entry(d).or_default();
                let id = 2 * scope.labels.len() + names.len();
                names.insert(id, format!("{}.{}", data.reference.name, j + 1));
                if let Some(alias) = alias {
                    let (mut labels, mut args) =
                        self.row_arguments(scopes, (d, row, id), *alias, true, None, site)?;
                    self.add_writes((d, l), j, row, &mut labels, &mut args)?;
                    if scope.keyed_rows.contains(&l) {
                        keys.record(row, &scopes[row].fields, &labels, &args, site);
                    }
                    items.push(self.push(site, Form::Application(row, id, labels), args));
                    continue;
                }
                let mut labels = Vec::new();
                let mut args = Vec::new();
                if let crate::compiler::parsing::InstanceListRow::Fields { bindings, .. } = &list
                    .as_ref()
                    .expect("BUG: written row requires a list")
                    .rows[*index]
                {
                    let child = &scopes[row];
                    let mut assigned = std::collections::BTreeSet::new();
                    for b in bindings {
                        let at = span(&b.source_location);
                        if !b.path.segments.is_empty() {
                            let (value, flag) = self.row_assignment(scopes, row, &b.path, &at)?;
                            if !assigned.insert(value) {
                                return Err(error(&at, "duplicate row assignment"));
                            }
                            let arg = match &b.rhs {
                                crate::compiler::parsing::WithRhs::Literal(v) => {
                                    self.binding_literal(scopes, (d, l), &b.path, v, &at)?
                                }
                                crate::compiler::parsing::WithRhs::Reference { target } => {
                                    self.reference(scopes, d, target, &at)?
                                }
                            };
                            let yes = self.push(&at, Form::Boolean(true), vec![]);
                            self.bindings.entry((row, value)).or_insert(arg);
                            labels.extend([value, flag]);
                            args.extend([arg, yes]);
                            self.arguments
                                .extend([((row, value), arg), ((row, flag), yes)]);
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
                                &at,
                                format!("expected an open row field {}", b.path.name),
                            ));
                            continue;
                        };
                        if !assigned.insert(l) {
                            return Err(error(&at, "duplicate row assignment"));
                        }
                        if let crate::compiler::parsing::WithRhs::Literal(v) = &b.rhs {
                            if let Some(local) = self.local_amount(row, &data.reference.name, v) {
                                for (port, arg) in
                                    self.row_amount(scopes, (row, l), id, &local, &at)?
                                {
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
                        labels.push(l);
                        args.push(arg);
                        self.arguments.push(((row, l), arg));
                    }
                    self.add_writes((d, l), j, row, &mut labels, &mut args)?;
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
                        self.arguments.push(((row, marker), yes));
                        labels.push(marker);
                        args.push(yes);
                    }
                }
                items.push(self.push(site, Form::Application(row, id, labels), args));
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
                            | Command::Suggest
                            | Command::Option
                            | Command::Options => continue,
                            Command::With => {}
                            _ => {
                                return Err(error(
                                    &span(&c.source_location),
                                    "invalid constraint on a list",
                                ))
                            }
                        }
                        let site = span(&c.source_location);
                        for arg in &c.args {
                            let crate::compiler::parsing::CommandArg::Literal(v) = arg else {
                                return Err(error(&site, "expected a list literal"));
                            };
                            values.push(self.literal(scopes, d, v, &site)?);
                        }
                    }
                    if let Some(body) = list {
                        if body.key.is_some() || !body.option_rows.is_empty() {
                            return Err(error(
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
                                return Err(error(&at, "expected list values"));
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
                    _ => return Err(error(&at, "unsupported input type")),
                };
                let fallback = if scope.selection_storage && ty.is_some() {
                    None
                } else {
                    scalar_fallback(data)?
                        .map(|(v, site)| self.literal(scopes, d, v, &site))
                        .transpose()?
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
                for b in bindings {
                    let source = span(&b.source_location);
                    if let Some(previous) =
                        assigned.insert((&b.path.segments, &b.path.name), source.clone())
                    {
                        return Err(error(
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
                            self.reference(scopes, d, &targets[0], &source)?
                        }
                        _ => return Err(error(&source, "a scalar binding requires one value")),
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
                        g.copy_fields(scopes, (d, l), child, copy, &at);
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
            DataValue::Definition { .. } => {
                Err(error(&at, "expected a list type for written rows"))
            }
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
        let item = self.push(&at, Form::Binder(operand), vec![]);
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
                if super::resolve::selected_fallback(&candidate.spec.data[label])? {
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
        let item = self.push(&at, Form::Binder(operand), vec![]);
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
    fn configured(&mut self, scopes: &[Scope], d: usize, l: usize, alias: Option<usize>) {
        let scope = &scopes[d];
        let at = span(&scope.spec.data[l].source_location);
        let row = scope.rows[&l];
        let operand = self.push(&at, Form::Name((d, l)), vec![]);
        let derived = scope.labels.len() + l;
        let item = self.push(&at, Form::Binder(operand), vec![]);
        let (template, source) = if let Some(alias) = alias {
            (
                scope.children[&alias],
                self.push(&at, Form::Name((d, alias)), vec![]),
            )
        } else {
            (
                scopes[row]
                    .storage
                    .expect("BUG: repository row has storage"),
                item,
            )
        };
        let copy = RowCopy {
            template,
            instance: item,
            source,
        };
        self.copy_fields(scopes, (d, l), row, copy, &at);
        let body = self.apply_import(&at, (d, l), row, derived);
        let map = self.push(&at, Form::Map, vec![operand, body]);
        self.roots.insert((d, derived), map);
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
    ) {
        let scope = &scopes[target];
        let raw = scope.storage.expect("BUG: configured rows have storage");
        let open = scopes[raw]
            .open_fields
            .as_ref()
            .expect("BUG: storage fields");
        let assignments = self
            .repository_assignments
            .range((raw, 0, 0)..=(raw, usize::MAX, usize::MAX))
            .map(|(&(_, field, member), &ports)| ((scope.children[&field], member), ports))
            .collect::<Vec<_>>();
        for (destination, (value, flag)) in assignments {
            let [source, present] = [value, flag].map(|port| {
                let read = self.push(at, Form::Projection((raw, port)), vec![copy.instance]);
                self.port(scope, target, site, read, at)
            });
            self.repository_overrides
                .insert(destination, (source, present));
        }
        for field in 0..scope.spec.data.len() {
            if scope.recursive_template == Some(field) {
                continue;
            }
            if scope.spec.global && !open.contains(&field) && !scope.children.contains_key(&field) {
                continue;
            }
            if let Some(&child) = scope
                .children
                .get(&field)
                .filter(|&&c| scopes[c].spec.global && scopes[c].storage.is_none())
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
            if open.contains(&field) && self.measures.tables.contains_key(&target) {
                self.amount_bindings.insert((target, label));
            }
            self.bindings.insert((target, label), arg);
            self.forwards.entry(site).or_default().push((label, arg));
        }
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

    fn check_sealed(&self, scopes: &[Scope]) -> Result<(), Error> {
        if self.sealed_rows.is_empty() {
            return Ok(());
        }
        let dependencies = evidence::dependencies(self, scopes);
        let mut demanded = vec![false; self.nodes.len()];
        let mut pending = self
            .roots
            .iter()
            .filter_map(|(&(d, _), &id)| (d == scopes[d].request_root).then_some(id))
            .collect::<Vec<_>>();
        while let Some(id) = pending.pop() {
            if !std::mem::replace(&mut demanded[id], true) {
                pending.extend(&dependencies[id]);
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
                        match &item.form {
                            // Repository inputs are shared across rows. Lists always
                            // have a fallback, whose rows we still visit via parts.
                            Form::Given((owner, input), _)
                                if item.parts.is_empty() && !scopes[*owner].spec.global =>
                            {
                                let field = scopes[*owner]
                                    .spec
                                    .data
                                    .get(*input)
                                    .map(|data| &data.reference.name)
                                    .or_else(|| self.extra.get(owner)?.get(input))
                                    .expect("BUG: unbound input has a declaration");
                                return Err(error(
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
        let catalog = |origin| {
            let ExpressionKind::ListType {
                element: ParentType::List { inner },
            } = e.table.kind(origin)
            else {
                return None;
            };
            let ParentType::Custom { name } = inner.as_ref() else {
                return None;
            };
            scopes[d]
                .catalogs
                .get(&scopes[d].labels[rule])
                .copied()
                .or_else(|| {
                    let label = scopes[d].labels.get(name.as_str())?;
                    scopes[d].children.get(label).copied()
                })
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
        let mut shared_rows = std::collections::BTreeSet::new();
        for i in e.table.ids() {
            if let ExpressionKind::ListCommand { list, command } = e.table.kind(i) {
                let origin = row_lists.get(list).copied().unwrap_or(*list);
                row_lists.insert(i, origin);
                match command {
                    List::With { .. } => {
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
                let (target, name) = match e.table.kind(origin) {
                    ExpressionKind::Reference(reference) => {
                        qualifier = &reference.segments;
                        (
                            row_type(scopes, d, &binders, context, reference, at)?,
                            reference.name.as_str(),
                        )
                    }
                    ExpressionKind::ListType { .. } => (catalog(origin), rule),
                    _ => return Err(error(at, "expected a row list")),
                };
                Some((
                    target.ok_or_else(|| error(at, "expected a list of instances"))?,
                    name,
                ))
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
        let mut projected_lists = BTreeMap::new();
        for i in e.table.ids() {
            let location = e.table.source(i).map(span);
            let at = location.as_ref().unwrap_or(at);
            let id = match e.table.kind(i) {
                ExpressionKind::ListType { element } => {
                    let ParentType::List { inner } = element else {
                        unreachable!("BUG: a list type has an element")
                    };
                    let (ty, duration) = match catalog(i) {
                        Some(row) if matches!(inner.as_ref(), ParentType::Custom { .. }) => (
                            Elem::Inst(
                                self.row_versions
                                    .get(&row)
                                    .cloned()
                                    .unwrap_or_else(|| vec![row]),
                            ),
                            false,
                        ),
                        _ => self.field_type(scopes, d, None, inner, at)?,
                    };
                    let items = self.push(at, Form::Items(ty), vec![]);
                    if duration {
                        self.duration_items.insert(items);
                    }
                    items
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
                                if let Some((row, alias)) = binding.row {
                                    if let Some(path) = unit_name
                                        .strip_prefix(alias)
                                        .and_then(|tail| tail.strip_prefix('.'))
                                    {
                                        if selected.is_some() {
                                            return Err(error(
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
                                    let form = if depth == 0 {
                                        Form::Binder(ids[operand])
                                    } else {
                                        Form::OuterBinder(ids[operand], depth)
                                    };
                                    let binder = self.push(at, form, vec![]);
                                    self.literal_unit(scopes, row, Some(binder), path, at)?
                                } else {
                                    self.conversion_unit(scopes, d, value, unit_name, at)?
                                };
                                let id = self.push(at, Form::Cast(d), vec![value, unit]);
                                self.cast_sources.insert(id, (source(), i));
                                self.amount_format(scopes, d, id, unit_name, unit);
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
                        ) => return Err(error(at, format!("cannot convert a value to {target}"))),
                    }
                }
                ExpressionKind::ImplicitRowValue => {
                    let index = contexts[i.index()]
                        .filter(|&j| binders[j].row.is_none())
                        .ok_or_else(|| error(at, "expected a value list predicate"))?;
                    self.push(at, Form::Binder(ids[binders[index].operand]), vec![])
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
                            if let Some((row, alias)) = binding.row {
                                if let Some(local) = self.local_amount(row, alias, v) {
                                    if receiver.is_some() {
                                        return Err(error(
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
                    if let Some((row, operand, depth, local)) = receiver {
                        let form = if depth == 0 {
                            Form::Binder(ids[operand])
                        } else {
                            Form::OuterBinder(ids[operand], depth)
                        };
                        let binder = self.push(at, form, vec![]);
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
                        let form = if field.depth == 0 {
                            Form::Binder(operand)
                        } else {
                            Form::OuterBinder(operand, field.depth)
                        };
                        let binder = self.push(at, form, vec![]);
                        self.path(scopes, field.row, &field.path, at, Some(binder))?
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
                            let item = self.push(at, Form::Binder(operand), vec![]);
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
                                self.push(at, Form::Binder(operand), vec![])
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
                                let item = self.push(at, Form::Binder(values), vec![]);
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
                        List::With {
                            rows: crate::compiler::parsing::ListWithRows::Values(values),
                        } => {
                            let row = match e.table.kind(row_lists[&i]) {
                                ExpressionKind::Reference(r) => {
                                    row_type(scopes, d, &binders, contexts[i.index()], r, at)?
                                }
                                ExpressionKind::ListType { .. } => catalog(row_lists[&i]),
                                _ => None,
                            };
                            if let [value] = values.as_slice() {
                                if let ExpressionKind::Reference(r) = e.table.kind(*value) {
                                    if row.is_some()
                                        && row_type(
                                            scopes,
                                            d,
                                            &binders,
                                            contexts[i.index()],
                                            r,
                                            at,
                                        )?
                                        .is_some()
                                    {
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
                                if let (Some(row), Form::Name((owner, alias))) =
                                    (row, &self.nodes[arg].form)
                                {
                                    if *owner == d
                                        && (scopes[d].children.contains_key(alias)
                                            || (scopes[d].inherited(*alias)
                                                && scopes[d].alternatives.contains_key(alias)))
                                    {
                                        let alias = *alias;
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
                            let extra = self.push(at, Form::AddedItems(operand), extra);
                            if written != before
                                && contexts[i.index()].is_none()
                                && (shared_rows.contains(&i)
                                    || row.is_some_and(|r| !scopes[r].fields.is_empty()))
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
                                ExpressionKind::Reference(r) if r.segments.is_empty() => {
                                    row_type(scopes, d, &binders, contexts[i.index()], r, at)?
                                }
                                ExpressionKind::ListType { .. } => catalog(row_lists[&i]),
                                _ => None,
                            }
                            .filter(|&row| !scopes[row].fields.is_empty())
                            .ok_or_else(|| {
                                error(at, "expected a local list of instances for a key")
                            })?;
                            views.insert(i);
                            let checked = self.check_unique(at, &scopes[row].fields, row, operand);
                            ids.push(checked);
                            continue;
                        }
                        List::With {
                            rows: crate::compiler::parsing::ListWithRows::FieldPairs(pairs),
                        } => {
                            let row = match e.table.kind(row_lists[&i]) {
                                ExpressionKind::Reference(r) => {
                                    row_type(scopes, d, &binders, contexts[i.index()], r, at)?
                                }
                                ExpressionKind::ListType { .. } => catalog(row_lists[&i]),
                                _ => None,
                            }
                            .ok_or_else(|| error(at, "expected a list of instances"))?;
                            let target = &scopes[row];
                            written += 1;
                            let keyed = match e.table.kind(row_lists[&i]) {
                                ExpressionKind::Reference(r) => {
                                    is_view
                                        || row_declaration(
                                            scopes,
                                            d,
                                            &binders,
                                            contexts[i.index()],
                                            r,
                                            at,
                                        )?
                                        .is_some_and(|(_, keyed)| keyed)
                                }
                                _ => scopes[d].keyed_rows.contains(&scopes[d].labels[rule]),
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
                                            at,
                                            format!("expected an open row field {}", field.name),
                                        ));
                                    };
                                    if labels[..sealed].contains(&label) {
                                        return Err(error(at,format!("a value is filled once: {} is bound by the list template", field.name)));
                                    }
                                    if labels.contains(&label) {
                                        return Err(error(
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
                            let item = self.push(at, Form::Binder(items), vec![]);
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
                            let (target, name) = match e.table.kind(row_lists[&i]) {
                                ExpressionKind::Reference(r) => (
                                    row_declaration(
                                        scopes,
                                        d,
                                        &binders,
                                        contexts[i.index()],
                                        r,
                                        at,
                                    )?
                                    .and_then(|(row, keyed)| (keyed || is_view).then_some(row)),
                                    r.name.as_str(),
                                ),
                                ExpressionKind::ListType { .. } => (catalog(row_lists[&i]), rule),
                                _ => (None, rule),
                            };
                            let Some(row) =
                                target.filter(|&row| is_view || !scopes[row].fields.is_empty())
                            else {
                                let [key] = keys.as_slice() else {
                                    return Err(error(at, "numbered find requires one position"));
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
                    let Some(&origin) = row_lists.get(base) else {
                        return Err(error(at, "expected a selected row"));
                    };
                    let row = match e.table.kind(origin) {
                        ExpressionKind::Reference(r) => {
                            row_type(scopes, d, &binders, contexts[i.index()], r, at)?
                        }
                        ExpressionKind::ListType { .. } => catalog(origin),
                        ExpressionKind::Member { .. } => projected_lists.get(&origin).copied(),
                        _ => None,
                    }
                    .ok_or_else(|| error(at, "member access requires a list of instances"))?;
                    let id = self.path(scopes, row, path, at, Some(ids[base.index()]))?;
                    if let Form::Projection((owner, field)) = self.nodes[id].form {
                        if let Some(&next) = scopes[owner]
                            .rows
                            .get(&field)
                            .or_else(|| scopes[owner].catalogs.get(&field))
                        {
                            projected_lists.insert(i, next);
                        }
                    }
                    id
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
                                    &self.nodes[ids[step.index()]].at,
                                    "the rounding step must be greater than zero",
                                ))
                            }
                            _ => {
                                return Err(error(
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
        for &list in &s.repository_rows {
            graph.configured(scopes, d, list, None);
        }
        for (&list, &alias) in &s.templates {
            if s.mapped_children.contains_key(&list) {
                continue;
            }
            if s.alternatives.contains_key(&alias) {
                graph.selectable_rows(scopes, d, list, alias)?;
            } else {
                graph.configured(scopes, d, list, Some(alias));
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
    graph.rebind_amounts(scopes)?;
    graph.check_sealed(scopes)?;
    graph.prepare_repository_defaults(scopes);
    graph.check_inputs(scopes)?;
    graph.value_cells(scopes);
    graph.selected_unit_sizes(scopes)?;
    for keys in &graph.literal_keys {
        keys.check(&graph)?;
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
    let mut untyped = BTreeMap::new();
    let start = graph.nodes.len();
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
        let mut violations = Vec::new();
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
                    None => {
                        violations.push((graph.nodes.len(), goal));
                        Form::BooleanViolation(goal)
                    }
                };
                graph.push(&site, form, vec![])
            }));
        }
        if witness.is_none() {
            untyped.insert(
                (d, scopes[d].labels[r.name.as_str()]),
                (at.clone(), violations),
            );
        }
        let id = graph.rule_choice(r, &at, &parts);
        graph
            .roots
            .insert((d, scopes[d].labels[r.name.as_str()]), id);
    }
    // A literal or a consumer with a specific operand type can determine
    // a violation's type even when no branch returns a value.
    if !untyped.is_empty() {
        let mut typed = Vec::new();
        let mut dates = Vec::new();
        // A sum or difference of plain numbers provides the same type evidence
        // as either operand. Parts precede their consumer in this local graph.
        let mut numeric = vec![false; graph.nodes.len() - start];
        let number = |id: usize, known: &[bool]| match graph.nodes[id].form {
            Form::Number(_) => true,
            Form::Name(m) | Form::Projection(m) => matches!(
                graph.nodes[graph.roots[&m]].form,
                Form::Given(_, Some(Elem::Number))
            ),
            _ => id >= start && known[id - start],
        };
        for (index, node) in graph.nodes[start..].iter().enumerate() {
            if matches!(node.form, Form::Additive(..)) {
                numeric[index] = node.parts.iter().all(|&part| number(part, &numeric));
            }
            // Calendar predicates require dates. The comparisons generated
            // for past/future compare against the calculation clock. The
            // clock supplies a type here, never a dependency of the violation.
            let date_operands = match node.form {
                Form::Calendar(..) => true,
                Form::Primitive(Op::Ge | Op::Le | Op::Gt | Op::Lt) => node
                    .parts
                    .iter()
                    .any(|&p| matches!(graph.nodes[p].form, Form::Name((owner,label)) if graph.clocks.get(&owner)==Some(&label))),
                _ => false,
            };
            if date_operands {
                for &id in &node.parts {
                    if let Form::Name(member) | Form::Projection(member) = graph.nodes[id].form {
                        if let Some((_, violations)) = untyped.remove(&member) {
                            dates.extend(violations);
                        }
                    }
                }
                continue;
            }
            let inputs = match node.form {
                Form::Compare(..) | Form::Additive(..) | Form::Primitive(Op::Mul | Op::Div) => {
                    let [left, right] = node.parts[..] else {
                        unreachable!("BUG: a binary operation needs two operands")
                    };
                    for (reference, literal) in [(left, right), (right, left)] {
                        if !(number(literal, &numeric)
                            || matches!(node.form, Form::Compare(..))
                                && matches!(
                                    graph.nodes[literal].form,
                                    Form::Text(_) | Form::Boolean(_)
                                ))
                        {
                            continue;
                        }
                        if let Form::Name(member) | Form::Projection(member) =
                            graph.nodes[reference].form
                        {
                            if let Some((_, violations)) = untyped.remove(&member) {
                                typed.push((violations, literal));
                            }
                        }
                    }
                    continue;
                }
                Form::Junction(_) | Form::Primitive(Op::Not) => &node.parts[..],
                Form::Choose | Form::Filter | Form::Any | Form::All | Form::Find => {
                    &node.parts[1..]
                }
                _ => continue,
            };
            let stride = if matches!(node.form, Form::Choose) {
                2
            } else {
                1
            };
            for &id in inputs.iter().step_by(stride) {
                if let Form::Name(member) | Form::Projection(member) = graph.nodes[id].form {
                    untyped.remove(&member);
                }
            }
        }
        for (id, goal) in dates {
            graph.nodes[id].form = Form::DateViolation(goal);
        }
        for (violations, literal) in typed {
            for (id, goal) in violations {
                graph.nodes[id].form = Form::Violation(goal, literal);
            }
        }
        // A standalone violation has no observable value type. Its Core
        // witness is private and cannot supply a type to another expression.
        graph.polymorphic.extend(untyped);
    }
    Ok(())
}
