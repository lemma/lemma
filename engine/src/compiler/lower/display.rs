//! Source presentation belongs to the occurrence, since distinct casts can
//! share one interned Core expression.
use super::{Form, Graph, MemberId, Op, Rational, Scope};
use crate::compiler::literals::{DateGranularity, TimezoneValue};
use crate::runtime::math::rationals::from_i64;
use crate::runtime::Segment;
use crate::DiagnosticKind as Code;
use std::{collections::BTreeMap, sync::Arc};

/// A ratio unit that a definition can name.
pub(crate) struct RatioName {
    pub ty: String,
    pub unit: String,
    /// The full name, such as `rates.share.point`.
    pub path: String,
    pub factor: Rational,
}

type StepStyles = BTreeMap<(usize, usize, usize), StepStyle>;
pub(crate) struct StepStyle {
    pub format: Option<Arc<Format>>,
    pub input: Option<Arc<[crate::runtime::Segment]>>,
    pub temporal: crate::runtime::Temporal,
    pub conversion: bool,
}

#[derive(Default)]
pub(crate) struct Choices {
    pub literals: Vec<crate::compiler::parsing::ParsedValue>,
    pub rules: Vec<super::MemberId>,
    pub selected: bool,
}

pub(crate) struct MemberType {
    pub list: bool,
    pub kind: Option<crate::compiler::parsing::PrimitiveKind>,
    pub dimension: Vec<(usize, i64)>,
}

#[derive(Default)]
pub(crate) struct Formats {
    pub element_bounds: super::Bounds,
    pub families: BTreeMap<usize, String>,
    pub member_types: BTreeMap<MemberId, MemberType>,
    /// The shared instance with the sizes of the units that a supplied row can name, by the
    /// unit table of that row.
    pub shared_sizes: BTreeMap<usize, usize>,
    pub rows: BTreeMap<MemberId, usize>,
    /// All versions of a written row share its authored list position.
    pub selected_row_names: BTreeMap<String, String>,
    pub children: BTreeMap<MemberId, usize>,
    /// Core's declaration tag applies only to scalar dates and times.
    pub temporal_ranges: BTreeMap<MemberId, crate::runtime::Temporal>,
    pub book_declarations: BTreeMap<(usize, String), String>,
    /// Book inputs by public definition and path, with their declaration.
    pub shared_inputs: BTreeMap<usize, BTreeMap<String, MemberId>>,
    pub choices: BTreeMap<MemberId, Choices>,
    pub references: super::evidence::References,
    pub formulas: super::formulas::Formulas,
    pub step_styles: BTreeMap<String, StepStyles>,
    pub written_units: BTreeMap<(usize, usize, usize), Arc<Format>>,
    pub subjects: BTreeMap<MemberId, usize>,
    pub month: Option<usize>,
    pub units: BTreeMap<(usize, usize), indexmap::IndexMap<String, Size>>,
    pub suggestions: BTreeMap<MemberId, crate::compiler::parsing::ParsedValue>,
    /// The value of a scalar input when nothing is supplied.
    pub defaults: BTreeMap<MemberId, crate::compiler::parsing::ParsedValue>,
    /// The value lists whose rows come before the own rows of a list, in order.
    pub list_parents: BTreeMap<MemberId, Vec<usize>>,
    pub declared_units: BTreeMap<MemberId, Vec<String>>,
    pub measure_names: BTreeMap<(usize, String), usize>,
    pub styles: BTreeMap<MemberId, Arc<Format>>,
    pub branches: BTreeMap<MemberId, super::branch_units::Branches>,
    pub passed: super::branch_units::Passed,
    pub inputs: BTreeMap<MemberId, Arc<[Segment]>>,
    pub sum_inputs: BTreeMap<MemberId, Arc<[Segment]>>,
    pub ratio_units: BTreeMap<usize, Vec<RatioName>>,
    pub input_kinds: BTreeMap<MemberId, crate::compiler::parsing::PrimitiveKind>,
    pub primitives: BTreeMap<usize, BTreeMap<String, crate::compiler::parsing::PrimitiveKind>>,
}

#[derive(Clone)]
pub(crate) enum Format {
    Range(Option<Arc<Format>>, Option<Arc<Format>>),
    Date(DateGranularity, Option<TimezoneValue>),
    Time(Option<TimezoneValue>),
    Ratio(String, Rational),
    Amount {
        declaration: Option<String>,
        measure: usize,
        name: String,
        receiver: Vec<Segment>,
        size: Size,
        multiple: Rational,
    },
}

impl Format {
    /// Whether the text depends on a rate of the instance that owns the unit.
    pub(crate) fn reads_instance(&self) -> bool {
        let settled = |format: &Format| {
            matches!(
                format,
                Self::Amount {
                    size: Size::Instance(..),
                    ..
                }
            )
        };
        match self {
            Self::Range(low, high) => [low, high].into_iter().flatten().any(|end| settled(end)),
            other => settled(other),
        }
    }
}

#[derive(Clone)]
pub(crate) enum Size {
    Fixed(Rational),
    Compound(Rational, Vec<Rational>, Vec<i64>),
    Instance(usize, usize, Option<String>),
}

impl Size {
    pub(crate) fn constant(&self) -> Option<Rational> {
        use crate::runtime::eval::units::Product;
        match self {
            Self::Fixed(n) => Some(n.clone()),
            Self::Compound(coefficient, factors, powers) => {
                let Product::Done(value) =
                    super::units::constant_product(Some(coefficient), factors, powers)
                else {
                    return None;
                };
                Some(value)
            }
            Self::Instance(..) => None,
        }
    }

    /// Equal scale expressions can only remove an instance choice when
    /// neither reads an instance-local rate.
    pub(crate) fn same_static_size(&self, other: &Self) -> bool {
        use crate::runtime::math::rationals::same;
        match (self, other) {
            (Self::Fixed(a), Self::Fixed(b)) => same(a, b),
            (Self::Compound(a, left, lp), Self::Compound(b, right, rp)) => {
                same(a, b)
                    && lp == rp
                    && left.len() == right.len()
                    && left.iter().zip(right).all(|(l, r)| same(l, r))
            }
            _ => false,
        }
    }
}

impl Formats {
    /// The names of the ratio units of a definition. A name that several types declare is
    /// given in full.
    pub(crate) fn ratio_names(&self, definition: usize) -> impl Iterator<Item = &str> {
        let units = self
            .ratio_units
            .get(&definition)
            .map_or(&[][..], Vec::as_slice);
        units.iter().map(|entry| {
            if units
                .iter()
                .filter(|other| other.unit == entry.unit)
                .count()
                == 1
            {
                entry.unit.as_str()
            } else {
                entry.path.as_str()
            }
        })
    }

    pub(crate) fn ratio_factor(&self, definition: usize, unit: &str) -> Option<Rational> {
        super::builtin_ratio_factor(unit).or_else(|| {
            let units = self.ratio_units.get(&definition)?;
            if let Some(entry) = units.iter().find(|entry| entry.path == unit) {
                return Some(entry.factor.clone());
            }
            let mut matching = units.iter().filter(|entry| entry.unit == unit);
            let entry = matching.next()?;
            matching.next().is_none().then(|| entry.factor.clone())
        })
    }

    // A computed amount can have a fixed display unit even when its
    // declaration is below a list or several imports share the family.
    // Only the displayed scale and unambiguous lexical constants are safe
    // without an instance. A row-local rate stays on its own receiver.
    pub(super) fn result_units(&mut self, graph: &Graph, scopes: &[Scope]) {
        for (&(d, _), style) in &self.styles {
            let Format::Amount {
                measure,
                name,
                size,
                receiver,
                ..
            } = style.as_ref()
            else {
                continue;
            };
            if matches!(size, Size::Instance(..)) {
                continue;
            }
            let table = self.units.entry((d, *measure)).or_insert_with(|| {
                let mut units = indexmap::IndexMap::new();
                for (owner, _) in graph.unit_sources(scopes, d) {
                    for (unit, entry) in graph.measures.tables.get(&owner).into_iter().flatten() {
                        if entry.measure != *measure
                            || unit.starts_with('#')
                            || units.contains_key(unit)
                        {
                            continue;
                        }
                        if let Ok(Some((_, resolved))) =
                            graph.bare_unit(scopes, d, unit, &scopes[d].at)
                        {
                            let scale = graph.display_size(resolved);
                            if resolved.measure == *measure && !matches!(scale, Size::Instance(..))
                            {
                                units.insert(unit.clone(), scale);
                            }
                        }
                    }
                }
                units
            });
            if receiver.is_empty() && !name.contains('.') && !table.contains_key(name) {
                table.insert(name.clone(), size.clone());
            }
        }
    }

    pub(super) fn input_metadata(&mut self, graph: &Graph, scopes: &[Scope]) {
        use crate::compiler::parsing::{CommandArg, DataValue, TypeConstraintCommand as Command};
        for scope in scopes {
            let Some(raw) = scope.storage else { continue };
            for (label, &table) in &scopes[raw].children {
                if scopes[table].global_alias.is_some() {
                    self.shared_sizes.insert(table, scope.children[label]);
                }
            }
        }
        for (&input, &(d, l)) in &graph.book_rows {
            let child = scopes[d].rows[&l];
            self.rows
                .insert(input, scopes[child].storage.unwrap_or(child));
        }
        for (d, scope) in scopes.iter().enumerate() {
            self.rows.extend(
                scope
                    .rows
                    .iter()
                    .map(|(&l, &child)| ((d, l), scopes[child].storage.unwrap_or(child))),
            );
            self.children
                .extend(scope.children.iter().map(|(&l, &child)| ((d, l), child)));
            for (label, data) in scope.spec.data.iter().enumerate() {
                if let DataValue::Definition {
                    base, value: None, ..
                } = &data.value
                {
                    let at = super::span(&data.source_location);
                    let list = base
                        .as_ref()
                        .filter(|_| !scope.rows.contains_key(&label))
                        .and_then(|base| {
                            Graph::value_list_type(scopes, d, base, &at)
                                .expect("BUG: a checked list type")
                        });
                    if let Some((_, parents)) = list {
                        self.list_parents.insert((d, label), parents);
                    }
                }
                if !matches!(data.value, DataValue::Import { .. }) {
                    if let Some((_, value, _)) =
                        crate::compiler::resolve::inherited_fallback(scopes, d, data)
                            .expect("BUG: a checked value")
                    {
                        self.defaults.insert((d, label), value.clone());
                    }
                }
                let parents = graph
                    .parents
                    .get(&(d, label))
                    .map_or(&[][..], Vec::as_slice);
                // The nearest suggestion wins. A selected parent has no single
                // static suggestion. Retain the units of fixed ancestors only.
                let fixed = parents
                    .iter()
                    .position(|p| p.selection.is_some())
                    .unwrap_or(parents.len());
                let ancestors = parents[..fixed].iter().rev().map(|p| p.field);
                for (owner, field) in ancestors.chain(std::iter::once((d, label))) {
                    let DataValue::Definition {
                        constraints: Some(commands),
                        ..
                    } = &scopes[owner].spec.data[field].value
                    else {
                        continue;
                    };
                    for command in commands {
                        match (command.command, command.args.as_slice()) {
                            (Command::Suggest, [CommandArg::Literal(value)]) => {
                                self.suggestions.insert((d, label), value.clone());
                            }
                            (Command::Unit, [CommandArg::Label(name), CommandArg::UnitExpr(_)]) => {
                                self.declared_units
                                    .entry((d, label))
                                    .or_default()
                                    .push(name.clone());
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    pub(crate) fn unit_size(
        &self,
        definition: usize,
        measure: usize,
        name: &str,
    ) -> Option<std::borrow::Cow<'_, Size>> {
        let name = crate::compiler::parsing::canonical_logical_name(name);
        if let Some(size) = self
            .units
            .get(&(definition, measure))
            .and_then(|units| units.get(name.as_ref()))
        {
            return Some(std::borrow::Cow::Borrowed(size));
        }
        let (months, scale) = Graph::calendar_scale(&name)?;
        if (if months { self.month? } else { 0 }) != measure {
            return None;
        }
        let size = if name == "microsecond" {
            super::ratio(false, super::from_u128(1), super::from_u128(1_000_000))
        } else {
            from_i64(scale)
        };
        Some(std::borrow::Cow::Owned(Size::Fixed(size)))
    }
}

impl Graph {
    pub(super) fn receiver(&self, scopes: &[Scope], mut id: usize) -> Option<Vec<Segment>> {
        let mut path = Vec::new();
        loop {
            if let Some(name) = self.selected.get(&id) {
                path.push(Segment::Member(name.clone()));
                break;
            }
            let node = &self.nodes[id];
            match node.form {
                Form::SelfInstance(_) => break,
                Form::First => {
                    path.push(Segment::Position(1));
                    id = node.parts[0];
                }
                Form::Name((d, l)) if self.extra.get(&d).is_some_and(|e| e.contains_key(&l)) => {
                    path.push(Segment::Member(self.extra[&d][&l].clone()));
                    break;
                }
                Form::Name((d, l)) | Form::Projection((d, l)) => {
                    let l = scopes[d].mapped_source(l).unwrap_or(l);
                    let name = scopes[d]
                        .labels
                        .iter()
                        .find_map(|(&name, &label)| (label == l).then_some(name))?;
                    if matches!(path.last(), Some(Segment::Position(_)))
                        || scopes[d].row_results.contains_key(&l)
                    {
                        path.push(Segment::Member(name.to_owned()));
                    } else {
                        path.push(Segment::Application(name.to_owned()));
                    }
                    if matches!(node.form, Form::Name(_)) {
                        break;
                    }
                    id = node.parts[0];
                }
                _ => return None,
            }
        }
        path.reverse();
        Some(path)
    }

    pub(super) fn amount_format(
        &mut self,
        scopes: &[Scope],
        d: usize,
        id: usize,
        name: &str,
        unit: usize,
    ) {
        let qualified = self.measures.qualified_uses.contains(&unit);
        let mut row = &self.nodes[unit];
        let mut multiple = from_i64(1);
        if matches!(row.form, Form::Primitive(Op::Mul)) {
            let Form::Number(n) = &self.nodes[row.parts[0]].form else {
                return;
            };
            multiple = n.clone();
            row = &self.nodes[row.parts[1]];
        }
        let (measure, size) = match row.form {
            Form::Unit(u) => (0, Size::Instance(0, u, None)),
            Form::NamedUnit(u) if self.selected_receiver(scopes, row.parts[0]) => {
                (u.measure, Size::Instance(u.measure, u.label, None))
            }
            Form::NamedUnit(u) => (u.measure, self.display_size(u)),
            _ => return,
        };
        if let Some(receiver) = self.receiver(scopes, row.parts[0]) {
            let mut declaration = None;
            let name = if receiver
                .iter()
                .any(|part| matches!(part, Segment::Member(_)))
            {
                name.rsplit('.')
                    .next()
                    .expect("BUG: unit has a name")
                    .to_owned()
            } else if let Form::NamedUnit(unit) = row.form {
                let owner = match self.nodes[row.parts[0]].form {
                    Form::SelfInstance(owner) => owner,
                    Form::Name((parent, label)) | Form::Projection((parent, label)) => {
                        let scope = &scopes[parent];
                        scope
                            .children
                            .get(&label)
                            .copied()
                            .unwrap_or_else(|| scope.alternatives[&label][0].1)
                    }
                    _ => unreachable!("BUG: a display receiver has an instance path"),
                };
                // The family ID is shared by extensions. Keep the explicit type
                // qualifier or the declaration that introduced this unit.
                let key = (owner, unit.measure, unit.label);
                let source = self.measures.inherited.get(&key).copied().unwrap_or(owner);
                declaration = if qualified {
                    Some(
                        name.rsplit('.')
                            .nth(1)
                            .expect("BUG: a qualified measure has a type name")
                            .to_owned(),
                    )
                } else {
                    self.measures
                        .declarers
                        .get(&(source, unit.measure, unit.label))
                        .cloned()
                };
                let bare = name.rsplit_once('.').map_or(name, |(_, bare)| bare);
                self.display_unit_name(scopes, d, owner, unit, bare, &row.at)
            } else {
                name.to_owned()
            };
            self.formats.insert(
                id,
                Arc::new(Format::Amount {
                    declaration,
                    measure,
                    name,
                    receiver,
                    size,
                    multiple,
                }),
            );
        }
    }

    // Intermediate products can cancel later. An exposed dimension needs
    // a named unit, and distinct families require an explicit choice.
    pub(super) fn dimension_format(
        &self,
        scopes: &[Scope],
        owner: usize,
        elem: &super::Elem,
        boundary: Option<&super::Span>,
    ) -> Result<Option<Arc<Format>>, super::Error> {
        let mut candidates = BTreeMap::new();
        let scope = &scopes[owner];
        let sources = std::iter::once((None, owner)).chain(
            scope
                .labels
                .iter()
                .filter_map(|(&name, label)| scope.children.get(label).map(|&d| (Some(name), d))),
        );
        for (alias, d) in sources {
            for (name, unit) in self.measures.tables.get(&d).into_iter().flatten() {
                if name.starts_with('#')
                    || !crate::runtime::ir::syntax::same_elem(
                        &self.measures.element(unit.measure),
                        elem,
                    )
                {
                    continue;
                }
                candidates
                    .entry((d, unit.measure))
                    .or_insert((alias, name, *unit));
            }
        }
        // A re-exported type can own a computed scale. Keep its full
        // receiver when exactly one imported instance supplies the table.
        if candidates.is_empty() {
            let mut exports = BTreeMap::new();
            for (d, key) in self.unit_sources(scopes, owner) {
                let Some(&m) = key.and_then(|k| self.measures.names.get(k)) else {
                    continue;
                };
                if crate::runtime::ir::syntax::same_elem(&self.measures.element(m), elem) {
                    if let Some((name, unit)) = self
                        .measures
                        .tables
                        .get(&d)
                        .into_iter()
                        .flatten()
                        .find(|(n, u)| u.measure == m && !n.starts_with('#'))
                    {
                        exports.insert((d, m), (name, *unit));
                    }
                }
            }
            if exports.len() == 1 {
                let ((d, measure), (name, unit)) =
                    exports.pop_first().expect("BUG: one exported unit");
                let size = self.display_size(unit);
                if matches!(size, Size::Instance(..)) {
                    let receiver = Self::import_path(scopes, owner, d, &scope.at)?
                        .into_iter()
                        .map(|(d, l)| {
                            Segment::Application(scopes[d].spec.data[l].reference.name.clone())
                        })
                        .collect();
                    return Ok(Some(Arc::new(Format::Amount {
                        declaration: self
                            .measures
                            .declarers
                            .get(&(d, measure, unit.label))
                            .cloned(),
                        measure,
                        name: name.clone(),
                        receiver,
                        size,
                        multiple: from_i64(1),
                    })));
                }
            }
        }
        // A nested import can supply a common scale for a combined result.
        // No individual instance's dynamic rates belong to that result.
        if candidates.is_empty() {
            let mut pending = scope.children.values().copied().collect::<Vec<_>>();
            let mut families = BTreeMap::new();
            while let Some(d) = pending.pop() {
                pending.extend(scopes[d].children.values().copied());
                for (name, unit) in self.measures.tables.get(&d).into_iter().flatten() {
                    if !name.starts_with('#')
                        && crate::runtime::ir::syntax::same_elem(
                            &self.measures.element(unit.measure),
                            elem,
                        )
                    {
                        families.entry(unit.measure).or_insert((d, name, *unit));
                    }
                }
            }
            if families.len() == 1 {
                let (measure, (d, name, unit)) = families.pop_first().expect("BUG: one family");
                let size = self.display_size(unit);
                if !matches!(size, Size::Instance(..))
                    && self
                        .bare_unit(scopes, owner, name, &scope.at)
                        .is_ok_and(|candidate| candidate.is_none_or(|(_, u)| u.measure == measure))
                {
                    return Ok(Some(Arc::new(Format::Amount {
                        declaration: self
                            .measures
                            .declarers
                            .get(&(d, measure, unit.label))
                            .cloned(),
                        measure,
                        name: name.clone(),
                        receiver: Vec::new(),
                        size,
                        multiple: from_i64(1),
                    })));
                }
            }
        }
        // A shared static scale needs no instance. A local extension
        // and its imported base, or two pins into one definition, can
        // therefore present their combined value in the same unit.
        if candidates.len() > 1 {
            let mut tables = candidates.keys().copied().collect::<Vec<_>>();
            tables.sort_by_key(|key @ &(d, m)| {
                matches!(self.display_size(candidates[key].2), Size::Instance(..))
                    && self
                        .measures
                        .inherited
                        .range((d, m, 0)..=(d, m, usize::MAX))
                        .next()
                        .is_some()
            });
            let units = tables.iter().flat_map(|&(d, m)| {
                self.measures.tables[&d]
                    .iter()
                    .filter(move |(name, unit)| unit.measure == m && !name.starts_with('#'))
            });
            for (name, unit) in units {
                let measure = unit.measure;
                let size = self.display_size(*unit);
                let shared = candidates.keys().all(|&(d, m)| {
                    m == measure
                        && (self.measures.tables[&d]
                            .iter()
                            .any(|(n, u)| n == name && u.measure == measure)
                            || self.measures.inherited.iter().any(
                                |(&(child, family, _), &parent)| {
                                    child == owner && family == m && d == parent
                                },
                            ))
                });
                if !shared
                    || matches!(size, Size::Instance(..))
                    || !matches!(self.bare_unit(scopes, owner, name, &scope.at), Ok(Some((_, u))) if u.measure == measure)
                {
                    continue;
                }
                return Ok(Some(Arc::new(Format::Amount {
                    declaration: None,
                    measure,
                    name: name.clone(),
                    receiver: Vec::new(),
                    size,
                    multiple: from_i64(1),
                })));
            }
        }
        if candidates.len() != 1 {
            if let Some(at) = boundary {
                let mut names = self
                    .measures
                    .names
                    .iter()
                    .filter_map(|((d, name), id)| {
                        let (alias, _, _) = candidates.get(&(*d, *id))?;
                        Some(alias.map_or_else(|| name.clone(), |a| format!("{a}.{name}")))
                    })
                    .collect::<Vec<_>>();
                names.sort_unstable();
                names.dedup();
                if candidates.is_empty() && super::units::date_type(elem) {
                    return Err(super::error(Code::MissingUnit,
                        at,
                        "A duration result needs a named unit. Import 'uses lemma units' to display elapsed time, or use a date range to keep both dates.",
                    ));
                }
                let reason = if names.is_empty() {
                    "declare a measure with matching units".to_owned()
                } else {
                    format!("choose a unit from {}", names.join(" or "))
                };
                return Err(super::error(
                    Code::InvalidMeasure,
                    at,
                    format!("anonymous intermediate at rule boundary: {reason}"),
                ));
            }
            return Ok(None);
        }
        let ((d, _), (alias, name, unit)) =
            candidates.pop_first().expect("BUG: one measure family");
        Ok(Some(Arc::new(Format::Amount {
            declaration: self
                .measures
                .declarers
                .get(&(d, unit.measure, unit.label))
                .cloned(),
            measure: unit.measure,
            name: self.display_unit_name(scopes, owner, d, unit, name, &scope.at),
            receiver: alias
                .into_iter()
                .map(|name| Segment::Application(name.to_owned()))
                .collect(),
            size: self.display_size(unit),
            multiple: from_i64(1),
        })))
    }

    // Record a path template for comparing the projected unit across rows.
    pub(super) fn sum_input(&self, scopes: &[Scope], id: usize) -> Option<Arc<[Segment]>> {
        let sum = &self.nodes[id];
        if !matches!(sum.form, Form::Sum) {
            return None;
        }
        let list = sum.parts[0];
        let field = &self.nodes[sum.parts[1]];
        let Form::Projection((d, label)) = field.form else {
            return None;
        };
        if !matches!(self.nodes[field.parts[0]].form, Form::Binder(operand, 0) if operand == list) {
            return None;
        }
        let mut path = self.receiver(scopes, list)?;
        let (Segment::Application(name) | Segment::Member(name)) = path.pop()? else {
            return None;
        };
        let member = scopes[d]
            .labels
            .iter()
            .find_map(|(&name, &l)| (l == label).then_some(name))?;
        path.extend([
            Segment::Member(name),
            Segment::Position(1),
            Segment::Member(member.to_owned()),
        ]);
        Some(path.into())
    }

    // Caller units and declared styles follow the same operand precedence.
    // The path is relative to the occurrence, so rows never share input units.
    pub(super) fn format_input(
        &self,
        scopes: &[Scope],
        i: usize,
        input: impl Fn(usize) -> Option<Arc<[crate::runtime::Segment]>>,
        compatible: impl Fn(usize) -> bool,
    ) -> Option<Arc<[crate::runtime::Segment]>> {
        let o = &self.nodes[i];
        // A calculated row receives the fields that the request supplies as arguments.
        let supplied = match o.form {
            Form::Given(key, _) => Some(key),
            Form::Argument((d, l)) => scopes[d]
                .storage
                .and_then(|raw| scopes[raw].open_fields.as_ref())
                .filter(|open| open.contains(&l))
                .map(|_| (d, l)),
            _ => None,
        };
        if let Some((d, l)) = supplied {
            if self.clocks.get(&d) == Some(&l) {
                return Some(Arc::from([crate::runtime::Segment::Member("now".into())]));
            }
            return scopes[d].spec.data.get(l).map(|data| {
                Arc::from([crate::runtime::Segment::Member(data.reference.name.clone())])
            });
        }
        let source = self.format_operand(i, |&j| {
            (compatible(j) && (input(j).is_some() || self.formats.contains_key(&j))).then_some(j)
        })?;
        let path = input(source)?;
        // A row's rate describes its own amount. An addition or subtraction
        // can retain that rate only when both inputs have the same origin.
        if matches!(
            o.form,
            Form::Additive(..) | Form::Primitive(Op::Add | Op::Sub)
        ) && path
            .iter()
            .any(|s| matches!(s, crate::runtime::Segment::Position(_)))
            && o.parts
                .iter()
                .any(|&part| input(part).as_deref() != Some(path.as_ref()))
        {
            return None;
        }
        if matches!(o.form, Form::Projection(_)) {
            let mut prefix = self.receiver(scopes, o.parts[0])?;
            prefix.extend_from_slice(&path);
            return Some(prefix.into());
        }
        Some(path)
    }

    pub(super) fn inherited_format(
        &self,
        scopes: &[Scope],
        i: usize,
        compatible: impl Fn(usize) -> bool,
    ) -> Option<Arc<Format>> {
        let o = &self.nodes[i];
        let child = |id: &usize| {
            let style = self.formats.get(id)?;
            compatible(*id).then(|| style.clone())
        };
        match o.form {
            Form::Range => {
                let a = self.formats.get(&o.parts[0]).cloned();
                let b = self.formats.get(&o.parts[1]).cloned();
                (a.is_some() || b.is_some()).then(|| Arc::new(Format::Range(a, b)))
            }
            Form::Endpoint(bound) => {
                let Format::Range(a, b) = self.formats.get(&o.parts[0])?.as_ref() else {
                    return None;
                };
                match bound {
                    crate::compiler::parsing::RangeBound::Lower => a.clone(),
                    crate::compiler::parsing::RangeBound::Upper => b.clone(),
                }
            }
            Form::Projection(_) => {
                let mut style = self.format_operand(i, child)?;
                if matches!(*style, Format::Amount { .. } | Format::Range(..)) {
                    let path = self.receiver(scopes, o.parts[0])?;
                    let prepend = |s: &mut Arc<Format>| {
                        if let Format::Amount { receiver, .. } = Arc::make_mut(s) {
                            receiver.splice(..0, path.iter().cloned());
                        }
                    };
                    if let Format::Range(a, b) = Arc::make_mut(&mut style) {
                        a.iter_mut().chain(b).for_each(prepend);
                    } else {
                        prepend(&mut style);
                    }
                }
                Some(style)
            }
            Form::Additive(..) | Form::Primitive(Op::Add | Op::Sub) => {
                let style = self.format_operand(i, child)?;
                if let Format::Amount { receiver, .. } = style.as_ref() {
                    if receiver
                        .iter()
                        .any(|part| matches!(part, Segment::Member(_)))
                        && !o.parts.iter().all(|id| {
                            matches!(self.formats.get(id).map(AsRef::as_ref),
                            Some(Format::Amount { receiver: other, .. }) if other == receiver)
                        })
                    {
                        return None;
                    }
                }
                Some(style)
            }
            _ => self.format_operand(i, child),
        }
    }

    fn format_operand<T>(&self, i: usize, child: impl Fn(&usize) -> Option<T>) -> Option<T> {
        let o = &self.nodes[i];
        match o.form {
            // A span is a new amount. Its endpoints may use different units.
            Form::Primitive(Op::Sub)
                if matches!(
                    self.nodes[o.parts[0]].form,
                    Form::Endpoint(crate::compiler::parsing::RangeBound::Upper)
                ) && matches!(
                    self.nodes[o.parts[1]].form,
                    Form::Endpoint(crate::compiler::parsing::RangeBound::Lower)
                ) && self.nodes[o.parts[0]].parts == self.nodes[o.parts[1]].parts =>
            {
                None
            }
            Form::Name(key) | Form::Projection(key) => child(self.roots.get(&key)?),
            Form::Primitive(Op::Round | Op::Floor | Op::Ceil) => {
                o.parts.iter().rev().find_map(child)
            }
            Form::Primitive(Op::Abs | Op::Pow) => child(o.parts.first()?),
            Form::Primitive(Op::Mul | Op::Div)
            | Form::Additive(..)
            | Form::Primitive(Op::Add | Op::Sub) => o.parts.iter().find_map(child),
            Form::Choose | Form::Given(..) | Form::Shift(..) => child(o.parts.first()?),
            _ => None,
        }
    }
}
