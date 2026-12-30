//! Resolve unit names to a defining instance before emitting size expressions.
//! Copies of a definition share dimensions and unit labels. Each copy reads
//! its own size expressions.
use super::*;
use crate::compiler::parsing::{CommandArg, TypeConstraintCommand, UnitArg};
use crate::compiler::DecimalNumber;
use crate::runtime::eval::units::{try_calculate, Product};
use crate::runtime::ir::program::{Exprs, MeasureDecl, Program};
use crate::runtime::math::rationals::{divide, from_i64, multiply, one, same, Exact};
use crate::runtime::plan::measures::{comb_dim, dim, measure_ok};
use std::collections::BTreeSet;

pub(super) fn constant_product(
    coefficient: Option<&Rational>,
    sizes: &[Rational],
    powers: &[i64],
) -> Product {
    try_calculate(
        &mut crate::runtime::plan::occurrences::Direct,
        coefficient,
        sizes,
        powers,
    )
    .unwrap_or_else(|_| unreachable!("BUG: direct unit calculation cannot stop"))
}

struct TypePath<'a> {
    owner: usize,
    member: Option<usize>,
    base: &'a ParentType,
    range: bool,
    parents: Vec<(MemberId, bool)>,
    selection: Option<(MemberId, usize)>,
    /// The list that the path names, instead of the import of its rows.
    rows: Option<&'a str>,
}

impl TypePath<'_> {
    fn is_time(&self) -> bool {
        matches!(
            self.base,
            ParentType::Primitive {
                primitive: PrimitiveKind::Time | PrimitiveKind::TimeRange
            }
        )
    }
}

pub(super) struct UnitPath {
    pub owner: usize,
    pub members: Vec<MemberId>,
    pub measure: Option<usize>,
}

#[derive(Clone, Copy)]
struct Term {
    unit: Unit,
    exponent: i64,
    receiver: usize,
}

#[derive(Clone)]
struct Expansion {
    coefficient: Rational,
    terms: Vec<Term>,
}

impl Expansion {
    fn pairs(&self) -> Vec<(usize, i64)> {
        let mut pairs = self
            .terms
            .iter()
            .map(|t| (t.unit.measure, t.exponent))
            .collect::<Vec<_>>();
        pairs.sort();
        pairs
    }
}

#[derive(Clone, Copy)]
pub(super) struct Unit<S = usize> {
    pub measure: usize,
    pub label: usize,
    pub size: S,
}
pub(super) enum LocalAmount {
    Fixed(usize),
    Rows(BTreeMap<String, RowAmount>),
}

#[derive(Clone, Copy)]
pub(super) struct RowAmount {
    marker: usize,
    coefficient: usize,
    active: usize,
    value: usize,
}

/// A member whose value can be a copy of an amount in this unit. The two nodes
/// tell whether it is and give its number.
pub(super) struct AmountCopy {
    member: MemberId,
    unit: (String, Unit),
    flag: usize,
    number: usize,
}

#[derive(Default)]
pub(super) struct Measures {
    pub(super) constants: BTreeMap<usize, Rational>,
    display_products: BTreeMap<usize, display::Size>,
    scale_references: BTreeMap<usize, String>,
    // Only types declared by a direct import extend the caller's vocabulary.
    exports: BTreeMap<usize, BTreeSet<(usize, String)>>,
    pub month: Option<usize>,
    pub duration: Option<Span>,
    pub(super) ratios: BTreeMap<usize, Vec<(String, String, Rational)>>,
    pub(super) qualified_uses: BTreeSet<usize>,
    pub(super) declarers: BTreeMap<(usize, usize, usize), String>,
    pub(super) inherited: BTreeMap<(usize, usize, usize), usize>,
    selected: BTreeMap<(usize, usize), Vec<usize>>,
    next_basis: usize,
    derived: BTreeMap<usize, Vec<(usize, i64)>>,
    dimensions: BTreeMap<usize, Vec<(usize, i64)>>,
    pub spans: Vec<Span>,
    pub families: BTreeMap<usize, String>,
    pub names: BTreeMap<(usize, String), usize>,
    pub tables: BTreeMap<usize, Vec<(String, Unit)>>,
}

pub(super) fn dimension(m: usize) -> Elem {
    Elem::Measure(Meas::Dimension(vec![(m, 1)]))
}
pub(super) fn date_type(e: &Elem) -> bool {
    matches!(e,Elem::Measure(Meas::Dimension(v)) if v.as_slice()==[(0,1)])
}

impl Measures {
    fn span(&self, measure: usize) -> &Span {
        if measure == 0 {
            self.duration
                .as_ref()
                .expect("BUG: duration declaration missing")
        } else {
            &self.spans[measure - 1]
        }
    }

    pub(super) fn size_ids<'a>(&'a self, receiver: usize, unit: &'a Unit) -> &'a [usize] {
        self.selected
            .get(&(receiver, unit.size))
            .map_or(std::slice::from_ref(&unit.size), Vec::as_slice)
    }

    pub(super) fn declarations(&self, n: usize) -> Vec<MeasureDecl> {
        (0..n)
            .map(|id| {
                self.derived.get(&id).map_or(MeasureDecl::Own, |pairs| {
                    MeasureDecl::Derived(pairs.clone())
                })
            })
            .collect()
    }
    pub(super) fn is_calendar(&self, elem: &Elem) -> bool {
        matches!(elem, Elem::Measure(Meas::Dimension(v))
            if matches!(v.as_slice(), [(m, 1)] if Some(*m) == self.month))
    }

    pub(super) fn element(&self, m: usize) -> Elem {
        match self.dimensions.get(&m) {
            Some(v) if v.is_empty() => Elem::Measure(Meas::Ratio),
            Some(v) => Elem::Measure(Meas::Dimension(v.clone())),
            None => dimension(m),
        }
    }
}

type MeasureName<'a> = (
    Option<&'a str>,
    &'a str,
    &'a str,
    usize,
    Option<&'a crate::compiler::literals::DateTimeValue>,
);

fn measure_name<'a>(scopes: &'a [Scope], owner: usize, member: usize) -> MeasureName<'a> {
    let source = &scopes[owner];
    (
        source.book.as_deref(),
        source.spec.name.as_str(),
        source.spec.data[member].reference.name.as_str(),
        source.request_root,
        source.spec.effective_from(),
    )
}

pub(crate) fn builtin_ratio_factor(name: &str) -> Option<Rational> {
    match name {
        "percent" => Some(from_i64(100)),
        "permille" => Some(from_i64(1000)),
        _ => None,
    }
}

impl Graph {
    pub(crate) fn take_measure_names(&mut self) -> BTreeMap<(usize, String), usize> {
        std::mem::take(&mut self.measures.names)
    }

    // A public member can keep its name while the measure naming its
    // type changes. Link the declarations reached by actual projections
    // and bindings before allocating labels for their unit tables.
    fn measure_links<'a>(
        scopes: &'a [Scope],
    ) -> Result<BTreeMap<MeasureName<'a>, MeasureName<'a>>, Error> {
        let mut links = BTreeMap::new();
        // Resolve chains once per lookup. A bridge between two sets of
        // versions must not rescan every unrelated measure.
        let representative = |links: &mut BTreeMap<MeasureName<'a>, MeasureName<'a>>,
                              name: MeasureName<'a>| {
            let mut root = name;
            while let Some(&next) = links.get(&root) {
                root = next;
            }
            let mut current = name;
            while let Some(parent) = links.get_mut(&current) {
                current = std::mem::replace(parent, root);
            }
            root
        };
        // A temporal name alone is insufficient to identify a scale.
        // Join tables through shared constant units, including bridge versions.
        let mut anchors = BTreeMap::new();
        for (d, scope) in scopes.iter().enumerate() {
            for (i, field) in scope.spec.data.iter().enumerate() {
                let DataValue::Definition {
                    constraints: Some(commands),
                    ..
                } = &field.value
                else {
                    continue;
                };
                let id = measure_name(scopes, d, i);
                for command in commands {
                    let [CommandArg::Label(unit), CommandArg::UnitExpr(UnitArg::Factor(factor))] =
                        command.args.as_slice()
                    else {
                        continue;
                    };
                    let key = (id.0, id.1, id.2, id.3, unit, factor);
                    if let Some(other) = anchors.insert(key, id) {
                        let target = representative(&mut links, id);
                        let canonical = representative(&mut links, other);
                        if canonical != target {
                            links.insert(target, canonical);
                        }
                    }
                }
            }
        }
        for caller in scopes.iter().filter(|s| !s.alternatives.is_empty()) {
            let mut reads = BTreeSet::new();
            for rule in &caller.spec.rules {
                for e in std::iter::once(&rule.expression).chain(
                    rule.unless_clauses
                        .iter()
                        .flat_map(|c| [&c.condition, &c.result]),
                ) {
                    for id in e.table.ids() {
                        if let ExpressionKind::Reference(r) = e.table.kind(id) {
                            if let [alias] = r.segments.as_slice() {
                                if let Some(&label) = caller.labels.get(alias.as_str()) {
                                    reads.insert((label, r.name.as_str()));
                                }
                            }
                        }
                    }
                }
            }
            for data in &caller.spec.data {
                let DataValue::Definition {
                    base: Some(base), ..
                } = &data.value
                else {
                    continue;
                };
                let mut ty = base;
                while let ParentType::List { inner } | ParentType::Ranged { inner } = ty {
                    ty = inner;
                }
                if let ParentType::Qualified { spec_alias, inner } = ty {
                    if let (Some(&label), ParentType::Custom { name }) =
                        (caller.labels.get(spec_alias.as_str()), inner.as_ref())
                    {
                        reads.insert((label, name.as_str()));
                    }
                }
            }
            for &label in caller.alternatives.keys() {
                if let DataValue::Import { bindings, .. } = &caller.spec.data[label].value {
                    reads.extend(
                        bindings
                            .iter()
                            .filter(|b| b.path.segments.is_empty())
                            .map(|b| (label, b.path.name.as_str())),
                    );
                }
            }
            for (label, member) in reads {
                let Some(versions) = caller.alternatives.get(&label) else {
                    continue;
                };
                let mut first = None;
                for &(_, v) in versions {
                    let s = &scopes[v];
                    let Some(&l) = s.labels.get(member) else {
                        continue;
                    };
                    let Some(field) = s.spec.data.get(l) else {
                        continue;
                    };
                    let DataValue::Definition {
                        base: Some(base), ..
                    } = &field.value
                    else {
                        continue;
                    };
                    if !matches!(
                        base,
                        ParentType::Custom { .. }
                            | ParentType::Primitive {
                                primitive: PrimitiveKind::Measure
                            }
                    ) {
                        continue;
                    }
                    let at = span(&field.source_location);
                    let path = Self::type_path(scopes, v, Some(l), base, &at, 0)?;
                    if !matches!(
                        path.base,
                        ParentType::Primitive {
                            primitive: PrimitiveKind::Measure
                        }
                    ) {
                        continue;
                    }
                    let name = measure_name(
                        scopes,
                        path.owner,
                        path.member.expect("BUG: a named type has a declaration"),
                    );
                    let target = representative(&mut links, name);
                    let canonical = *first.get_or_insert(target);
                    if target.2 == canonical.2 || target.0 != canonical.0 || target.1 != canonical.1
                    {
                        continue;
                    }
                    links.insert(target, canonical);
                }
            }
        }
        for name in links.keys().copied().collect::<Vec<_>>() {
            representative(&mut links, name);
        }
        Ok(links)
    }

    // Register the shared time dimensions before visiting extensions. A caller
    // can declare an extension before its imported parent is visited.
    fn time_dimensions<'a>(
        &mut self,
        scopes: &'a [Scope],
        links: &BTreeMap<MeasureName<'a>, MeasureName<'a>>,
    ) -> Result<BTreeMap<MeasureName<'a>, usize>, Error> {
        let mut identities = BTreeMap::new();
        for (d, scope) in scopes.iter().enumerate() {
            for (i, field) in scope.spec.data.iter().enumerate() {
                let DataValue::Definition {
                    base, constraints, ..
                } = &field.value
                else {
                    continue;
                };
                let mut traits = constraints
                    .iter()
                    .flatten()
                    .filter(|c| c.command == TypeConstraintCommand::Trait);
                let Some(t) = traits.next() else { continue };
                let at = span(&t.source_location);
                if traits.next().is_some() {
                    return Err(error(Code::InvalidMeasure, &at, "duplicate measure trait"));
                }
                if !matches!(
                    base,
                    Some(ParentType::Primitive {
                        primitive: PrimitiveKind::Measure
                    })
                ) {
                    return Err(error(
                        Code::InvalidMeasure,
                        &at,
                        "a trait requires a measure declaration",
                    ));
                }
                let anchor = match t.args.as_slice() {
                    [CommandArg::Label(n)] if n == "duration" => "second",
                    [CommandArg::Label(n)] if n == "calendar" => "month",
                    _ => {
                        return Err(error(
                            Code::InvalidMeasure,
                            &at,
                            "Expected either the duration trait or the calendar trait.",
                        ))
                    }
                };
                let mut units = constraints
                    .iter()
                    .flatten()
                    .filter(|c| c.command == TypeConstraintCommand::Unit);
                if !units.any(|u| {
                    matches!(u.args.as_slice(),
                        [CommandArg::Label(name), CommandArg::UnitExpr(UnitArg::Factor(n))]
                        if name == anchor && *n == DecimalNumber::from(1))
                }) {
                    return Err(error(
                        Code::InvalidMeasure,
                        &at,
                        format!("the trait requires {anchor} 1"),
                    ));
                }
                let m = if anchor == "second" {
                    self.measures.duration.get_or_insert(at.clone());
                    0
                } else {
                    *self.measures.month.get_or_insert_with(|| {
                        self.measures.spans.push(at.clone());
                        let id = self.measures.spans.len();
                        self.measures
                            .families
                            .insert(id, "lemma units.calendar".to_owned());
                        id
                    })
                };
                let name = measure_name(scopes, d, i);
                let id = *links.get(&name).unwrap_or(&name);
                if identities.insert(id, m).is_some_and(|prior| prior != m) {
                    return Err(error(
                        Code::InvalidMeasure,
                        &at,
                        "selected measure traits disagree",
                    ));
                }
            }
        }
        Ok(identities)
    }

    /// Whether a size reads a member that open storage does not hold.
    fn sealed_scale(scopes: &[Scope], mut d: usize, r: &Reference) -> bool {
        for part in r.segments.iter().chain([&r.name]) {
            let scope = &scopes[d];
            let Some(label) = scope.labels.get(part.as_str()) else {
                return false;
            };
            if scope
                .open_fields
                .as_ref()
                .is_some_and(|open| !open.contains(label))
            {
                return true;
            }
            let Some(&child) = scope.children.get(label) else {
                return false;
            };
            d = child;
        }
        false
    }

    pub(super) fn declare_measures(&mut self, scopes: &[Scope]) -> Result<(), Error> {
        // Open storage cannot read the configured application. Keep a
        // caller-dependent scale open until the receiving row sizes the
        // original coefficient. A sealed literal is available in both.
        let mut scales = BTreeMap::new();
        for owner in scopes {
            for (&list, &alias) in &owner.templates {
                let Some(raw) = scopes[owner.rows[&list]].storage else {
                    continue;
                };
                let DataValue::Import { bindings, .. } = &owner.spec.data[alias].value else {
                    continue;
                };
                for binding in bindings {
                    if binding.path.segments.is_empty() {
                        scales.insert((raw, binding.path.name.as_str()), &binding.rhs);
                    }
                }
            }
        }
        let links = Self::measure_links(scopes)?;
        let mut identities = self.time_dimensions(scopes, &links)?;
        let mut pending = Vec::new();
        let mut own = std::collections::BTreeSet::new();
        let mut labels = BTreeMap::new();
        let mut declared = BTreeMap::<(usize, String), Vec<Unit<&UnitArg>>>::new();
        let mut resolved = BTreeMap::new();
        let mut declarations = Vec::new();
        let mut extensions = BTreeMap::new();
        let mut bases = BTreeSet::new();
        for (d, s) in scopes.iter().enumerate() {
            for (field_id, field) in s.spec.data.iter().enumerate() {
                let DataValue::Definition {
                    base: Some(base),
                    constraints,
                    ..
                } = &field.value
                else {
                    continue;
                };
                let at = span(&field.source_location);
                let name = &field.reference.name;
                let adds_units = constraints
                    .iter()
                    .flatten()
                    .any(|c| c.command == TypeConstraintCommand::Unit);
                if !adds_units {
                    let mut ty = base;
                    while let ParentType::List { inner } | ParentType::Ranged { inner } = ty {
                        ty = inner;
                    }
                    if let ParentType::Qualified { spec_alias, inner } = ty {
                        if let ParentType::Custom { name } = inner.as_ref() {
                            if let Some(&child) = s
                                .labels
                                .get(spec_alias.as_str())
                                .and_then(|label| s.children.get(label))
                            {
                                self.measures
                                    .exports
                                    .entry(d)
                                    .or_default()
                                    .insert((child, name.clone()));
                            }
                        }
                    }
                }
                if !adds_units
                    && !matches!(
                        base,
                        ParentType::Primitive {
                            primitive: PrimitiveKind::Measure
                        }
                    )
                {
                    continue;
                }
                let path = Self::type_path(scopes, d, Some(field_id), base, &at, 0)?;
                if path.selection.is_some() {
                    return Err(error(
                        Code::InvalidMeasure,
                        &at,
                        "an extension needs a statically selected parent table",
                    ));
                }
                let is_ratio = matches!(
                    path.base,
                    ParentType::Primitive {
                        primitive: PrimitiveKind::Ratio
                    }
                );
                if path.range
                    || (!is_ratio
                        && !matches!(
                            path.base,
                            ParentType::Primitive {
                                primitive: PrimitiveKind::Measure
                            }
                        ))
                {
                    return Err(error(Code::InvalidMeasure, &at,"only measures and ratios declare units. A measure range or ratio range uses the units of its endpoints"));
                }
                let measure = (!is_ratio).then(|| {
                    let member = path.member.expect("BUG: a named measure has a declaration");
                    let parent = &scopes[path.owner].spec.data[member];
                    let parent_name = measure_name(scopes, path.owner, member);
                    let id = *links.get(&parent_name).unwrap_or(&parent_name);
                    let measure = *identities.entry(id).or_insert_with(|| {
                        self.measures.spans.push(span(&parent.source_location));
                        let (book, spec, field, ..) = id;
                        let family = match book {
                            Some(book) => format!("{book} {spec}.{field}"),
                            None => format!("{spec}.{field}"),
                        };
                        self.measures
                            .families
                            .insert(self.measures.spans.len(), family);
                        self.measures.spans.len()
                    });
                    self.measures.names.insert((d, name.clone()), measure);
                    measure
                });
                if let Some(m) = measure {
                    if path.owner != d
                        && extensions
                            .insert((d, m), path.owner)
                            .is_some_and(|previous| previous != path.owner)
                    {
                        return Err(error(
                            Code::InvalidMeasure,
                            &at,
                            "a child table cannot inherit rates from two independent instances",
                        ));
                    }
                    if matches!(
                        base,
                        ParentType::Primitive {
                            primitive: PrimitiveKind::Measure
                        }
                    ) && !bases.insert((d, m))
                    {
                        return Err(error(Code::InvalidMeasure, &at,format!("selected versions would equate distinct measure declarations at {name}")));
                    }
                }
                let mut seen = std::collections::BTreeSet::new();
                for c in constraints
                    .iter()
                    .flatten()
                    .filter(|c| c.command == TypeConstraintCommand::Unit)
                {
                    let site = span(&c.source_location);
                    let [CommandArg::Label(unit), CommandArg::UnitExpr(arg)] = c.args.as_slice()
                    else {
                        return Err(error(
                            Code::InvalidUnit,
                            &site,
                            "Specify a unit name and its size.",
                        ));
                    };
                    if !seen.insert(unit) {
                        return Err(error(
                            Code::DuplicateUnit,
                            &site,
                            format!("duplicate unit {unit}"),
                        ));
                    }
                    let Some(measure) = measure else {
                        let UnitArg::Factor(n) = arg else {
                            return Err(error(
                                Code::InvalidUnitSize,
                                &site,
                                "a ratio unit needs a positive literal factor",
                            ));
                        };
                        if n.is_sign_negative() || n.is_zero() {
                            return Err(error(
                                Code::InvalidUnitSize,
                                &site,
                                "a ratio unit needs a positive literal factor",
                            ));
                        }
                        if let Some(builtin) = builtin_ratio_factor(unit) {
                            if !same(&builtin, &n.rational()) {
                                return Err(error(
                                    Code::DuplicateUnit,
                                    &site,
                                    format!("The unit '{unit}' is inherited. Choose a different unit name."),
                                ));
                            }
                            continue;
                        }
                        self.measures.ratios.entry(d).or_default().push((
                            name.clone(),
                            unit.clone(),
                            n.rational(),
                        ));
                        continue;
                    };
                    let next = labels.len() + if measure == 0 { 2 } else { 0 };
                    let label = match (measure, unit.as_str()) {
                        (0, "second") => 0,
                        (0, "microsecond") => {
                            if !matches!(arg, UnitArg::Factor(n) if DecimalNumber::step(6).as_ref() == Some(n))
                            {
                                return Err(error(
                                    Code::InvalidUnit,
                                    &site,
                                    "duration requires microsecond 0.000001",
                                ));
                            }
                            1
                        }
                        _ => *labels.entry((measure, unit)).or_insert(next),
                    };
                    let rows = declared.entry((d, unit.clone())).or_default();
                    if let Some(inherited) = rows
                        .iter()
                        .find(|u| u.measure == measure && u.label == label)
                    {
                        if inherited.size == arg {
                            continue;
                        }
                        return Err(error(
                            Code::DuplicateUnit,
                            &site,
                            format!(
                                "The unit '{unit}' is inherited. Choose a different unit name."
                            ),
                        ));
                    }
                    rows.push(Unit {
                        measure,
                        label,
                        size: arg,
                    });
                    self.measures
                        .declarers
                        .insert((d, measure, label), name.clone());
                    declarations.push((d, measure, label, unit, site, arg));
                }
                if !is_ratio && seen.is_empty() {
                    return Err(error(
                        Code::InvalidMeasure,
                        &at,
                        "a base measure needs a positive constant unit",
                    ));
                }
            }
        }
        // A child in another definition needs its own table. Copy literal
        // anchors for Linked, and read computed sizes from their original
        // receiver so errors and missing rates retain the declaring instance.
        let mut inherited = Vec::new();
        for ((d, measure), owner) in extensions {
            for &(source, m, label, unit, ref site, arg) in &declarations {
                if source != owner || m != measure {
                    continue;
                }
                let rows = declared.entry((d, unit.clone())).or_default();
                if rows.iter().any(|u| u.measure == m && u.label == label) {
                    let (_, _, _, _, declared_at, _) = declarations
                        .iter()
                        .find(|(owner, family, row, ..)| {
                            *owner == d && *family == m && *row == label
                        })
                        .expect("BUG: conflicting unit was declared on the child");
                    return Err(error(
                        Code::DuplicateUnit,
                        declared_at,
                        format!("The unit '{unit}' is inherited. Choose a different unit name."),
                    ));
                }
                rows.push(Unit {
                    measure: m,
                    label,
                    size: arg,
                });
                self.measures.inherited.insert((d, m, label), owner);
                if matches!(arg, UnitArg::Factor(_)) {
                    inherited.push((d, m, label, unit, site.clone(), arg));
                } else {
                    let scale = self.push(site, Form::Number(one()), vec![]);
                    pending.push((
                        d,
                        m,
                        label,
                        unit,
                        site.clone(),
                        scale,
                        vec![(unit.clone(), 1)],
                    ));
                }
            }
        }
        declarations.extend(inherited);
        let mut constants = BTreeMap::new();
        let mut anchors = BTreeMap::new();
        let factor_owner =
            |graph: &Self, d: usize, unit: &str, at: &Span| -> Result<Option<usize>, Error> {
                let found = graph.bare_candidate(
                    scopes,
                    d,
                    unit,
                    at,
                    ("factor", |owner| {
                        declared
                            .get(&(owner, unit.to_owned()))
                            .into_iter()
                            .flatten()
                            .copied()
                    }),
                    |a, b| matches!((a,b),(UnitArg::Factor(a),UnitArg::Factor(b)) if a==b),
                )?;
                Ok(found.map(|(owner, ..)| owner))
            };
        for (d, measure, label, unit, site, arg) in declarations {
            let size = match arg {
                UnitArg::Factor(n) | UnitArg::Expr(n, _) if n.is_sign_negative() || n.is_zero() => {
                    return Err(error(
                        Code::InvalidUnitSize,
                        &site,
                        "unit sizes must be positive",
                    ));
                }
                UnitArg::Factor(n) => {
                    self.literal(scopes, d, &ParsedValue::Number(n.clone()), &site)?
                }
                UnitArg::Reference(r) => {
                    // A plain path can name either a numeric member or a unit,
                    // including a unit declared later in this table.
                    let path = r.segments.iter().map(String::as_str).collect::<Vec<_>>();
                    if let Ok(UnitPath {
                        owner,
                        measure: wanted,
                        ..
                    }) = self.unit_path(scopes, d, &path, &r.to_string(), &site)
                    {
                        let owner =
                            if path.is_empty() && !scopes[d].labels.contains_key(r.name.as_str()) {
                                factor_owner(self, d, &r.name, &site)?
                            } else {
                                Some(owner)
                            };
                        if let Some(owner) = owner.filter(|&o| {
                            declared.get(&(o, r.name.clone())).is_some_and(|units| {
                                units.iter().any(|u| wanted.is_none_or(|v| v == u.measure))
                            })
                        }) {
                            if wanted.is_none()
                                && scopes[owner].labels.contains_key(r.name.as_str())
                            {
                                return Err(error(
                                    Code::AmbiguousUnit,
                                    &site,
                                    format!("'{r}' could refer to a unit or a property."),
                                ));
                            }
                            let coefficient = self.push(&site, Form::Number(one()), vec![]);
                            pending.push((
                                d,
                                measure,
                                label,
                                unit,
                                site,
                                coefficient,
                                vec![(r.to_string(), 1)],
                            ));
                            continue;
                        }
                    }
                    if path.is_empty() && !scopes[d].labels.contains_key(r.name.as_str()) {
                        return Err(error(
                            Code::UnknownUnit,
                            &site,
                            format!("Unknown unit '{r}' or number in the definition of '{unit}'"),
                        ));
                    }
                    // Storage carries coefficients. Computed and caller-bound
                    // scales become available on the configured instance.
                    let binding = scales
                        .get(&(d, r.name.as_str()))
                        .filter(|_| r.segments.is_empty());
                    let size = if Self::sealed_scale(scopes, d, r) || binding.is_some() {
                        let label = self.change_label(scopes, &[d]);
                        let factor = match binding {
                            Some(UsesBindingRhs::Literal(v)) => {
                                self.literal(scopes, d, v, &site)?
                            }
                            Some(UsesBindingRhs::References { .. }) | None => self.push(
                                &site,
                                Form::Given((d, label), Some(Elem::Number)),
                                vec![],
                            ),
                        };
                        self.member(d, label, format!("#bound{label}"), factor);
                        self.push(&site, Form::Name((d, label)), vec![])
                    } else {
                        self.reference(scopes, d, r, &site)?
                    };
                    self.measures.scale_references.insert(size, r.to_string());
                    size
                }
                UnitArg::Expr(n, fs) => {
                    let coefficient =
                        self.literal(scopes, d, &ParsedValue::Number(n.clone()), &site)?;
                    let terms = fs
                        .iter()
                        .map(|f| (f.measure_ref.clone(), i64::from(f.exp)))
                        .collect();
                    pending.push((d, measure, label, unit, site, coefficient, terms));
                    continue;
                }
            };
            let row = Unit {
                measure,
                label,
                size,
            };
            if let Form::Number(n) = &self.nodes[size].form {
                constants.insert(size, n.clone());
                anchors.entry((d, measure)).or_insert(row);
            }
            own.insert(measure);
            resolved.insert((d, measure, label), row);
            self.measures
                .tables
                .entry(d)
                .or_default()
                .push((unit.clone(), row));
        }
        self.measures.next_basis = labels.len() + 2;
        // A table with only computed rates still has a dimension. Its private
        // basis never reads a rate or links it to another declaration. The
        // instances of one spec share the declaration, so they share its basis.
        let mut declared_bases = BTreeMap::new();
        for (d, measure) in bases {
            if own.contains(&measure) && !anchors.contains_key(&(d, measure)) {
                let label = *declared_bases
                    .entry((std::ptr::from_ref(scopes[d].spec), measure))
                    .or_insert_with(|| self.basis_label());
                let basis = self.private_basis(d, measure, label);
                constants.insert(basis.size, one());
                anchors.insert((d, measure), basis);
            }
        }
        let pending_ids = pending
            .iter()
            .enumerate()
            .map(|(i, (d, measure, label, ..))| ((*d, *measure, *label), i))
            .collect::<BTreeMap<_, _>>();
        let mut dependencies = vec![vec![]; pending.len()];
        let mut rows = Vec::new();
        let mut signatures = BTreeMap::new();
        let mut derived_families = BTreeSet::new();
        let mut receivers = vec![BTreeMap::new(); scopes.len()];
        for (i, (d, measure, label, name, site, coefficient, fs)) in pending.into_iter().enumerate()
        {
            let mut terms = Vec::new();
            for (reference, exponent) in fs {
                let mut path = reference.split('.').collect::<Vec<_>>();
                let unit = path.pop().expect("BUG: unit path has a final name");
                let unknown = || {
                    error(
                        Code::UnknownUnit,
                        &site,
                        format!("Unknown unit '{reference}' in the definition of '{name}'"),
                    )
                };
                let (owner, receiver, wanted) =
                    if let Some(&source) = self.measures.inherited.get(&(d, measure, label)) {
                        (
                            source,
                            self.import_receiver(scopes, d, source, &site)?,
                            Some(measure),
                        )
                    } else if path.is_empty() {
                        let owner = factor_owner(self, d, unit, &site)?.ok_or_else(unknown)?;
                        (owner, self.import_receiver(scopes, d, owner, &site)?, None)
                    } else {
                        self.unit_owner(scopes, d, &path, &reference, &site)?
                    };
                let mut candidates = declared
                    .get(&(owner, unit.into()))
                    .into_iter()
                    .flatten()
                    .filter(|u| wanted.is_none_or(|v| v == u.measure));
                let target = candidates.next().ok_or_else(unknown)?;
                if candidates.next().is_some() {
                    return Err(error(
                        Code::AmbiguousUnit,
                        &site,
                        format!("ambiguous factor {unit}"),
                    ));
                }
                let key = (owner, target.measure, target.label);
                if let Some(&j) = pending_ids.get(&key) {
                    dependencies[i].push(j)
                }
                let instance =
                    receiver.unwrap_or_else(|| self.push(&site, Form::SelfInstance(d), vec![]));
                receivers[d].entry(owner).or_insert(instance);
                terms.push((key, exponent, instance));
            }
            // Compare resolved unit identities, independent of spelling and factor order.
            if terms.len() > 1 || terms.iter().any(|(_, exponent, _)| *exponent != 1) {
                derived_families.insert(measure);
                let mut signature = terms
                    .iter()
                    .map(|&(key, exponent, _)| (key, exponent))
                    .collect::<Vec<_>>();
                signature.sort();
                let &mut (previous, other) =
                    signatures.entry((d, signature)).or_insert((measure, name));
                if previous != measure {
                    let first = self.qualified_unit(scopes, d, d, previous, other, &site)?;
                    let second = self.qualified_unit(scopes, d, d, measure, name, &site)?;
                    return Err(error(
                        Code::AmbiguousUnit,
                        &site,
                        format!("ambiguous unit signature for '{first}' and '{second}'"),
                    ));
                }
            }
            rows.push((d, measure, label, name, site, coefficient, terms));
        }
        let order =
            super::evidence::ordered_nodes(dependencies, 0..rows.len()).map_err(|cycle| {
                let measures = cycle.iter().map(|&i| rows[i].1).collect::<BTreeSet<_>>();
                let units = cycle
                    .iter()
                    .map(|&i| rows[i].3.as_str())
                    .collect::<Vec<_>>();
                let kind = if measures.len() > 1 {
                    "circular dependency between compound measures"
                } else {
                    "circular unit dependency"
                };
                Error::Cycle(crate::compiler::Cycle {
                    sites: cycle.iter().map(|&i| rows[i].4.clone()).collect(),
                    rules: Vec::new(),
                    data: Vec::new(),
                    context: Some(format!("{kind} ({})", units.join(", "))),
                })
            })?;
        let mut mixed = BTreeSet::new();
        let mut ordered = Vec::new();
        for i in order {
            let (d, measure, label, name, site, coefficient, terms) = &rows[i];
            let (d, measure, label, coefficient) = (*d, *measure, *label, *coefficient);
            let (factors, instances): (Vec<_>, Vec<_>) = terms
                .iter()
                .map(|(key, exp, instance)| ((resolved[key], *exp), *instance))
                .unzip();
            let size = if matches!(factors.as_slice(),[(u,1)] if u.measure==measure) {
                let target = factors[0].0;
                if let Some(&source) = self.measures.inherited.get(&(d, measure, label)) {
                    if self.measures.derived.contains_key(&measure) {
                        let amount = self.push(site, Form::Compound(measure, factors), instances);
                        self.push(site, Form::Primitive(Op::Mul), vec![coefficient, amount])
                    } else {
                        let anchor = anchors
                            .get(&(source, measure))
                            .copied()
                            .expect("BUG: checked base measure has a constant unit");
                        self.base_alias(site, coefficient, target, instances[0], Some(anchor))
                    }
                } else {
                    self.expand_alias(
                        site,
                        coefficient,
                        target,
                        instances[0],
                        anchors.get(&(d, measure)).copied(),
                        &constants,
                    )?
                }
            } else {
                // A sole foreign unit extends its family. A genuine compound
                // can also name an equivalent scale after its factors cancel.
                if !derived_families.contains(&measure) {
                    if let [((source, target, unit), 1, _)] = terms.as_slice() {
                        let source = self
                            .measures
                            .inherited
                            .get(&(*source, *target, *unit))
                            .unwrap_or(source);
                        let owner = &self.measures.declarers[&(*source, *target, *unit)];
                        return Err(error(
                            Code::InvalidUnit,
                            site,
                            format!("To define '{name}' using a single unit from '{owner}', extend '{owner}'."),
                        ));
                    }
                }
                if own.contains(&measure) {
                    return Err(error(
                        Code::InvalidUnit,
                        site,
                        "a base unit cannot also define a derived dimension",
                    ));
                }
                let mut pairs = factors
                    .iter()
                    .map(|(u, exp)| (u.measure, *exp))
                    .collect::<Vec<_>>();
                pairs.sort();
                if self
                    .measures
                    .derived
                    .entry(measure)
                    .or_insert_with(|| pairs.clone())
                    != &pairs
                {
                    mixed.insert(measure);
                }
                let product = self.push(site, Form::Compound(measure, factors), instances);
                self.push(site, Form::Primitive(Op::Mul), vec![coefficient, product])
            };
            let unit = Unit {
                measure,
                label,
                size,
            };
            if let Form::Number(n) = &self.nodes[size].form {
                constants.insert(size, n.clone());
            } else if let Some(product) = self.product(size) {
                if let Some((values, powers)) = Self::constant_terms(&product.terms, &constants) {
                    if product.terms.iter().all(|&t| self.local_term(d, t)) {
                        if let Product::Done(value) =
                            constant_product(Some(&product.coefficient), &values, &powers)
                        {
                            constants.insert(size, value);
                        }
                    } else if product
                        .terms
                        .iter()
                        .all(|t| !self.selected_receiver(scopes, t.receiver))
                    {
                        // Retain the declared factors before normalization introduces private bases.
                        self.measures.display_products.insert(
                            size,
                            display::Size::Compound(product.coefficient.clone(), values, powers),
                        );
                    }
                }
                if product.terms.iter().any(|t| t.unit.measure == measure)
                    || !self.one_instance_per_measure(&product)
                {
                    mixed.insert(measure);
                }
                ordered.push((d, unit));
            }
            resolved.insert((d, measure, label), unit);
            self.measures
                .tables
                .entry(d)
                .or_default()
                .push(((*name).clone(), unit));
        }
        let mut program = Program {
            root: 0,
            definitions: vec![],
            measures: self.measures.declarations(self.measures.spans.len() + 1),
            exprs: Exprs::new(),
        };
        // A cancelled physical dimension is a scale, not a Core measure.
        // Fold its constant factors into dependent products before admission.
        let ratios = self
            .measures
            .derived
            .keys()
            .copied()
            .filter(|&m| dim(&program, m).is_some_and(|v| v.is_empty()))
            .collect::<BTreeSet<_>>();
        if !ratios.is_empty() {
            for &(owner, unit) in &ordered {
                let product = self
                    .product(unit.size)
                    .expect("BUG: ordered size is a product");
                let site = self.nodes[unit.size].at.clone();
                let dimensionless = ratios.contains(&unit.measure);
                let (scales, terms): (Vec<_>, Vec<_>) = product
                    .terms
                    .into_iter()
                    .partition(|term| dimensionless || ratios.contains(&term.unit.measure));
                if scales.is_empty() {
                    continue;
                }
                let (values, powers) =
                    Self::constant_terms(&scales, &constants).ok_or_else(|| {
                        error(
                            Code::InvalidUnitSize,
                            &site,
                            "a dimensionless unit requires constant scales",
                        )
                    })?;
                let Product::Done(scale) =
                    constant_product(Some(&product.coefficient), &values, &powers)
                else {
                    return Err(error(
                        Code::ExactLimit,
                        &site,
                        "the dimensionless scale exceeds the exact limit",
                    ));
                };
                if dimensionless {
                    if comb_dim(
                        &program,
                        &Expansion {
                            terms: scales,
                            coefficient: scale.clone(),
                        }
                        .pairs(),
                    )
                    .is_none_or(|v| !v.is_empty())
                    {
                        return Err(error(
                            Code::InvalidUnit,
                            &site,
                            "inconsistent dimensionless unit factors",
                        ));
                    }
                    let Exact::Value(factor) = divide(&one(), &scale) else {
                        return Err(error(
                            Code::ExactLimit,
                            &site,
                            "the ratio exceeds the exact limit",
                        ));
                    };
                    let ty = self.measures.declarers[&(owner, unit.measure, unit.label)].clone();
                    let name = self.measures.tables[&owner]
                        .iter()
                        .find(|(_, u)| u.size == unit.size)
                        .expect("BUG: declared scale")
                        .0
                        .clone();
                    self.measures
                        .ratios
                        .entry(owner)
                        .or_default()
                        .push((ty, name, factor));
                    constants.insert(unit.size, scale);
                } else {
                    let coefficient = self.push(&site, Form::Number(scale), vec![]);
                    let value = self.compound(&site, unit.measure, terms);
                    self.nodes[unit.size].parts = vec![coefficient, value];
                }
            }
            ordered.retain(|(_, u)| !ratios.contains(&u.measure));
            mixed.retain(|m| !ratios.contains(m));
            for table in self.measures.tables.values_mut() {
                table.retain(|(_, u)| !ratios.contains(&u.measure));
            }
            self.measures.derived.retain(|m, pairs| {
                pairs.retain(|(m, _)| !ratios.contains(m));
                !ratios.contains(m)
            });
            for &m in &ratios {
                self.measures.dimensions.insert(m, vec![]);
            }
            program.measures = self.measures.declarations(self.measures.spans.len() + 1);
        }
        if !mixed.is_empty() {
            self.normalize_sizes(&ordered, &mixed, &constants, &program, &receivers)?;
            program.measures = self.measures.declarations(self.measures.spans.len() + 1);
        }
        for &m in self.measures.derived.keys() {
            let dimension = dim(&program, m);
            if !measure_ok(&program, m) {
                return Err(error(
                    Code::InvalidUnit,
                    self.measures.span(m),
                    "The measure has an invalid dimension or depends on itself.",
                ));
            }
            let v = dimension.expect("BUG: checked dimension");
            self.measures.dimensions.insert(m, v);
        }
        self.measures.constants = constants;
        Ok(())
    }

    // A selected receiver has one factor name but a size expression in each
    // selectable definition. Keep all those dependencies for rank checking
    // and history discovery, while Core reads only the selected definition.
    pub(super) fn selected_unit_sizes(&mut self, scopes: &[Scope]) -> Result<(), Error> {
        for node in &self.nodes {
            let mut record = |receiver: usize, unit: Unit| -> Result<(), Error> {
                let (owner, label) = match self.nodes[receiver].form {
                    Form::Name(member) | Form::Projection(member) => member,
                    _ => return Ok(()),
                };
                let Some(versions) = scopes[owner].alternatives.get(&label) else {
                    return Ok(());
                };
                let key = (receiver, unit.size);
                if self.measures.selected.contains_key(&key) {
                    return Ok(());
                }
                let name = self.measures.tables[&versions[0].1]
                    .iter()
                    .find_map(|(name, u)| {
                        (u.measure == unit.measure && u.label == unit.label).then_some(name)
                    })
                    .expect("BUG: the first selected definition supplies the resolved unit");
                let mut sizes = Vec::new();
                for &(_, version) in versions {
                    let row = self
                        .measures
                        .tables
                        .get(&version)
                        .into_iter()
                        .flatten()
                        .find(|(_, u)| u.measure == unit.measure && u.label == unit.label)
                        .ok_or_else(|| scopes[version].missing(&scopes[owner], name, &node.at))?;
                    sizes.push(row.1.size);
                }
                self.measures.selected.insert(key, sizes);
                Ok(())
            };
            match &node.form {
                Form::NamedUnit(unit) => record(node.parts[0], *unit)?,
                Form::Compound(_, fs) => {
                    for (&receiver, &(unit, _)) in node.parts.iter().zip(fs) {
                        record(receiver, unit)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn product(&self, size: usize) -> Option<Expansion> {
        let [coefficient, product] = self.nodes[size].parts.as_slice() else {
            return None;
        };
        let product = &self.nodes[*product];
        let Form::Compound(_, fs) = &product.form else {
            return None;
        };
        let Form::Number(n) = &self.nodes[*coefficient].form else {
            unreachable!("BUG: unit coefficient must be numeric")
        };
        Some(Expansion {
            coefficient: n.clone(),
            terms: fs
                .iter()
                .zip(&product.parts)
                .map(|(&(unit, exponent), &receiver)| Term {
                    unit,
                    exponent,
                    receiver,
                })
                .collect(),
        })
    }

    fn local_term(&self, d: usize, t: Term) -> bool {
        matches!(self.nodes[t.receiver].form, Form::SelfInstance(owner) if owner==d)
    }

    pub(super) fn display_size(&self, u: Unit) -> display::Size {
        let constants = &self.measures.constants;
        if let Some(size) = constants.get(&u.size) {
            return display::Size::Fixed(size.clone());
        }
        self.measures
            .display_products
            .get(&u.size)
            .cloned()
            .unwrap_or_else(|| {
                display::Size::Instance(
                    u.measure,
                    u.label,
                    self.measures.scale_references.get(&u.size).cloned(),
                )
            })
    }

    pub(super) fn selected_receiver(&self, scopes: &[Scope], id: usize) -> bool {
        matches!(self.nodes[id].form, Form::Name((parent,label)) | Form::Projection((parent,label)) if scopes[parent].alternatives.contains_key(&label))
    }

    fn constant_terms(
        terms: &[Term],
        constants: &BTreeMap<usize, Rational>,
    ) -> Option<(Vec<Rational>, Vec<i64>)> {
        terms
            .iter()
            .map(|&t| Some((constants.get(&t.unit.size)?.clone(), t.exponent)))
            .collect()
    }

    // Only a local, infallible size may disappear into its caller. For an
    // unknown rate, inversion exchanges numerator and denominator, and
    // multiplication by one cannot fail. Keep the actual rate occurrence.
    fn transparent(
        &self,
        d: usize,
        product: &Expansion,
        constants: &BTreeMap<usize, Rational>,
    ) -> bool {
        if !same(&product.coefficient, &one()) {
            return false;
        }
        let mut read = false;
        for &t in &product.terms {
            if self.local_term(d, t) && constants.get(&t.unit.size).is_some_and(|v| same(v, &one()))
            {
                continue;
            }
            if read || !matches!(t.exponent, 1 | -1) {
                return false;
            }
            read = true;
        }
        true
    }

    fn normalize_sizes(
        &mut self,
        ordered: &[(usize, Unit)],
        mixed: &BTreeSet<usize>,
        constants: &BTreeMap<usize, Rational>,
        program: &Program,
        receivers: &[BTreeMap<usize, usize>],
    ) -> Result<(), Error> {
        let mut expanded = BTreeMap::new();
        let mut tables = BTreeMap::<usize, Vec<(usize, Unit, Expansion)>>::new();
        for &(d, unit) in ordered {
            let original = self
                .product(unit.size)
                .expect("BUG: ordered size is a product");
            let size = self.expand_terms(d, unit, &original, &expanded, constants);
            if constants.contains_key(&unit.size) || self.transparent(d, &size, constants) {
                expanded.insert(unit.size, size.clone());
            }
            if mixed.contains(&unit.measure) {
                tables
                    .entry(unit.measure)
                    .or_default()
                    .push((d, unit, size));
            }
        }
        for (measure, rows) in tables {
            let first = &self.nodes[rows[0].1.size].at;
            let pairs = rows[0].2.pairs();
            let dimension = dim(program, measure)
                .filter(|v| !v.is_empty())
                .ok_or_else(|| {
                    error(
                        Code::IncompatibleUnits,
                        first,
                        "The derived unit has an invalid dimension.",
                    )
                })?;
            let mut conflict = false;
            for (_, unit, size) in &rows {
                let factors = size.pairs();
                let at = &self.nodes[unit.size].at;
                if comb_dim(program, &factors).as_ref() != Some(&dimension) {
                    return Err(error(
                        Code::IncompatibleUnits,
                        at,
                        format!(
                            "inconsistent unit dimensions with the row at {}:{}..{}",
                            first.file, first.start, first.end
                        ),
                    ));
                }
                if factors != pairs
                    || !self.one_instance_per_measure(size)
                    || factors.iter().any(|&(m, _)| m == measure)
                {
                    conflict = true;
                }
            }
            if conflict {
                // A checked product need not be reassociated. Keep it as
                // written inside the numeric coefficient of the common unit.
                let bases = rows
                    .iter()
                    .map(|(d, _, _)| self.unit_basis(*d, receivers, &dimension))
                    .collect::<Vec<_>>();
                self.measures.derived.insert(measure, dimension);
                let mut products = BTreeSet::new();
                for ((d, unit, _), basis) in rows.into_iter().zip(bases) {
                    // A scaled alias shares its target's product node.
                    if products.insert(self.nodes[unit.size].parts[1]) {
                        let original = self
                            .product(unit.size)
                            .expect("BUG: mixed row is a product");
                        if !self.one_instance_per_measure(&original) {
                            self.ordered_product(d, unit, &original, program, receivers)?;
                        }
                    }
                    self.preserve_product(unit, basis);
                }
            } else {
                self.measures.derived.insert(measure, pairs);
                for (_, unit, size) in rows {
                    let at = self.nodes[unit.size].at.clone();
                    let coefficient = self.push(&at, Form::Number(size.coefficient), vec![]);
                    let product = self.compound(&at, unit.measure, size.terms);
                    self.nodes[unit.size].parts = vec![coefficient, product];
                }
            }
        }
        Ok(())
    }

    // Core permits only one receiver per measure in a single unit node.
    // Read each named amount separately and strip its dimension with an
    // exact unit of size one. This also keeps intermediate dimensions out
    // of the type checker: only the final dimension has to fit.
    fn ordered_product(
        &mut self,
        d: usize,
        unit: Unit,
        original: &Expansion,
        program: &Program,
        receivers: &[BTreeMap<usize, usize>],
    ) -> Result<(), Error> {
        let product = self.nodes[unit.size].parts[1];
        let at = &self.nodes[product].at.clone();
        let zero = self.push(at, Form::Number(from_i64(0)), vec![]);
        let mut bases = BTreeMap::new();
        let mut sizes = Vec::new();
        let mut reads = Vec::new();
        for t in &original.terms {
            let measure = t.unit.measure;
            let basis = if let Some(&basis) = bases.get(&measure) {
                basis
            } else {
                let dimension =
                    dim(program, measure)
                        .filter(|v| !v.is_empty())
                        .ok_or_else(|| {
                            error(
                                Code::IncompatibleUnits,
                                at,
                                "The factor has an incompatible dimension.",
                            )
                        })?;
                let terms = self.unit_basis(d, receivers, &dimension);
                let basis = self.compound(at, measure, terms);
                bases.insert(measure, basis);
                basis
            };
            let amount = self.push(at, Form::NamedUnit(t.unit), vec![t.receiver]);
            let size = self.push(at, Form::Primitive(Op::Div), vec![amount, basis]);
            reads.push(self.push(at, Form::Primitive(Op::Is), vec![size, zero]));
            sizes.push((size, t.exponent));
        }

        // Like step_unit, collect *all* size violations before doing any
        // arithmetic. Every available size is positive, so no equality
        // can decide the disjunction early. The following guards demand
        // the accumulated product before each potentially failing power.
        // On success Core reuses the memoized sizes and prefix products.
        let mut guards = vec![self.push(
            at,
            Form::Junction(crate::compiler::parsing::LogicalConnective::Or),
            reads,
        )];
        let mut acc = None;
        for (size, exponent) in sizes {
            if !matches!(exponent, 1 | -1) {
                if let Some(prefix) = acc {
                    guards.push(self.push(at, Form::Primitive(Op::Is), vec![prefix, zero]));
                }
            }
            let power = if exponent == 1 {
                size
            } else {
                let exp = self.push(at, Form::Number(from_i64(exponent)), vec![]);
                self.push(at, Form::Primitive(Op::Pow), vec![size, exp])
            };
            acc = Some(match acc {
                None => power,
                Some(previous) => self.push(at, Form::Primitive(Op::Mul), vec![previous, power]),
            });
        }
        let value = acc.expect("BUG: a multi-instance product has factors");
        // Choose evaluates guards last-to-first. Only a violation can
        // interrupt this sequence; every branch denotes the same product.
        let mut parts = vec![value];
        for guard in guards.into_iter().rev() {
            parts.extend([guard, value]);
        }
        self.nodes[product].form = Form::Choose;
        self.nodes[product].parts = parts;
        Ok(())
    }

    fn amount_of_one(&mut self, site: &Span, amount: usize, n: &Rational) -> usize {
        if same(n, &one()) {
            return amount;
        }
        let Exact::Value(inverse) = divide(&one(), n) else {
            unreachable!("BUG: inversion preserves the exact limit")
        };
        let reciprocal = self.push(site, Form::Number(inverse), vec![]);
        self.push(site, Form::Primitive(Op::Mul), vec![reciprocal, amount])
    }

    fn compound(&mut self, at: &Span, measure: usize, terms: Vec<Term>) -> usize {
        let (factors, receivers) = terms
            .into_iter()
            .map(|t| ((t.unit, t.exponent), t.receiver))
            .unzip();
        self.push(at, Form::Compound(measure, factors), receivers)
    }

    fn one_instance_per_measure(&self, size: &Expansion) -> bool {
        let mut receivers = BTreeMap::new();
        for term in &size.terms {
            let owner = match self.nodes[term.receiver].form {
                Form::SelfInstance(_) => None,
                Form::Name(member) | Form::Projection(member) => Some(member),
                _ => unreachable!("BUG: a unit factor names a static instance"),
            };
            if receivers
                .insert(term.unit.measure, owner)
                .is_some_and(|previous| previous != owner)
            {
                return false;
            }
        }
        true
    }

    // Unit expressions refer only to static receivers. For a nested
    // dimension its defining table can be below the referenced derived
    // unit's owner. Follow only paths already used by authored factors.
    fn basis_receiver(
        &mut self,
        d: usize,
        measure: usize,
        receivers: &[BTreeMap<usize, usize>],
    ) -> (usize, usize) {
        let mut pending = vec![(d, None)];
        let mut seen = BTreeSet::new();
        while let Some((owner, path)) = pending.pop() {
            if !seen.insert(owner) {
                continue;
            }
            if self
                .measures
                .tables
                .get(&owner)
                .is_some_and(|table| table.iter().any(|(_, u)| u.measure == measure))
            {
                let receiver = path.unwrap_or_else(|| {
                    let at = self.measures.span(measure).clone();
                    self.push(&at, Form::SelfInstance(d), vec![])
                });
                return (owner, receiver);
            }
            for (&child, &member) in receivers[owner].iter().rev() {
                if seen.contains(&child) {
                    continue;
                }
                let receiver = if let Some(mut prefix) = path {
                    let mut projections = Vec::new();
                    let mut next = member;
                    loop {
                        let part = &self.nodes[next];
                        match part.form {
                            Form::Projection(label) => {
                                projections.push((label, part.at.clone()));
                                next = part.parts[0];
                            }
                            Form::Name(label) => {
                                projections.push((label, part.at.clone()));
                                break;
                            }
                            _ => unreachable!("BUG: a nested unit has a static receiver"),
                        }
                    }
                    for (label, at) in projections.into_iter().rev() {
                        prefix = self.push(&at, Form::Projection(label), vec![prefix]);
                    }
                    prefix
                } else {
                    member
                };
                pending.push((child, Some(receiver)));
            }
        }
        unreachable!("BUG: every base dimension comes from a resolved factor")
    }

    fn basis_label(&mut self) -> usize {
        let label = self.measures.next_basis;
        self.measures.next_basis += 1;
        label
    }

    fn private_basis(&mut self, owner: usize, measure: usize, label: usize) -> Unit {
        let name = self
            .measures
            .names
            .iter()
            .find_map(|((definition, name), &m)| {
                (*definition == owner && m == measure).then_some(name)
            })
            .expect("BUG: a base unit has a declaring measure");
        let name = format!("{}{name}", crate::runtime::BASIS_PREFIX);
        let at = self.measures.span(measure).clone();
        let size = self.push(&at, Form::Number(one()), vec![]);
        let unit = Unit {
            measure,
            label,
            size,
        };
        self.measures
            .tables
            .entry(owner)
            .or_default()
            .push((name, unit));
        unit
    }

    // Only the owning table gets a row. Its fresh label cannot link
    // otherwise unlinked versions. No name in Lemma denotes this basis.
    fn unit_basis(
        &mut self,
        d: usize,
        receivers: &[BTreeMap<usize, usize>],
        dimension: &[(usize, i64)],
    ) -> Vec<Term> {
        let mut terms = Vec::new();
        for &(measure, exponent) in dimension {
            let (owner, receiver) = self.basis_receiver(d, measure, receivers);
            let unit = if let Some((_, u)) = self.measures.tables[&owner].iter().find(|(_, u)| {
                u.measure == measure
                    && matches!(&self.nodes[u.size].form, Form::Number(n) if same(n,&one()))
            }) {
                *u
            } else {
                let label = self.basis_label();
                self.private_basis(owner, measure, label)
            };
            terms.push(Term {
                unit,
                receiver,
                exponent,
            });
        }
        terms
    }

    // Both operations by one are exact, even at the rational limit. The
    // original amount still evaluates in the declaring instance's size
    // frame, before the division, with each data-bearing occurrence intact.
    fn preserve_product(&mut self, unit: Unit, basis: Vec<Term>) {
        let at = self.nodes[unit.size].at.clone();
        let one_unit = self.compound(&at, unit.measure, basis);
        let parts = std::mem::take(&mut self.nodes[unit.size].parts);
        let scalar = matches!(self.nodes[parts[1]].form, Form::Choose);
        let original = self.push(&at, Form::Primitive(Op::Mul), parts);
        let numeric = if scalar {
            original
        } else {
            self.push(&at, Form::Primitive(Op::Div), vec![original, one_unit])
        };
        self.nodes[unit.size].parts = vec![numeric, one_unit];
    }

    fn expand_terms(
        &self,
        d: usize,
        unit: Unit,
        original: &Expansion,
        expanded: &BTreeMap<usize, Expansion>,
        constants: &BTreeMap<usize, Rational>,
    ) -> Expansion {
        let exact = constants.get(&unit.size);
        let mut terms: Vec<Term> = Vec::new();
        let mut positions = BTreeMap::new();
        let mut add = |mut t: Term, power: i64| -> Option<()> {
            t.exponent = t.exponent.checked_mul(power)?;
            // Only merge identical units. In an open product even a
            // constant multiplier can change where arithmetic first fails.
            if self.local_term(d, t)
                && constants
                    .get(&t.unit.size)
                    .is_some_and(|n| exact.is_some() || same(n, &one()))
            {
                let i = *positions.entry(t.unit.size).or_insert(terms.len());
                if let Some(previous) = terms.get_mut(i) {
                    previous.exponent = previous.exponent.checked_add(t.exponent)?;
                    return Some(());
                }
            }
            terms.push(t);
            Some(())
        };
        for &t in &original.terms {
            if self.local_term(d, t) {
                if let Some(inner) = expanded.get(&t.unit.size) {
                    if exact.is_some() || self.transparent(d, inner, constants) {
                        for &part in &inner.terms {
                            if add(part, t.exponent).is_none() {
                                return original.clone();
                            }
                        }
                        continue;
                    }
                }
            }
            if add(t, 1).is_none() {
                return original.clone();
            }
        }
        terms.retain(|t| t.exponent != 0);
        let coefficient = if let Some(value) = exact {
            assert!(
                terms.iter().all(|&t| self.local_term(d, t)),
                "BUG: constant expansion contains a foreign unit"
            );
            let (values, powers) = Self::constant_terms(&terms, constants)
                .expect("BUG: constant expansion contains constant units");
            let Product::Done(product) = constant_product(None, &values, &powers) else {
                return original.clone();
            };
            let Exact::Value(scale) = divide(value, &product) else {
                return original.clone();
            };
            if !matches!(constant_product(Some(&scale), &values, &powers),Product::Done(n) if same(&n,value))
            {
                return original.clone();
            }
            scale
        } else {
            original.coefficient.clone()
        };
        Expansion { coefficient, terms }
    }

    fn expand_alias(
        &mut self,
        site: &Span,
        coefficient: usize,
        u: Unit,
        receiver: usize,
        anchor: Option<Unit>,
        constants: &BTreeMap<usize, Rational>,
    ) -> Result<usize, Error> {
        let Form::Number(scale) = &self.nodes[coefficient].form else {
            unreachable!("BUG: alias coefficient must be numeric")
        };
        let source = &self.nodes[u.size];
        if !matches!(self.nodes[receiver].form, Form::SelfInstance(_)) {
            return Err(error(
                Code::InvalidUnit,
                site,
                "a unit alias cannot change its defining instance",
            ));
        }
        let (base, product) = if let Form::Number(n) = &source.form {
            (n, None)
        } else if let [base, product] = source.parts.as_slice() {
            if !matches!(self.nodes[*product].form, Form::Compound(..)) {
                return Ok(self.base_alias(site, coefficient, u, receiver, anchor));
            }
            let Form::Number(n) = &self.nodes[*base].form else {
                unreachable!("BUG: derived coefficient must be numeric")
            };
            // Reassociating two nontrivial multiplications can erase a
            // failing intermediate even when the final value fits.
            if !same(scale, &one()) && !same(n, &one()) && !constants.contains_key(&u.size) {
                let original = self.push(
                    site,
                    Form::Compound(u.measure, vec![(u, 1)]),
                    vec![receiver],
                );
                return Ok(self.push(site, Form::Primitive(Op::Mul), vec![coefficient, original]));
            }
            (n, Some(*product))
        } else {
            return Ok(self.base_alias(site, coefficient, u, receiver, anchor));
        };
        let Exact::Value(n) = multiply(base, scale) else {
            return Err(error(
                Code::ExactLimit,
                site,
                "unit coefficient is outside the exact limit",
            ));
        };
        let id = self.push(site, Form::Number(n), vec![]);
        Ok(if let Some(p) = product {
            self.push(site, Form::Primitive(Op::Mul), vec![id, p])
        } else {
            id
        })
    }

    fn base_alias(
        &mut self,
        site: &Span,
        coefficient: usize,
        u: Unit,
        receiver: usize,
        anchor: Option<Unit>,
    ) -> usize {
        // Read the unit itself so a nonpositive rate is attributed to the
        // original row. Division by an amount of size one is exact.
        let anchor = anchor.expect("BUG: a base table has a literal unit");
        let Form::Number(n) = &self.nodes[anchor.size].form else {
            unreachable!("BUG: a base table anchor is a number");
        };
        let n = n.clone();
        let amount = self.push(site, Form::NamedUnit(u), vec![receiver]);
        let unit = self.push(site, Form::NamedUnit(anchor), vec![receiver]);
        let basis = self.amount_of_one(site, unit, &n);
        let size = self.push(site, Form::Primitive(Op::Div), vec![amount, basis]);
        self.push(site, Form::Primitive(Op::Mul), vec![coefficient, size])
    }

    pub(super) fn field_type(
        &mut self,
        scopes: &[Scope],
        d: usize,
        field: Option<usize>,
        base: &ParentType,
        at: &Span,
    ) -> Result<(Elem, bool), Error> {
        use super::checks::{ParentCheck, SelectionCase};
        let path = Self::type_path(scopes, d, field, base, at, 0)?;
        let elem = self.path_element(scopes, &path, at)?;
        let time = path.is_time();
        if let (Some(list), Some(_), Some(member)) = (path.rows, field, path.member) {
            let name = &scopes[path.owner].spec.data[member].reference.name;
            if let Some(&measure) = self.measures.names.get(&(path.owner, name.clone())) {
                self.row_types.push(super::row_units::RowType {
                    owner: path.owner,
                    measure,
                    list: list.to_owned(),
                    at: at.clone(),
                });
            }
        }
        let mut parents = Vec::new();
        let prefix = path.selection.map_or(path.parents.len(), |(_, n)| n);
        parents.extend(
            path.parents[..prefix]
                .iter()
                .map(|&(field, endpoint)| ParentCheck {
                    field,
                    endpoint,
                    selection: None,
                }),
        );
        if let Some((selector, prefix)) = path.selection {
            let versions = &scopes[selector.0].alternatives[&selector.1];
            for index in 0..versions.len() {
                let candidate;
                let path = if index == 0 {
                    &path
                } else {
                    candidate = Self::type_path(scopes, d, field, base, at, index)?;
                    if scopes[selector.0].inherited(selector.1) {
                        for (&(first, _), &(other, _)) in path.parents[prefix..]
                            .iter()
                            .zip(&candidate.parents[prefix..])
                        {
                            check_constraints(scopes, selector.0, first, other, at)?;
                        }
                    }
                    if candidate.is_time() != time
                        || !crate::runtime::ir::syntax::same_elem(
                            &elem,
                            &self.path_element(scopes, &candidate, at)?,
                        )
                    {
                        return Err(error(
                            Code::IncompatibleVersions,
                            at,
                            "selected versions need one common data type",
                        ));
                    }
                    &candidate
                };
                parents.extend(path.parents[prefix..].iter().map(|&(field, endpoint)| {
                    ParentCheck {
                        field,
                        endpoint,
                        selection: Some(SelectionCase { selector, index }),
                    }
                }));
            }
        }
        let duration = matches!(
            path.base,
            ParentType::Primitive {
                primitive: PrimitiveKind::Measure
            }
        ) && super::checks::calendar_input(&elem);
        if let Some(l) = field {
            if duration {
                self.durations.insert((d, l));
            }
            if time {
                self.times.insert((d, l));
            }
            if let DataValue::Definition {
                list: None,
                constraints: Some(commands),
                ..
            } = &scopes[d].spec.data[l].value
            {
                for command in commands {
                    let site = span(&command.source_location);
                    match command.command {
                        TypeConstraintCommand::Length if !matches!(elem, Elem::Text) => {
                            return Err(error(
                                Code::InvalidConstraint,
                                &site,
                                "length requires text",
                            ));
                        }
                        TypeConstraintCommand::Precision => {
                            let kind = match path.base {
                                ParentType::Primitive {
                                    primitive:
                                        kind @ (PrimitiveKind::Number
                                        | PrimitiveKind::Measure
                                        | PrimitiveKind::Ratio),
                                } if !path.range => kind,
                                _ => {
                                    return Err(error(
                                        Code::InvalidConstraint,
                                        &site,
                                        "precision requires a number, a measure or a ratio",
                                    ))
                                }
                            };
                            let message = match (kind, command.args.as_slice()) {
                                (
                                    PrimitiveKind::Number,
                                    [CommandArg::Literal(ParsedValue::Number(_))],
                                )
                                | (
                                    PrimitiveKind::Measure | PrimitiveKind::Ratio,
                                    [CommandArg::Literal(ParsedValue::NumberWithUnit(..))],
                                ) => continue,
                                (
                                    PrimitiveKind::Number,
                                    [CommandArg::Literal(ParsedValue::NumberWithUnit(..))],
                                ) => "the precision step of a number has no unit".to_owned(),
                                (_, [CommandArg::Literal(ParsedValue::Number(_))]) => {
                                    format!("the precision step of a {kind} needs a unit")
                                }
                                _ => "the precision step must be a number".to_owned(),
                            };
                            return Err(error(Code::InvalidConstraint, &site, message));
                        }
                        TypeConstraintCommand::Suggest => {}
                        _ => continue,
                    }
                    let [CommandArg::Literal(value)] = command.args.as_slice() else {
                        return Err(error(
                            Code::InvalidSuggestion,
                            &site,
                            "a suggestion requires a literal",
                        ));
                    };
                    self.check_suggestion(scopes, (d, l), &path, &elem, value, &site)?;
                }
            }
            if !parents.is_empty() {
                self.parents.insert((d, l), parents);
            }
        } else if time {
            return Err(error(
                Code::InvalidList,
                at,
                "time lists require a declared field",
            ));
        }
        Ok((elem, duration))
    }

    fn path_element(&self, scopes: &[Scope], path: &TypePath, at: &Span) -> Result<Elem, Error> {
        let elem = match path.base {
            ParentType::Primitive {
                primitive: PrimitiveKind::Measure,
            } => {
                let member = path
                    .member
                    .ok_or_else(|| error(Code::InvalidMeasure, at, "Expected a named measure."))?;
                let declaration = &scopes[path.owner].spec.data[member];
                let name = &declaration.reference.name;
                let Some(&m) = self.measures.names.get(&(path.owner, name.clone())) else {
                    // A generic measure range has no table. Report unresolved suggestion
                    // units at their use before asking for a named endpoint type.
                    if let DataValue::Definition {
                        constraints: Some(commands),
                        ..
                    } = &declaration.value
                    {
                        for command in commands
                            .iter()
                            .filter(|c| c.command == TypeConstraintCommand::Suggest)
                        {
                            let [CommandArg::Literal(ParsedValue::Range(lo, hi))] =
                                command.args.as_slice()
                            else {
                                continue;
                            };
                            let site = span(&command.source_location);
                            for endpoint in [lo.as_ref(), hi.as_ref()] {
                                if let ParsedValue::NumberWithUnit(_, unit) = endpoint {
                                    self.suggested_unit(scopes, path.owner, unit, &site)?;
                                }
                            }
                        }
                    }
                    return Err(error(Code::InvalidMeasure, at, "Expected a named measure."));
                };
                self.measures.element(m)
            }
            _ => input_type(path.base, at)?,
        };
        let range = path.range;
        use crate::runtime::ir::syntax::RangeOf;
        if !range {
            return Ok(elem);
        }
        match elem {
            Elem::Number => Ok(Elem::Range(RangeOf::Number)),
            Elem::Measure(m) => Ok(Elem::Range(RangeOf::Measure(m))),
            _ => Err(error(
                Code::InvalidRange,
                at,
                "A range requires numbers, ratios, measures, dates or times.",
            )),
        }
    }

    pub(super) fn value_list_type<'a>(
        scopes: &[Scope<'a>],
        d: usize,
        base: &'a ParentType,
        at: &Span,
    ) -> Result<Option<(&'a ParentType, Vec<usize>)>, Error> {
        if let ParentType::List { inner } = base {
            return Ok(Some((inner, vec![])));
        }
        if !matches!(base, ParentType::Custom { .. }) {
            return Ok(None);
        }
        let path = Self::type_path(scopes, d, None, base, at, 0)?;
        let ParentType::List { inner } = path.base else {
            return Ok(None);
        };
        if path.range
            || path
                .parents
                .iter()
                .any(|&((owner, label), _)| owner != d || scopes[owner].rows.contains_key(&label))
        {
            return Err(error(Code::InvalidList, at, "Expected a local value list."));
        }
        Ok(Some((
            inner,
            path.parents
                .into_iter()
                .rev()
                .map(|((_, label), _)| label)
                .collect(),
        )))
    }

    fn type_path<'a>(
        scopes: &[Scope<'a>],
        d: usize,
        field: Option<usize>,
        base: &'a ParentType,
        at: &Span,
        version: usize,
    ) -> Result<TypePath<'a>, Error> {
        let mut selection = None;
        let mut parents = Vec::new();
        let mut owner = d;
        let mut ty = base;
        let mut visited = std::collections::BTreeSet::new();
        let mut member = field;
        let mut range = false;
        let mut rows = None;
        loop {
            match ty {
                ParentType::Ranged { inner } => {
                    if range {
                        return Err(error(
                            Code::InvalidRange,
                            at,
                            "a range cannot contain ranges",
                        ));
                    }
                    range = true;
                    ty = inner;
                }
                ParentType::Qualified { spec_alias, inner } => {
                    let scope = &scopes[owner];
                    let &label = scope.labels.get(spec_alias.as_str()).ok_or_else(|| {
                        error(
                            Code::InvalidImport,
                            at,
                            format!("Unknown spec or row list '{spec_alias}'."),
                        )
                    })?;
                    // A list used as a type qualifier names its declared
                    // element type. It does not select a runtime row.
                    let label = match scope.spec.data.get(label).map(|d| &d.value) {
                        Some(DataValue::Definition {
                            base: Some(ParentType::List { inner }),
                            ..
                        }) if scope.rows.contains_key(&label) => {
                            let ParentType::Custom { name } = inner.as_ref() else {
                                unreachable!("BUG: a row list has an instance type")
                            };
                            rows = Some(spec_alias.as_str());
                            scope.labels.get(name.as_str()).copied().unwrap_or(label)
                        }
                        _ => label,
                    };
                    if let Some(versions) = scope.alternatives.get(&label) {
                        if selection.is_some() {
                            return Err(error(
                                Code::InvalidDataExtension,
                                at,
                                "an inherited data type may cross only one dynamic selection",
                            ));
                        }
                        selection = Some(((owner, label), parents.len()));
                        owner = versions[version].1;
                    } else {
                        owner = *scope
                            .children
                            .get(&label)
                            .or_else(|| scope.rows.get(&label))
                            .ok_or_else(|| {
                                error(
                                    Code::InvalidImport,
                                    at,
                                    format!("'{spec_alias}' is not a `uses` import alias"),
                                )
                            })?;
                    }
                    ty = inner;
                }
                ParentType::Custom { name } => {
                    let s = &scopes[owner];
                    let parent_label = *s.labels.get(name.as_str()).ok_or_else(|| {
                        if let Some(((caller, _), _)) = selection {
                            s.missing(&scopes[caller], name, at)
                        } else {
                            use crate::parsing::lexer::{
                                keyword_from_identifier, token_kind_to_primitive,
                                COMPLETION_KEYWORD_LABELS,
                            };
                            let mut issue = crate::Diagnostic::at_source(
                                Code::UnknownDataType { name: name.clone() },
                                at.clone(),
                                format!("Unknown data type '{name}'."),
                            );
                            let primitives =
                                COMPLETION_KEYWORD_LABELS.iter().copied().filter(|word| {
                                    token_kind_to_primitive(&keyword_from_identifier(word))
                                        .is_some()
                                });
                            let local = s
                                .spec
                                .data
                                .iter()
                                .filter(|d| {
                                    matches!(d.value, DataValue::Definition { .. })
                                        && span(&d.source_location) != *at
                                })
                                .map(|d| d.reference.name.as_str());
                            if let Some(candidate) =
                                string_distance::closest_name(name, primitives.chain(local))
                            {
                                issue.suggest_name(name, candidate, false);
                            }
                            issue.into()
                        }
                    })?;
                    if parent_label >= s.spec.data.len()
                        && parent_label < s.spec.data.len() + s.spec.rules.len()
                    {
                        return Err(error(
                            Code::InvalidDataExtension,
                            at,
                            format!("'{name}' is a rule. Only data can be extended here."),
                        ));
                    }
                    member = Some(parent_label);
                    if !visited.insert((owner, parent_label)) {
                        return Err(error(
                            Code::CircularDataExtension,
                            at,
                            "Data cannot extend itself, directly or indirectly.",
                        ));
                    }
                    ty = match s.spec.data.get(parent_label).map(|a| &a.value) {
                        Some(DataValue::Definition {
                            base: Some(parent), ..
                        }) => parent,
                        // A literal defines its input kind, not a fallback for
                        // another declaration that references its type.
                        Some(DataValue::Definition {
                            value: Some(ParsedValue::Number(_)),
                            ..
                        }) => &ParentType::Primitive {
                            primitive: PrimitiveKind::Number,
                        },
                        Some(DataValue::Definition {
                            value: Some(ParsedValue::Text(_)),
                            ..
                        }) => &ParentType::Primitive {
                            primitive: PrimitiveKind::Text,
                        },
                        Some(DataValue::Definition {
                            value: Some(ParsedValue::Boolean(_)),
                            ..
                        }) => &ParentType::Primitive {
                            primitive: PrimitiveKind::Boolean,
                        },
                        Some(DataValue::Definition {
                            value: Some(ParsedValue::Date(_)),
                            ..
                        }) => &ParentType::Primitive {
                            primitive: PrimitiveKind::Date,
                        },
                        Some(DataValue::Definition {
                            value: Some(ParsedValue::Time(_)),
                            ..
                        }) => &ParentType::Primitive {
                            primitive: PrimitiveKind::Time,
                        },
                        _ => {
                            return Err(error(
                                Code::InvalidDataExtension,
                                at,
                                format!("'{name}' does not declare data."),
                            ))
                        }
                    };
                    parents.push(((owner, parent_label), range));
                }
                _ => {
                    return Ok(TypePath {
                        owner,
                        member,
                        base: ty,
                        range,
                        parents,
                        selection,
                        rows,
                    })
                }
            }
        }
    }

    fn unit_owner(
        &mut self,
        scopes: &[Scope],
        d: usize,
        segments: &[&str],
        path: &str,
        at: &Span,
    ) -> Result<(usize, Option<usize>, Option<usize>), Error> {
        let path = self.unit_path(scopes, d, segments, path, at)?;
        let receiver = self.unit_receiver(path.members, None, at);
        Ok((path.owner, receiver, path.measure))
    }

    pub(super) fn import_receiver(
        &mut self,
        scopes: &[Scope],
        d: usize,
        owner: usize,
        at: &Span,
    ) -> Result<Option<usize>, Error> {
        let members = Self::import_path(scopes, d, owner, at)?;
        Ok(self.unit_receiver(members, None, at))
    }

    pub(super) fn import_path(
        scopes: &[Scope],
        d: usize,
        mut owner: usize,
        at: &Span,
    ) -> Result<Vec<MemberId>, Error> {
        let mut path = Vec::new();
        while d != owner {
            if let Some((&label, _)) = scopes[d]
                .children
                .iter()
                .find(|&(_, &child)| child == owner)
            {
                path.push((d, label));
                break;
            }
            let parent = scopes[owner]
                .parent
                .ok_or_else(|| error(Code::InvalidImport, at, "Expected a static import."))?;
            let label = scopes[parent]
                .children
                .iter()
                .find_map(|(&label, &child)| (child == owner).then_some(label))
                .or_else(|| {
                    scopes[parent]
                        .alternatives
                        .iter()
                        .find_map(|(&label, versions)| (versions[0].1 == owner).then_some(label))
                })
                .ok_or_else(|| {
                    error(
                        Code::InvalidDataExtension,
                        at,
                        "The data declaration must be known before evaluation.",
                    )
                })?;
            path.push((parent, label));
            owner = parent;
        }
        path.reverse();
        Ok(path)
    }

    fn unit_receiver(
        &mut self,
        members: Vec<MemberId>,
        receiver: Option<usize>,
        at: &Span,
    ) -> Option<usize> {
        members.into_iter().fold(receiver, |receiver, member| {
            Some(if let Some(instance) = receiver {
                self.push(at, Form::Projection(member), vec![instance])
            } else {
                self.push(at, Form::Name(member), vec![])
            })
        })
    }

    // A constrained subtype need not add units. Follow it to the nearest
    // ancestor that owns a table, retaining the instance of that table.
    fn measure_qualifier(
        &self,
        scopes: &[Scope],
        owner: usize,
        part: &str,
        at: &Span,
    ) -> Result<Option<(usize, usize)>, Error> {
        if let Some(&m) = self.measures.names.get(&(owner, part.into())) {
            return Ok(Some((owner, m)));
        }
        let scope = &scopes[owner];
        let Some(&field) = scope.labels.get(part) else {
            return Ok(None);
        };
        let Some(DataValue::Definition {
            base: Some(base), ..
        }) = scope.spec.data.get(field).map(|data| &data.value)
        else {
            return Ok(None);
        };
        let path = Self::type_path(scopes, owner, Some(field), base, at, 0)?;
        if path.range || path.selection.is_some() {
            return Ok(None);
        }
        Ok(path.parents.iter().find_map(|&((source, label), _)| {
            let name = &scopes[source].spec.data[label].reference.name;
            self.measures
                .names
                .get(&(source, name.clone()))
                .map(|&m| (source, m))
        }))
    }

    fn unit_path(
        &self,
        scopes: &[Scope],
        d: usize,
        segments: &[&str],
        path: &str,
        at: &Span,
    ) -> Result<UnitPath, Error> {
        let mut owner = d;
        let mut members = Vec::new();
        let mut measure = None;
        let mut selection = None;
        for (i, &part) in segments.iter().enumerate() {
            if i + 1 == segments.len() {
                if let Some((table, m)) = self.measure_qualifier(scopes, owner, part, at)? {
                    members.extend(Self::import_path(scopes, owner, table, at)?);
                    owner = table;
                    if let Some((source, label)) = selection {
                        let source: &Scope = &scopes[source];
                        for &(_, v) in &source.alternatives[&label] {
                            if self.measure_qualifier(scopes, v, part, at)? != Some((v, m)) {
                                return Err(scopes[v].missing(source, part, at));
                            }
                        }
                    }
                    measure = Some(m);
                    break;
                }
            }
            if selection.is_some() {
                return Err(error(
                    Code::InvalidMeasure,
                    at,
                    format!("Expected a measure of the selected instance at '{part}'."),
                ));
            }
            let scope = &scopes[owner];
            let Some(&label) = scope.labels.get(part) else {
                return Err(error(
                    Code::UnknownUnit,
                    at,
                    format!("Unknown unit '{path}', unknown qualifier '{part}'"),
                ));
            };
            members.push((owner, label));
            if let Some(versions) = scope.alternatives.get(&label) {
                selection = Some((owner, label));
                owner = versions[0].1;
            } else {
                owner = *scope.children.get(&label).ok_or_else(|| {
                    error(
                        Code::UnknownUnit,
                        at,
                        format!("Unknown unit '{path}', unknown qualifier '{part}'"),
                    )
                })?;
            }
        }
        Ok(UnitPath {
            owner,
            members,
            measure,
        })
    }

    /// The full name of a ratio unit in the spec that reads it.
    pub(super) fn ratio_unit_path(
        scopes: &[Scope],
        d: usize,
        owner: usize,
        ty: &str,
        unit: &str,
        at: &Span,
    ) -> Result<String, Error> {
        let mut parts = Self::import_path(scopes, d, owner, at)?
            .into_iter()
            .map(|(scope, label)| {
                scopes[scope]
                    .labels
                    .iter()
                    .find_map(|(&alias, &id)| (id == label).then_some(alias))
                    .expect("BUG: a resolved ratio unit has an import path")
            })
            .collect::<Vec<_>>();
        parts.extend([ty, unit]);
        Ok(parts.join("."))
    }

    pub(super) fn ratio_factor(
        &self,
        scopes: &[Scope],
        d: usize,
        path: &str,
        at: &Span,
    ) -> Result<Option<Rational>, Error> {
        let builtin = builtin_ratio_factor(path);
        if self.measures.ratios.is_empty() {
            return Ok(builtin);
        }
        let mut segments = path.split('.').collect::<Vec<_>>();
        let name = segments.pop().expect("BUG: split has a final segment");
        let (owner, ty) = if let Some((&last, prefix)) = segments.split_last() {
            let parent = self.unit_path(scopes, d, prefix, path, at)?.owner;
            if self
                .measures
                .ratios
                .get(&parent)
                .is_some_and(|units| units.iter().any(|(t, _, _)| t == last))
            {
                (parent, Some(last))
            } else {
                let target = self.unit_path(scopes, d, &segments, path, at)?;
                if target.measure.is_some() {
                    return Ok(None);
                }
                (target.owner, None)
            }
        } else {
            (d, None)
        };
        let mut factor = builtin;
        let mut candidates = std::collections::BTreeSet::new();
        let mut amount = false;
        let sources = if segments.is_empty() {
            self.unit_sources(scopes, d)
        } else {
            vec![(owner, None)]
        };
        for (scope, export) in sources {
            let single = [(None, scope)];
            let parent = scopes[scope].parent.filter(|_| scope != d);
            let versions = parent
                .and_then(|owner| {
                    scopes[owner]
                        .alternatives
                        .values()
                        .find(|versions| versions[0].1 == scope)
                })
                .map_or(single.as_slice(), Vec::as_slice);
            let mut missing = None;
            let mut declared = false;
            for &(_, v) in versions {
                let mut found = false;
                amount |= ty.is_none() && export.is_none() && self.has_unit(v, name);
                for (t, unit, value) in self.measures.ratios.get(&v).into_iter().flatten() {
                    if unit == name
                        && export.is_none_or(|(_, wanted)| t == wanted)
                        && ty.is_none_or(|wanted| t == wanted)
                    {
                        candidates.insert(Self::ratio_unit_path(scopes, d, scope, t, unit, at)?);
                        if candidates.len() == 1 && factor.as_ref().is_some_and(|q| !same(q, value))
                        {
                            return Err(error(
                                Code::AmbiguousUnit,
                                at,
                                format!("the ratio unit {path} has multiple possible factors"),
                            ));
                        }
                        found = true;
                        declared = true;
                        factor = Some(value.clone());
                    }
                }
                if !found {
                    missing = Some(v);
                }
            }
            if let (true, Some(v), Some(owner)) = (declared, missing, parent) {
                return Err(scopes[v].missing(&scopes[owner], path, at));
            }
        }
        if candidates.len() > 1 {
            return Err(error(
                Code::AmbiguousUnit,
                at,
                format!(
                    "ambiguous unit {path}, use {}",
                    candidates.into_iter().collect::<Vec<_>>().join(" or ")
                ),
            ));
        }
        if amount && factor.is_some() {
            return Err(error(
                Code::AmbiguousUnit,
                at,
                format!("ambiguous amount or ratio unit {path}"),
            ));
        }
        Ok(factor)
    }

    // A reference to the receiving instance must not become an argument
    // of the application that constructs it. Keep foreign unit paths intact.
    pub(super) fn local_amount(
        &self,
        d: usize,
        alias: &str,
        value: &ParsedValue,
    ) -> Option<ParsedValue> {
        let ParsedValue::NumberWithUnit(n, path) = value else {
            return None;
        };
        let qualified = path
            .strip_prefix(alias)
            .and_then(|tail| tail.strip_prefix('.'));
        let relative = qualified.unwrap_or(path);
        let (measure, name) = match relative.split_once('.') {
            Some((measure, name)) => (
                Some(*self.measures.names.get(&(d, measure.to_owned()))?),
                name,
            ),
            None => (None, relative),
        };
        self.measures
            .tables
            .get(&d)?
            .iter()
            .any(|(key, unit)| {
                key == name
                    && measure.is_none_or(|m| m == unit.measure)
                    && (qualified.is_some() || !self.measures.constants.contains_key(&unit.size))
            })
            .then(|| ParsedValue::NumberWithUnit(n.clone(), relative.to_owned()))
    }

    // A dotted assignment also supplies the scope of its destination.
    // Resolve a bare unit there only when the writer has no such spelling.
    pub(super) fn binding_literal(
        &mut self,
        scopes: &[Scope],
        (d, l): MemberId,
        path: &Reference,
        value: &ParsedValue,
        at: &Span,
    ) -> Result<usize, Error> {
        if let ParsedValue::NumberWithUnit(n, unit) = value {
            if !path.segments.is_empty()
                && !unit.contains('.')
                && self.bare_unit(scopes, d, unit, at)?.is_none()
                && self.ratio_factor(scopes, d, unit, at)?.is_none()
            {
                let field = &scopes[d].spec.data[l];
                let alias = match &field.value {
                    DataValue::Definition {
                        base: Some(ParentType::List { inner }),
                        ..
                    } => inner.to_string(),
                    _ => field.reference.name.clone(),
                };
                let qualified = format!("{alias}.{}.{unit}", path.segments.join("."));
                return self.literal(
                    scopes,
                    d,
                    &ParsedValue::NumberWithUnit(n.clone(), qualified),
                    at,
                );
            }
        }
        self.literal(scopes, d, value, at)
    }

    pub(super) fn bind_local_amount(
        &mut self,
        scopes: &[Scope],
        site: MemberId,
        path: &Reference,
        literal: &ParsedValue,
        at: &Span,
    ) -> Result<bool, Error> {
        let (d, l) = site;
        let Some(&child) = scopes[d]
            .children
            .get(&l)
            .filter(|_| path.segments.is_empty())
        else {
            return Ok(false);
        };
        let ParsedValue::NumberWithUnit(n, spelling) = literal else {
            return Ok(false);
        };
        let alias = &scopes[d].spec.data[l].reference.name;
        if let Some(local) = self.local_amount(child, alias, literal) {
            let value = self.literal(scopes, child, &local, at)?;
            return self.bind_local_input(scopes, child, path, value, at);
        }
        if let Some(&field) = scopes[child].labels.get(path.name.as_str()) {
            if self.sizes_unit(scopes, (child, field), spelling, at)? {
                let number = self.literal(scopes, child, &ParsedValue::Number(n.clone()), at)?;
                let value = self.sized_amount(scopes, (child, field), spelling, number, at)?;
                return self.bind_local_input(scopes, child, path, value, at);
            }
        }
        if self.ratio_factor(scopes, d, spelling, at)?.is_some() {
            return Ok(false);
        }
        let Some((target, _)) = self.literal_path(scopes, d, spelling, at)? else {
            return Ok(false);
        };
        if target.members.first() != Some(&site) {
            return Ok(false);
        }
        let relative = spelling
            .strip_prefix(alias)
            .and_then(|tail| tail.strip_prefix('.'))
            .unwrap_or(spelling);
        let local = ParsedValue::NumberWithUnit(n.clone(), relative.to_owned());
        let value = self.literal(scopes, child, &local, at)?;
        self.bind_local_input(scopes, child, path, value, at)
    }

    /// The receiving instance owns this expression. Its declaration still
    /// provides the binding type and all constraints on the resulting value.
    pub(super) fn bind_local_input(
        &mut self,
        scopes: &[Scope],
        child: usize,
        path: &Reference,
        value: usize,
        at: &Span,
    ) -> Result<bool, Error> {
        let Some(&field) = scopes[child].labels.get(path.name.as_str()) else {
            return Ok(false);
        };
        if !matches!(
            scopes[child].spec.data.get(field).map(|d| &d.value),
            Some(DataValue::Definition { base, list: None, .. })
                if !matches!(base, Some(ParentType::List { .. }))
        ) {
            return Ok(false);
        }
        let key = (child, field);
        if self.bindings.contains_key(&key) || self.local_amounts.contains_key(&key) {
            return Err(error(
                Code::DuplicateBinding,
                at,
                format!("duplicate binding for {}", path.name),
            ));
        }
        self.local_amounts.insert(key, LocalAmount::Fixed(value));
        Ok(true)
    }

    /// Whether the type of a field sizes this unit with data of its instance.
    /// A value bound to the field is taken in that unit as it is written.
    fn sizes_unit(
        &self,
        scopes: &[Scope],
        key: MemberId,
        name: &str,
        at: &Span,
    ) -> Result<bool, Error> {
        let table = self.amount_table(scopes, key, at)?;
        Ok(table.is_some_and(|(owner, measure)| {
            self.dynamic_units(owner, measure)
                .iter()
                .any(|(unit, _)| unit == name)
        }))
    }

    /// An amount in a unit of the type of a field, sized in its instance.
    fn sized_amount(
        &mut self,
        scopes: &[Scope],
        key: MemberId,
        name: &str,
        number: usize,
        at: &Span,
    ) -> Result<usize, Error> {
        let row = key.0;
        let unit = match self.amount_table(scopes, key, at)? {
            Some((owner, measure)) if owner != row => {
                let receiver = self.import_receiver(scopes, row, owner, at)?;
                let unit = self.resolve_unit(scopes, owner, receiver, Some(measure), name, at)?;
                // The author did not write this qualifier.
                self.measures.qualified_uses.remove(&unit);
                unit
            }
            _ => self.literal_unit(scopes, row, None, name, at)?,
        };
        let value = self.push(at, Form::Primitive(Op::Mul), vec![number, unit]);
        self.amount_format(scopes, row, value, name, unit);
        Ok(value)
    }

    /// The arguments for an amount that a row writes in a unit of the field's
    /// type, with a bare name.
    pub(super) fn written_row_amount(
        &mut self,
        scopes: &[Scope],
        row: usize,
        path: &Reference,
        value: &ParsedValue,
        at: &Span,
    ) -> Result<Option<Vec<(usize, usize)>>, Error> {
        let Some(mut args) = self.row_default_amount(scopes, row, path, value, at)? else {
            return Ok(None);
        };
        if !path.segments.is_empty() {
            args.push(self.seal_row_path(scopes, row, path, at));
        }
        Ok(Some(args))
    }

    pub(super) fn row_default_amount(
        &mut self,
        scopes: &[Scope],
        row: usize,
        path: &Reference,
        value: &ParsedValue,
        at: &Span,
    ) -> Result<Option<Vec<(usize, usize)>>, Error> {
        let ParsedValue::NumberWithUnit(n, name) = value else {
            return Ok(None);
        };
        let Some(key) = Self::row_field_key(scopes, row, path) else {
            return Ok(None);
        };
        if !self.sizes_unit(scopes, key, name, at)? {
            return Ok(None);
        }
        let number = self.literal(scopes, row, &ParsedValue::Number(n.clone()), at)?;
        let ports = self.amount_ports(scopes, key, name, at)?;
        let yes = self.push(at, Form::Boolean(true), vec![]);
        let mut args = Vec::new();
        for (port, value) in [(ports.marker, yes), (ports.coefficient, number)] {
            args.push((
                self.row_amount_label(scopes, row, (key.0, port), at)?,
                value,
            ));
        }
        Ok(Some(args))
    }

    /// The field that a path of a row leads to, through its imports.
    pub(super) fn row_field_key(
        scopes: &[Scope],
        row: usize,
        path: &Reference,
    ) -> Option<MemberId> {
        let mut owner = row;
        for part in &path.segments {
            let scope = &scopes[owner];
            owner = *scope.children.get(scope.labels.get(part.as_str())?)?;
        }
        Some((owner, *scopes[owner].labels.get(path.name.as_str())?))
    }

    // One pair of ports per field and unit, independent of the number of rows.
    // The presence bit keeps an omitted amount distinct from a written zero.
    pub(super) fn row_amount(
        &mut self,
        scopes: &[Scope],
        key: MemberId,
        application: usize,
        local: &ParsedValue,
        at: &Span,
    ) -> Result<[(usize, usize); 2], Error> {
        let (row, field) = key;
        let ParsedValue::NumberWithUnit(n, name) = local else {
            unreachable!("BUG: local amount has a unit")
        };
        let magnitude = self.literal(scopes, row, &ParsedValue::Number(n.clone()), at)?;
        let ports = self.amount_ports(scopes, key, name, at)?;
        self.written_units
            .insert((row, application, field), ports.value);
        let yes = self.push(at, Form::Boolean(true), vec![]);
        Ok([(ports.marker, yes), (ports.coefficient, magnitude)])
    }

    // A nested amount is sized by the receiving import. Its coefficient
    // and presence travel from the row application to that import together.
    pub(super) fn row_amount_label(
        &mut self,
        scopes: &[Scope],
        row: usize,
        key @ (owner, label): MemberId,
        at: &Span,
    ) -> Result<usize, Error> {
        if row == owner {
            return Ok(label);
        }
        if let Some(&port) = self.row_amount_labels.get(&key) {
            return Ok(port);
        }
        let route = Self::import_path(scopes, row, owner, at)?;
        let (&last, prefix) = route
            .split_last()
            .expect("BUG: nested amount has an import");
        let port = self.change_label(scopes, &[row]);
        let input = &self.nodes[self.roots[&key]];
        let (ty, name) = match input.form {
            Form::Given(_, Some(Elem::Boolean)) => (Elem::Boolean, "bound"),
            Form::Given(_, Some(Elem::Number)) => (Elem::Number, "override"),
            _ => unreachable!("BUG: an amount has a presence bit and a coefficient"),
        };
        let root = self.push(at, Form::Given((row, port), Some(ty)), input.parts.clone());
        self.member(row, port, format!("#{name}{port}"), root);
        let mut arg = self.push(at, Form::Name((row, port)), vec![]);
        for &site in prefix {
            let child = scopes[site.0].children[&site.1];
            arg = self.port(&scopes[child], child, site, arg, at);
        }
        self.bindings.insert(key, arg);
        self.forwards.entry(last).or_default().push((label, arg));
        self.row_amount_labels.insert(key, port);
        Ok(port)
    }

    /// The amount that a row application passes to a field of the row or of one
    /// of its imports, by the labels of the row.
    pub(super) fn row_rebound_amount(
        &mut self,
        scopes: &[Scope],
        row: usize,
        path: &Reference,
        source: usize,
        at: &Span,
    ) -> Result<Vec<(usize, usize)>, Error> {
        let Some((owner, field)) = Self::row_field_key(scopes, row, path) else {
            return Ok(vec![]);
        };
        self.rebound_amount(scopes, (owner, field), source, at)?
            .into_iter()
            .map(|(port, value)| {
                let port = self.row_amount_label(scopes, row, (owner, port), at)?;
                Ok((port, value))
            })
            .collect()
    }

    fn amount_ports(
        &mut self,
        scopes: &[Scope],
        key: MemberId,
        name: &str,
        at: &Span,
    ) -> Result<RowAmount, Error> {
        let row = key.0;
        let existing = match self.local_amounts.get(&key) {
            Some(LocalAmount::Rows(units)) => units.get(name).copied(),
            Some(LocalAmount::Fixed(_)) => {
                return Err(error(
                    Code::DuplicateBinding,
                    at,
                    "a bound field cannot be assigned by a row",
                ))
            }
            None => None,
        };
        let ports = if let Some(ports) = existing {
            ports
        } else {
            let marker = self.change_label(scopes, &[row]);
            let no = self.push(at, Form::Boolean(false), vec![]);
            let flag = self.push(
                at,
                Form::Given((row, marker), Some(Elem::Boolean)),
                vec![no],
            );
            self.member(row, marker, format!("#bound{marker}"), flag);
            let active = self.push(at, Form::Name((row, marker)), vec![]);
            let coefficient = self.change_label(scopes, &[row]);
            let input = self.push(
                at,
                Form::Given((row, coefficient), Some(Elem::Number)),
                vec![],
            );
            self.member(row, coefficient, format!("#override{coefficient}"), input);
            let number = self.push(at, Form::Name((row, coefficient)), vec![]);
            // The type of the field sizes the unit, also in an import.
            let value = self.sized_amount(scopes, key, name, number, at)?;
            let ports = RowAmount {
                marker,
                coefficient,
                active,
                value,
            };
            let LocalAmount::Rows(units) = self
                .local_amounts
                .entry(key)
                .or_insert_with(|| LocalAmount::Rows(BTreeMap::new()))
            else {
                unreachable!("BUG: fixed binding excluded before creating row ports")
            };
            units.insert(name.to_owned(), ports);
            ports
        };
        Ok(ports)
    }

    // Bindings of a used spec pass the number and the unit as written beside
    // the value. Build the ports of a binding that supplies another one first.
    pub(super) fn rebind_amounts(&mut self, scopes: &[Scope]) -> Result<(), Error> {
        let applications = self.application_arguments();
        let keys = self.amount_bindings.iter().copied().collect::<Vec<_>>();
        let mut routes = BTreeMap::<_, Vec<_>>::new();
        for key in &keys {
            for &(app, arg) in applications.get(key).into_iter().flatten() {
                let bound = self.bindings.get(key) == Some(&arg);
                let (imports, arg) = self.imported_argument(scopes, &applications, app, arg);
                routes.entry(*key).or_default().push((imports, arg, bound));
            }
        }
        let dependencies = keys
            .iter()
            .map(|key| {
                routes
                    .get(key)
                    .into_iter()
                    .flatten()
                    .filter_map(|&(_, arg, _)| match self.nodes[arg].form {
                        Form::Name(m) | Form::Projection(m) => keys.binary_search(&m).ok(),
                        _ => None,
                    })
                    .collect()
            })
            .collect();
        let ordered = super::evidence::dependency_order(dependencies, 0..keys.len(), |i| {
            self.nodes[self.bindings[&keys[i]]].at.clone()
        })?;
        for i in ordered {
            let key = keys[i];
            for (imports, arg, bound) in routes.remove(&key).into_iter().flatten() {
                if let Form::Name((d, l)) | Form::Projection((d, l)) = self.nodes[arg].form {
                    if !bound && l < scopes[d].spec.data.len() {
                        continue;
                    }
                }
                let at = self.nodes[arg].at.clone();
                for (port, value) in self.rebound_amount(scopes, key, arg, &at)? {
                    self.pass_amount(scopes, &imports, port, value, &at);
                }
            }
        }
        self.copied_amounts(scopes)
    }

    // Pass a port through each import on its way to the receiver.
    fn pass_amount(
        &mut self,
        scopes: &[Scope],
        imports: &[usize],
        port: usize,
        mut value: usize,
        at: &Span,
    ) {
        for (i, &app) in imports.iter().enumerate() {
            let Form::Application(owner, ..) = self.nodes[app].form else {
                unreachable!("BUG: a binding requires an application")
            };
            let last = i + 1 == imports.len();
            let port = if last {
                port
            } else {
                let label = self.change_label(scopes, &[owner]);
                let root = self.push(at, Form::Argument((owner, label)), vec![]);
                self.member(owner, label, format!("#argument{label}"), root);
                self.bindings.insert((owner, label), value);
                label
            };
            self.arguments.push(((owner, port), value));
            let node = &mut self.nodes[app];
            let Form::Application(_, _, labels) = &mut node.form else {
                unreachable!("BUG: a binding requires an application")
            };
            labels.push(port);
            node.parts.push(value);
            if !last {
                value = self.push(at, Form::Name((owner, port)), vec![]);
            }
        }
    }

    // Rule bodies become available after all applications have been lowered.
    // A rule that copies a value, also in a branch, copies the number and the
    // unit as written. A calculated value is a quantity.
    fn copied_amounts(&mut self, scopes: &[Scope]) -> Result<(), Error> {
        while let Some(copy) = self.amount_copies.pop() {
            let key = copy.member;
            let at = self.nodes[self.roots[&key]].at.clone();
            let mut flags = Vec::new();
            let mut numbers = Vec::new();
            let mut written = false;
            // The number of a branch in another unit is not read.
            let other = (
                self.push(&at, Form::Boolean(false), vec![]),
                self.push(&at, Form::Number(from_i64(0)), vec![]),
            );
            let (guards, values) = self.copied_values(scopes, key);
            for (i, &value) in values.iter().enumerate() {
                if i > 0 {
                    flags.push(guards[i - 1]);
                    numbers.push(guards[i - 1]);
                }
                let amount = match self.nodes[value].form {
                    Form::Name(member) | Form::Projection(member)
                        if member.1 < scopes[member.0].labels.len() =>
                    {
                        let ports = self.amount_source(scopes, member, &copy.unit, &at)?;
                        Some(self.read_amount(scopes, value, member, ports, &at))
                    }
                    _ => self
                        .written_amount(value)
                        .filter(|(_, unit)| {
                            unit.measure == copy.unit.1.measure && unit.label == copy.unit.1.label
                        })
                        .map(|(number, _)| (self.push(&at, Form::Boolean(true), vec![]), number)),
                };
                written |= amount.is_some();
                let (flag, number) = amount.unwrap_or(other);
                flags.push(flag);
                numbers.push(number);
            }
            if !written {
                continue;
            }
            self.nodes[copy.flag].form = Form::Choose;
            self.nodes[copy.flag].parts = flags;
            self.nodes[copy.number].form = Form::Choose;
            self.nodes[copy.number].parts = numbers;
        }
        for (source, key, at) in std::mem::take(&mut self.amount_checks) {
            self.check_copied_units(scopes, source, key, &at)?;
        }
        Ok(())
    }

    /// The values that a member can copy, with the conditions between them.
    fn copied_values(&self, scopes: &[Scope], (d, l): MemberId) -> (Vec<usize>, Vec<usize>) {
        let mut current = match self.local_amounts.get(&(d, l)) {
            Some(LocalAmount::Fixed(value)) => *value,
            _ if l < scopes[d].spec.data.len() => return (vec![], vec![]),
            _ => self.roots[&(d, l)],
        };
        let mut guards = Vec::new();
        let mut values = Vec::new();
        while matches!(self.nodes[current].form, Form::Choose) {
            let parts = &self.nodes[current].parts;
            for pair in parts[1..].rchunks_exact(2) {
                guards.push(pair[0]);
                values.push(pair[1]);
            }
            current = parts[0];
        }
        values.push(current);
        values.reverse();
        guards.reverse();
        (guards, values)
    }

    /// The number and the unit of a literal amount.
    fn written_amount(&self, value: usize) -> Option<(usize, Unit)> {
        let node = &self.nodes[value];
        if !matches!(node.form, Form::Primitive(Op::Mul)) || !self.formats.contains_key(&value) {
            return None;
        }
        let Form::NamedUnit(unit) = self.nodes[node.parts[1]].form else {
            return None;
        };
        Some((node.parts[0], unit))
    }

    /// A bound of 0 is 0 in every unit of its measure. Written in a unit that
    /// data sizes, it takes a constant unit and does not read that data.
    pub(super) fn constant_zero(
        &mut self,
        scopes: &[Scope],
        owner: usize,
        value: usize,
        at: &Span,
    ) -> Option<usize> {
        let (number, unit) = self.written_amount(value)?;
        if !matches!(&self.nodes[number].form, Form::Number(n) if same(n, &from_i64(0)))
            || !matches!(self.display_size(unit), display::Size::Instance(..))
        {
            return None;
        }
        let (name, constant) = self.measures.tables.get(&owner)?.iter().find(|(name, u)| {
            u.measure == unit.measure
                && !name.starts_with(crate::runtime::BASIS_PREFIX)
                && matches!(self.display_size(*u), display::Size::Fixed(_))
        })?;
        let (name, constant) = (name.clone(), *constant);
        let receiver = self.nodes[self.nodes[value].parts[1]].parts[0];
        let named = self.push(at, Form::NamedUnit(constant), vec![receiver]);
        let zero = self.push(at, Form::Primitive(Op::Mul), vec![number, named]);
        self.amount_format(scopes, owner, zero, &name, named);
        Some(zero)
    }

    /// Report a unit that a copied value can have and the receiver lacks.
    fn check_copied_units(
        &mut self,
        scopes: &[Scope],
        source: MemberId,
        key: MemberId,
        at: &Span,
    ) -> Result<(), Error> {
        let Some((receiver, measure)) = self.amount_table(scopes, key, at)? else {
            return Ok(());
        };
        let mut pending = vec![source];
        let mut seen = BTreeSet::new();
        while let Some(member) = pending.pop() {
            if !seen.insert(member) {
                continue;
            }
            let mut units = Vec::new();
            if let Some((holder, m)) = self.amount_table(scopes, member, at)? {
                if m == measure {
                    units = self.dynamic_units(holder, measure);
                }
            } else {
                for value in self.copied_values(scopes, member).1 {
                    match self.nodes[value].form {
                        Form::Name(m) | Form::Projection(m) if m.1 < scopes[m.0].labels.len() => {
                            pending.push(m)
                        }
                        _ => {
                            let Some((_, unit)) = self.written_amount(value) else {
                                continue;
                            };
                            let own = self.measures.tables.values().flatten();
                            let name = own
                                .filter(|(_, u)| u.size == unit.size)
                                .map(|(name, _)| name.clone())
                                .next();
                            if matches!(self.display_size(unit), display::Size::Instance(..)) {
                                units.extend(name.map(|name| (name, unit)));
                            }
                        }
                    }
                }
            }
            let names = &self.measures.tables[&receiver];
            let missing = units.iter().find(|(_, unit)| {
                unit.measure == measure
                    && !names
                        .iter()
                        .any(|(_, u)| u.measure == measure && u.label == unit.label)
            });
            if let Some((unit, _)) = missing {
                let (d, l) = source;
                let scope = &scopes[d];
                let name = scope
                    .labels
                    .iter()
                    .find_map(|(&name, &label)| (label == l).then_some(name))
                    .expect("BUG: a bound member has a name");
                // A cycle through this binding is the first thing to report.
                self.unit_errors.push(error(Code::InvalidUnit,
                    at,
                    format!(
                        "unit `{unit}` of {name} is not a unit of {}: a value is taken in the unit it is written in",
                        scopes[key.0].spec.data[key.1].reference.name
                    ),
                ));
                return Ok(());
            }
        }
        Ok(())
    }

    /// The value that a binding passes through imports, and the applications on
    /// its way from the outermost import to the receiver.
    fn imported_argument(
        &self,
        scopes: &[Scope],
        applications: &BTreeMap<MemberId, Vec<(usize, usize)>>,
        app: usize,
        mut arg: usize,
    ) -> (Vec<usize>, usize) {
        let mut imports = vec![app];
        while let Form::Name(port) = self.nodes[arg].form {
            if port.1 < 2 * scopes[port.0].labels.len()
                || !matches!(self.nodes[self.roots[&port]].form, Form::Argument(_))
            {
                break;
            }
            let Some(&[(app, source)]) = applications.get(&port).map(Vec::as_slice) else {
                break;
            };
            imports.push(app);
            arg = source;
        }
        imports.reverse();
        (imports, arg)
    }

    /// The scope and the measure of the unit table that a field's type uses.
    pub(super) fn amount_table(
        &self,
        scopes: &[Scope],
        (d, l): MemberId,
        at: &Span,
    ) -> Result<Option<(usize, usize)>, Error> {
        let Some(data) = scopes[d].spec.data.get(l) else {
            return Ok(None);
        };
        if !matches!(
            &data.value,
            DataValue::Definition { base: Some(base), list: None, .. }
                if !matches!(base, ParentType::List { .. })
        ) {
            return Ok(None);
        }
        self.measure_qualifier(scopes, d, &data.reference.name, at)
    }

    pub(super) fn dynamic_units(&self, owner: usize, measure: usize) -> Vec<(String, Unit)> {
        self.measures.tables[&owner]
            .iter()
            .filter(|(_, u)| {
                u.measure == measure && matches!(self.display_size(*u), display::Size::Instance(..))
            })
            .cloned()
            .collect()
    }

    // Carry the coefficient before unit normalization through the same
    // application as the ordinary argument. The normal argument still
    // checks the declared type and handles values without a named unit.
    pub(super) fn rebound_amount(
        &mut self,
        scopes: &[Scope],
        key: MemberId,
        arg: usize,
        at: &Span,
    ) -> Result<Vec<(usize, usize)>, Error> {
        let Some((receiver, measure)) = self.amount_table(scopes, key, at)? else {
            return Ok(vec![]);
        };
        let source = match self.nodes[arg].form {
            Form::Name(m) | Form::Projection(m) if m.1 < scopes[m.0].labels.len() => m,
            _ => {
                let Some((number, unit)) = self.written_amount(arg).filter(|(_, unit)| {
                    unit.measure == measure
                        && matches!(self.display_size(*unit), display::Size::Instance(..))
                }) else {
                    return Ok(vec![]);
                };
                let own = self.dynamic_units(receiver, measure);
                let Some((name, _)) = own.iter().find(|(_, u)| u.label == unit.label) else {
                    return Ok(vec![]);
                };
                let ports = self.amount_ports(scopes, key, name, at)?;
                let yes = self.push(at, Form::Boolean(true), vec![]);
                return Ok(vec![(ports.marker, yes), (ports.coefficient, number)]);
            }
        };
        if source.1 < scopes[source.0].spec.data.len()
            && self
                .amount_table(scopes, source, at)?
                .is_none_or(|(_, m)| m != measure)
        {
            return Ok(vec![]);
        }
        self.amount_checks.push((source, key, at.clone()));
        let mut args = Vec::new();
        for unit in self.dynamic_units(receiver, measure) {
            let source_ports = self.amount_source(scopes, source, &unit, at)?;
            let (flag, number) = self.read_amount(scopes, arg, source, source_ports, at);
            let ports = self.amount_ports(scopes, key, &unit.0, at)?;
            args.extend([(ports.marker, flag), (ports.coefficient, number)]);
        }
        Ok(args)
    }

    /// Read the amount of a member through the same receiver as its value.
    fn read_amount(
        &mut self,
        scopes: &[Scope],
        value: usize,
        (d, l): MemberId,
        (flag, number): (usize, usize),
        at: &Span,
    ) -> (usize, usize) {
        let [mut flag, number] = [flag, number].map(|label| {
            if matches!(self.nodes[value].form, Form::Name(_)) {
                self.push(at, Form::Name((d, label)), vec![])
            } else {
                let parts = self.nodes[value].parts.clone();
                self.push(at, Form::Projection((d, label)), parts)
            }
        });
        let constrained = scopes[d].spec.data.get(l).is_some_and(|data| {
            matches!(&data.value, DataValue::Definition { constraints, .. }
            if constraints.iter().flatten().any(|c| !matches!(
                c.command,
                TypeConstraintCommand::Help
                    | TypeConstraintCommand::Unit
                    | TypeConstraintCommand::Default | TypeConstraintCommand::Add
                    | TypeConstraintCommand::Suggest
                    | TypeConstraintCommand::Trait
            )))
        });
        // A constraint on the source must succeed in that instance, even
        // though its unit is sized again at the receiver.
        if constrained && scopes[d].open_fields.is_none() {
            let checked = self.push(at, Form::Required, vec![value]);
            let no = self.push(at, Form::Boolean(false), vec![]);
            flag = self.push(at, Form::Choose, vec![no, flag, checked]);
        }
        (flag, number)
    }

    /// The members that tell whether a value is written in a unit, and its number.
    fn amount_source(
        &mut self,
        scopes: &[Scope],
        source: MemberId,
        (name, unit): &(String, Unit),
        at: &Span,
    ) -> Result<(usize, usize), Error> {
        let (d, field) = source;
        let inherited = match self.local_amounts.get(&source) {
            Some(LocalAmount::Rows(existing)) => existing.get(name).copied(),
            _ => None,
        };
        let storage = scopes[d].open_fields.is_some();
        if let Some(ports) = inherited.filter(|_| !storage) {
            return Ok((ports.marker, ports.coefficient));
        }
        let id = (d, field, unit.measure, unit.label);
        if let Some(&ports) = self.amount_sources.get(&id) {
            return Ok(ports);
        }
        let number = self.change_label(scopes, &[d]);
        let data = scopes[d].spec.data.get(field);
        let input = data.filter(|_| {
            inherited.is_some()
                || (!self.bindings.contains_key(&source)
                    && !self.local_amounts.contains_key(&source))
        });
        let ports = if let Some(data) = input {
            let mut fallback = vec![];
            if let Some((owner, ParsedValue::NumberWithUnit(n, spelling), site)) =
                inherited_fallback(scopes, d, data)?
            {
                if spelling == name
                    || (owner != d && spelling.rsplit('.').next() == name.rsplit('.').next())
                {
                    fallback.push(self.literal(
                        scopes,
                        d,
                        &ParsedValue::Number(n.clone()),
                        &site,
                    )?);
                }
            }
            let active = if let Some(ports) = inherited {
                fallback = vec![self.push(at, Form::Name((d, ports.coefficient)), vec![])];
                ports.active
            } else {
                self.push(at, Form::Boolean(!fallback.is_empty()), vec![])
            };
            let value = self.push(at, Form::Given((d, number), Some(Elem::Number)), fallback);
            self.member(d, number, format!("#override{number}"), value);
            let flag = self.change_label(scopes, &[d]);
            let value = self.push(
                at,
                Form::Given((d, flag), Some(Elem::Boolean)),
                vec![active],
            );
            self.member(
                d,
                flag,
                format!("#amount.{field}.{}.{}.{number}", unit.measure, unit.label),
                value,
            );
            (flag, number)
        } else {
            // Its rule or its binding is not lowered yet.
            let value = self.push(at, Form::Number(from_i64(0)), vec![]);
            self.member(d, number, format!("#quantity{number}"), value);
            let flag = self.change_label(scopes, &[d]);
            let written = self.push(at, Form::Boolean(false), vec![]);
            self.member(d, flag, format!("#quantity{flag}"), written);
            self.amount_copies.push(AmountCopy {
                member: source,
                unit: (name.clone(), *unit),
                flag: written,
                number: value,
            });
            (flag, number)
        };
        self.amount_sources.insert(id, ports);
        Ok(ports)
    }

    pub(super) fn amount_input(&mut self, key: MemberId, raw: usize, at: &Span) -> usize {
        match self.local_amounts.get(&key) {
            None => raw,
            Some(LocalAmount::Fixed(value)) => {
                // Keep the declaration for the binding type check. The fixed
                // expression becomes the member after validation.
                self.arguments.push((key, *value));
                *value
            }
            Some(LocalAmount::Rows(units)) => {
                let mut parts = vec![raw];
                for unit in units.values() {
                    parts.extend([unit.active, unit.value]);
                }
                self.push(at, Form::Choose, parts)
            }
        }
    }

    // An alias selects a scope. A measure qualifier selects its particular
    // table. Only the former exposes the units of nested imports.
    fn scoped_unit_path(
        &self,
        scopes: &[Scope],
        d: usize,
        segments: &[&str],
        path: &str,
        at: &Span,
    ) -> Result<UnitPath, Error> {
        let mut target = self.unit_path(scopes, d, segments, path, at)?;
        let name = path
            .rsplit('.')
            .next()
            .expect("BUG: split has a final segment");
        if target.measure.is_none()
            && !self.has_unit(target.owner, name)
            && !target
                .members
                .iter()
                .any(|&(owner, label)| scopes[owner].alternatives.contains_key(&label))
        {
            if let Some((owner, _)) = self.bare_unit(scopes, target.owner, name, at)? {
                target
                    .members
                    .extend(Self::import_path(scopes, target.owner, owner, at)?);
                target.owner = owner;
            }
        }
        Ok(target)
    }

    pub(super) fn names_unit(&self, scopes: &[Scope], d: usize, path: &str, at: &Span) -> bool {
        matches!(self.literal_path(scopes, d, path, at), Ok(Some(_)))
    }

    fn literal_path<'a>(
        &self,
        scopes: &[Scope],
        d: usize,
        path: &'a str,
        at: &Span,
    ) -> Result<Option<(UnitPath, &'a str)>, Error> {
        if let Some(target) = self.fixed_row_unit(scopes, d, path, at)? {
            return Ok(Some(target));
        }
        self.named_unit(scopes, d, path, at)
    }

    pub(super) fn named_unit<'a>(
        &self,
        scopes: &[Scope],
        d: usize,
        path: &'a str,
        at: &Span,
    ) -> Result<Option<(UnitPath, &'a str)>, Error> {
        let mut segments = path.split('.').collect::<Vec<_>>();
        let name = segments.pop().expect("BUG: split has a final segment");
        let target = if segments.is_empty() {
            let Some((owner, _)) = self.bare_unit(scopes, d, name, at)? else {
                return Ok(None);
            };
            UnitPath {
                owner,
                members: Self::import_path(scopes, d, owner, at)?,
                measure: None,
            }
        } else {
            self.scoped_unit_path(scopes, d, &segments, path, at)?
        };
        Ok(Some((target, name)))
    }

    pub(super) fn literal_unit(
        &mut self,
        scopes: &[Scope],
        d: usize,
        receiver: Option<usize>,
        path: &str,
        at: &Span,
    ) -> Result<usize, Error> {
        let Some((target, name)) = self.literal_path(scopes, d, path, at)? else {
            return self
                .calendar_unit(d, path, at)
                .ok_or_else(|| error(Code::UnknownUnit, at, format!("Unknown unit '{path}'")));
        };
        let receiver = self.unit_receiver(target.members, receiver, at);
        self.resolve_unit(scopes, target.owner, receiver, target.measure, name, at)
    }

    fn suggested_unit(
        &self,
        scopes: &[Scope],
        d: usize,
        path: &str,
        at: &Span,
    ) -> Result<Elem, Error> {
        if self.ratio_factor(scopes, d, path, at)?.is_some() {
            return Ok(Elem::Measure(Meas::Ratio));
        }
        if let Some((target, name)) = self.literal_path(scopes, d, path, at)? {
            let unit = self.lookup_unit(
                scopes,
                target.owner,
                target.members.last().copied(),
                target.measure,
                name,
                at,
            )?;
            return Ok(self.measures.element(unit.measure));
        }
        match Self::calendar_scale(path) {
            Some((true, _)) => self.measures.month.map(dimension).ok_or_else(|| {
                error(
                    Code::InvalidSuggestion,
                    at,
                    "calendar unit in a non-calendar suggestion",
                )
            }),
            Some((false, _)) => Ok(super::dates::duration()),
            None => Err(error(
                Code::UnknownUnit,
                at,
                format!("Unknown unit '{path}'"),
            )),
        }
    }

    fn unit_hint(&self, scopes: &[Scope], path: &TypePath) -> Option<String> {
        let measure = &scopes[path.owner].spec.data[path.member?].reference.name;
        let id = self.measures.names.get(&(path.owner, measure.clone()))?;
        let units = self
            .measures
            .tables
            .get(&path.owner)?
            .iter()
            .filter(|(name, unit)| !name.starts_with('#') && unit.measure == *id)
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>();
        (!units.is_empty()).then(|| format!("Valid '{measure}' units are {}.", units.join(", ")))
    }

    // Suggestions have no expression or receiver in the emitted program.
    fn check_suggestion(
        &self,
        scopes: &[Scope],
        field: MemberId,
        path: &TypePath,
        ty: &Elem,
        value: &ParsedValue,
        at: &Span,
    ) -> Result<(), Error> {
        use super::evidence::{input_mismatch, temporal_type};
        use crate::runtime::Temporal;
        let temporal = temporal_type(
            ty,
            self.times.contains(&field),
            self.durations.contains(&field),
        );
        let endpoint;
        let (expected, values) = match (ty, value) {
            (Elem::Range(kind), ParsedValue::Range(lo, hi)) => {
                if let (ParsedValue::Time(a), ParsedValue::Time(b)) = (lo.as_ref(), hi.as_ref()) {
                    super::evidence::check_time_offsets(
                        at,
                        a.timezone.as_ref(),
                        b.timezone.as_ref(),
                    )?;
                }
                endpoint = crate::runtime::plan::types::range_elem(kind);
                (&endpoint, [Some(lo.as_ref()), Some(hi.as_ref())])
            }
            (Elem::Range(_), _) => {
                return Err(error(
                    Code::InvalidSuggestion,
                    at,
                    input_mismatch("suggestion", ty, temporal),
                ))
            }
            (_, ParsedValue::Range(..)) => {
                let message = if self.measures.is_calendar(ty) {
                    "a calendar amount cannot have a range suggestion"
                } else {
                    "a scalar input cannot have a range suggestion"
                };
                return Err(error(Code::InvalidSuggestion, at, message));
            }
            _ => (ty, [Some(value), None]),
        };
        for literal in values.into_iter().flatten() {
            let valid = match literal {
                ParsedValue::Number(_) => matches!(expected, Elem::Number),
                ParsedValue::Boolean(_) => matches!(expected, Elem::Boolean),
                ParsedValue::Text(_) => matches!(expected, Elem::Text),
                ParsedValue::Time(_) => temporal == Temporal::Time,
                ParsedValue::Date(t) => {
                    crate::compiler::resolve::instant(t, at)?;
                    temporal == Temporal::Date
                }
                ParsedValue::NumberWithUnit(_, name) => {
                    let supplied = self.suggested_unit(scopes, field.0, name, at)?;
                    if self.measures.is_calendar(&supplied) && !self.measures.is_calendar(expected)
                    {
                        let mut message = format!(
                            "Unit '{name}' is for calendar data. {}",
                            input_mismatch("suggestion", ty, temporal)
                        );
                        if matches!(ty, Elem::Text) {
                            message.push_str(" Use double quotes for a text suggestion.");
                        } else if temporal == Temporal::Plain {
                            if let Some(hint) = self.unit_hint(scopes, path) {
                                message.push(' ');
                                message.push_str(&hint);
                            }
                        }
                        return Err(error(Code::InvalidSuggestion, at, message));
                    }
                    temporal == Temporal::Plain
                        && crate::runtime::ir::syntax::same_elem(&supplied, expected)
                }
                ParsedValue::Range(..) => false,
            };
            if !valid {
                return Err(error(
                    Code::InvalidSuggestion,
                    at,
                    input_mismatch("suggestion", ty, temporal),
                ));
            }
        }
        Ok(())
    }

    fn qualified_unit(
        &self,
        scopes: &[Scope],
        d: usize,
        scope: usize,
        measure: usize,
        name: &str,
        at: &Span,
    ) -> Result<String, Error> {
        let mut parts = Self::import_path(scopes, d, scope, at)?
            .into_iter()
            .map(|(parent, label)| {
                scopes[parent]
                    .labels
                    .iter()
                    .find_map(|(&alias, &l)| (l == label).then_some(alias))
                    .expect("BUG: an imported scope has a name")
            })
            .collect::<Vec<_>>();
        parts.push(
            self.measures
                .names
                .iter()
                .find_map(|((s, t), &m)| (*s == scope && m == measure).then_some(t.as_str()))
                .expect("BUG: an authored unit has a named measure"),
        );
        parts.push(name);
        Ok(parts.join("."))
    }

    pub(super) fn bare_unit(
        &self,
        scopes: &[Scope],
        d: usize,
        name: &str,
        at: &Span,
    ) -> Result<Option<(usize, Unit)>, Error> {
        self.bare_unit_matching(scopes, d, name, at, |a, b| {
            let sizes = &self.measures.constants;
            if let (Some(a), Some(b)) = (sizes.get(&a), sizes.get(&b)) {
                return same(a, b);
            }
            let products = &self.measures.display_products;
            matches!((products.get(&a),products.get(&b)),(Some(a),Some(b)) if a.same_static_size(b))
        })
    }

    pub(super) fn display_unit_name(
        &self,
        scopes: &[Scope],
        d: usize,
        owner: usize,
        unit: Unit,
        bare: &str,
        at: &Span,
    ) -> String {
        // A built-in year is a multiple of the implicit month row.
        // Neither spelling belongs to an authored measure in this scope.
        if self.measures.month == Some(unit.measure)
            && !self
                .measures
                .names
                .iter()
                .any(|((scope, _), &measure)| *scope == owner && measure == unit.measure)
        {
            return bare.to_owned();
        }
        // Preserve the chosen instance when several aliases offer the same unit.
        let candidate = self.bare_unit_matching(scopes, d, bare, at, |_, _| false);
        if let Ok(Some((source, resolved))) = candidate {
            let same_owner = source == owner;
            if same_owner && resolved.measure == unit.measure && resolved.label == unit.label {
                return bare.to_owned();
            }
        }
        self.qualified_unit(scopes, d, owner, unit.measure, bare, at)
            .expect("BUG: a resolved display unit has a path from the caller")
    }

    fn bare_unit_matching(
        &self,
        scopes: &[Scope],
        d: usize,
        name: &str,
        at: &Span,
        same_size: impl Fn(usize, usize) -> bool,
    ) -> Result<Option<(usize, Unit)>, Error> {
        self.bare_candidate(
            scopes,
            d,
            name,
            at,
            ("unit", |owner| {
                self.measures
                    .tables
                    .get(&owner)
                    .into_iter()
                    .flatten()
                    .filter_map(|(unit, row)| (unit == name).then_some(*row))
            }),
            same_size,
        )
    }

    pub(super) fn unit_sources(
        &self,
        scopes: &[Scope],
        d: usize,
    ) -> Vec<(usize, Option<&(usize, String)>)> {
        let mut sources = vec![(d, None)];
        for child in scopes[d].children.values().copied().chain(
            scopes[d]
                .alternatives
                .values()
                .map(|versions| versions[0].1),
        ) {
            sources.push((child, None));
            for export in self.measures.exports.get(&child).into_iter().flatten() {
                sources.push((export.0, Some(export)));
            }
        }
        sources
    }

    // Forward references use parsed sizes. Literal and cast lookup uses the lowered rows.
    fn bare_candidate<S: Copy, I: Iterator<Item = Unit<S>>>(
        &self,
        scopes: &[Scope],
        d: usize,
        name: &str,
        at: &Span,
        (kind, rows): (&str, impl Fn(usize) -> I),
        same_size: impl Fn(S, S) -> bool,
    ) -> Result<Option<(usize, Unit<S>)>, Error> {
        let mut candidate: Option<(usize, Unit<S>)> = None;
        for (owner, ty) in self.unit_sources(scopes, d) {
            for row in rows(owner) {
                if ty.is_some_and(|key| self.measures.names.get(key) != Some(&row.measure)) {
                    continue;
                }
                if let Some((other, first)) = candidate {
                    // Independent instances share a bare spelling only for
                    // the very same measure with a provably identical size.
                    if first.measure == row.measure && first.label == row.label {
                        let source = |d| {
                            self.measures
                                .inherited
                                .get(&(d, row.measure, row.label))
                                .copied()
                                .unwrap_or(d)
                        };
                        let a = source(other);
                        let b = source(owner);
                        if a == b
                            || ((a != other || b != owner)
                                && std::ptr::eq(scopes[a].spec, scopes[b].spec)
                                && [a, b].iter().all(|d| {
                                    self.measures.tables.get(d).is_some_and(|rows| {
                                        rows.iter().any(|(_, u)| {
                                            u.measure == row.measure
                                                && u.label == row.label
                                                && self.measures.constants.contains_key(&u.size)
                                        })
                                    })
                                }))
                        {
                            if b == owner && a != owner {
                                candidate = Some((owner, row));
                            }
                            continue;
                        }
                    }
                    if first.measure == row.measure && same_size(first.size, row.size) {
                        continue;
                    }
                    return Err(error(
                        Code::AmbiguousUnit,
                        at,
                        format!(
                            "ambiguous {kind} {name}, use {} or {}",
                            self.qualified_unit(scopes, d, other, first.measure, name, at)?,
                            self.qualified_unit(scopes, d, owner, row.measure, name, at)?
                        ),
                    ));
                }
                candidate = Some((owner, row));
            }
        }
        Ok(candidate)
    }

    pub(super) fn conversion_unit(
        &mut self,
        scopes: &[Scope],
        d: usize,
        value: usize,
        path: &str,
        at: &Span,
    ) -> Result<usize, Error> {
        let mut segments = path.split('.').collect::<Vec<_>>();
        let name = segments.pop().expect("BUG: split has a final segment");
        if !segments.is_empty() {
            return self.literal_unit(scopes, d, None, path, at);
        }

        let mut candidates = std::collections::BTreeMap::new();
        let mut pending = vec![value];
        let mut seen = std::collections::BTreeSet::new();
        while let Some(i) = pending.pop() {
            if !seen.insert(i) {
                continue;
            }
            let o = &self.nodes[i];
            match o.form {
                Form::Projection((v, _)) if self.has_unit(v, name) => {
                    candidates.insert(v, Some(o.parts[0]));
                }
                Form::Across(ref defs, _) if self.has_unit(defs[0], name) => {
                    candidates.insert(defs[0], Some(o.parts[0]));
                }
                Form::Name((v, _)) if self.has_unit(v, name) => {
                    candidates.insert(v, None);
                }
                Form::Additive(..) | Form::Primitive(Op::Add | Op::Sub | Op::Mul | Op::Div) => {
                    pending.extend(&o.parts)
                }
                _ => {}
            }
        }
        if candidates.len() > 1 {
            return Err(error(
                Code::AmbiguousUnit,
                at,
                format!("qualify ambiguous unit {name}"),
            ));
        }
        if let Some((v, r)) = candidates.pop_first() {
            if v != d || r.is_some() {
                return self.resolve_unit(scopes, v, r, None, name, at);
            }
        }
        self.literal_unit(scopes, d, None, path, at)
    }

    fn has_unit(&self, d: usize, name: &str) -> bool {
        self.measures
            .tables
            .get(&d)
            .is_some_and(|table| table.iter().any(|(u, _)| u == name))
    }

    pub(super) fn lookup_unit(
        &self,
        scopes: &[Scope],
        d: usize,
        member: Option<MemberId>,
        measure: Option<usize>,
        name: &str,
        at: &Span,
    ) -> Result<Unit, Error> {
        let lookup = |owner: usize, caller: usize| {
            let mut matches = self
                .measures
                .tables
                .get(&owner)
                .into_iter()
                .flatten()
                .filter(|(u, key)| u == name && measure.is_none_or(|m| m == key.measure));
            let Some(&(_, unit)) = matches.next() else {
                return Err(scopes[owner].missing(&scopes[caller], name, at));
            };
            if matches.next().is_some() {
                return Err(error(
                    Code::AmbiguousUnit,
                    at,
                    format!("ambiguous unit {name}, qualify its measure"),
                ));
            }
            Ok(unit)
        };
        let unit = lookup(d, d)?;
        if let Some((parent, label)) = member {
            if let Some(versions) = scopes[parent].alternatives.get(&label) {
                for &(_, v) in versions.iter().skip(1) {
                    if lookup(v, parent)?.measure != unit.measure {
                        return Err(error(
                            Code::AmbiguousUnit,
                            at,
                            format!("unit {name} has different measures across versions"),
                        ));
                    }
                }
            }
        }
        Ok(unit)
    }

    fn resolve_unit(
        &mut self,
        scopes: &[Scope],
        d: usize,
        receiver: Option<usize>,
        measure: Option<usize>,
        name: &str,
        at: &Span,
    ) -> Result<usize, Error> {
        let member = receiver.and_then(|id| match self.nodes[id].form {
            Form::Name(member) | Form::Projection(member) => Some(member),
            _ => None,
        });
        let unit = self.lookup_unit(scopes, d, member, measure, name, at)?;
        let receiver = receiver.unwrap_or_else(|| self.push(at, Form::SelfInstance(d), vec![]));
        let id = self.push(at, Form::NamedUnit(unit), vec![receiver]);
        if measure.is_some() {
            self.measures.qualified_uses.insert(id);
        }
        Ok(id)
    }
}
