//! Resolve unit names to a defining instance before emitting size expressions.
//! Copies of a definition share dimensions and unit labels. Each copy reads
//! its own size expressions.
use super::*;
use crate::parsing::{CommandArg, TypeConstraintCommand, UnitArg};
use lemma_core::eval::units::{supplied_product, unit_product, Product};
use lemma_core::ir::program::{Exprs, MeasureDecl, Program};
use lemma_core::math::rationals::{divide, from_i64, multiply, one, same, Exact};
use lemma_core::plan::measures::{comb_dim, dim, measure_ok};
use std::collections::BTreeSet;

struct TypePath<'a> {
    owner: usize,
    member: Option<usize>,
    base: &'a ParentType,
    range: bool,
    parents: Vec<(MemberId, bool)>,
    selection: Option<(MemberId, usize)>,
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

struct UnitPath {
    owner: usize,
    members: Vec<MemberId>,
    measure: Option<usize>,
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
#[derive(Default)]
pub(super) struct Measures {
    pub(super) constants: BTreeMap<usize, Rational>,
    display_products: BTreeMap<usize, display::Size>,
    scale_references: BTreeMap<usize, String>,
    pub month: Option<usize>,
    pub duration: Option<Span>,
    ratios: BTreeMap<usize, Vec<(String, String, Rational)>>,
    inherited: BTreeMap<(usize, usize, usize), usize>,
    selected: BTreeMap<(usize, usize), Vec<usize>>,
    next_basis: usize,
    derived: BTreeMap<usize, Vec<(usize, i64)>>,
    dimensions: BTreeMap<usize, Vec<(usize, i64)>>,
    pub spans: Vec<Span>,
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
            Some(v) => Elem::Measure(Meas::Dimension(v.clone())),
            None => dimension(m),
        }
    }
}

type MeasureName<'a> = (Option<&'a str>, &'a str, &'a str);

fn measure_name<'a>(scopes: &'a [Scope], owner: usize, member: usize) -> MeasureName<'a> {
    let source = &scopes[owner];
    (
        source.repo.as_deref(),
        source.spec.name.as_str(),
        source.spec.data[member].reference.name.as_str(),
    )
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
                    let target = *links.get(&name).unwrap_or(&name);
                    let canonical = *first.get_or_insert(target);
                    if target == canonical || target.0 != canonical.0 || target.1 != canonical.1 {
                        continue;
                    }
                    for value in links.values_mut() {
                        if *value == target {
                            *value = canonical;
                        }
                    }
                    links.insert(target, canonical);
                }
            }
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
                    return Err(error(&at, "duplicate measure trait"));
                }
                if !matches!(
                    base,
                    Some(ParentType::Primitive {
                        primitive: PrimitiveKind::Measure
                    })
                ) {
                    return Err(error(&at, "a trait requires a measure declaration"));
                }
                let anchor = match t.args.as_slice() {
                    [CommandArg::Label(n)] if n == "duration" => "second",
                    [CommandArg::Label(n)] if n == "calendar" => "month",
                    _ => return Err(error(&at, "expected trait duration or calendar")),
                };
                let mut units = constraints
                    .iter()
                    .flatten()
                    .filter(|c| c.command == TypeConstraintCommand::Unit);
                if !units.any(|u| {
                    matches!(u.args.as_slice(),
                        [CommandArg::Label(name), CommandArg::UnitExpr(UnitArg::Factor(n))]
                        if name == anchor && *n == rust_decimal::Decimal::ONE)
                }) {
                    return Err(error(&at, format!("the trait requires {anchor} 1")));
                }
                let m = if anchor == "second" {
                    self.measures.duration.get_or_insert(at.clone());
                    0
                } else {
                    *self.measures.month.get_or_insert_with(|| {
                        self.measures.spans.push(at.clone());
                        self.measures.spans.len()
                    })
                };
                let name = measure_name(scopes, d, i);
                let id = *links.get(&name).unwrap_or(&name);
                if identities.insert(id, m).is_some_and(|prior| prior != m) {
                    return Err(error(&at, "selected measure traits disagree"));
                }
            }
        }
        Ok(identities)
    }

    pub(super) fn declare_measures(&mut self, scopes: &[Scope]) -> Result<(), Error> {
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
                    return Err(error(&at,"only measures and ratios declare units. A measure range or ratio range uses the units of its endpoints"));
                }
                let measure = (!is_ratio).then(|| {
                    let member = path.member.expect("BUG: a named measure has a declaration");
                    let parent = &scopes[path.owner].spec.data[member];
                    let parent_name = measure_name(scopes, path.owner, member);
                    let id = *links.get(&parent_name).unwrap_or(&parent_name);
                    let measure = *identities.entry(id).or_insert_with(|| {
                        self.measures.spans.push(span(&parent.source_location));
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
                        return Err(error(&at,format!("selected versions would equate distinct measure declarations at {name}")));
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
                        return Err(error(&site, "expected a unit name and a size"));
                    };
                    if !seen.insert(unit) {
                        return Err(error(&site, format!("duplicate unit {unit}")));
                    }
                    let Some(measure) = measure else {
                        let UnitArg::Factor(n) = arg else {
                            return Err(error(
                                &site,
                                "a ratio unit needs a positive literal factor",
                            ));
                        };
                        if n.is_sign_negative() || n.is_zero() {
                            return Err(error(
                                &site,
                                "a ratio unit needs a positive literal factor",
                            ));
                        }
                        self.measures.ratios.entry(d).or_default().push((
                            name.clone(),
                            unit.clone(),
                            decimal(n.mantissa(), n.scale()),
                        ));
                        continue;
                    };
                    let next = labels.len() + if measure == 0 { 2 } else { 0 };
                    let label = match (measure, unit.as_str()) {
                        (0, "second") => 0,
                        (0, "microsecond") => {
                            if !matches!(arg, UnitArg::Factor(n) if *n == rust_decimal::Decimal::new(1, 6))
                            {
                                return Err(error(&site, "duration requires microsecond 0.000001"));
                            }
                            1
                        }
                        _ => *labels.entry((measure, unit)).or_insert(next),
                    };
                    let rows = declared.entry((d, unit.clone())).or_default();
                    if rows
                        .iter()
                        .any(|u| u.measure == measure && u.label == label)
                    {
                        return Err(error(
                            &site,
                            format!("cannot redefine inherited unit {unit}"),
                        ));
                    }
                    rows.push(Unit {
                        measure,
                        label,
                        size: arg,
                    });
                    declarations.push((d, measure, label, unit, site, arg));
                }
                if !is_ratio && seen.is_empty() {
                    return Err(error(&at, "a base measure needs a positive constant unit"));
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
                    return Err(error(
                        site,
                        format!("cannot redefine inherited unit {unit}"),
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
                    return Err(error(&site, "unit sizes must be positive"));
                }
                UnitArg::Factor(n) => self.literal(scopes, d, &ParsedValue::Number(*n), &site)?,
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
                                return Err(error(&site, format!("ambiguous unit or member {r}")));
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
                    let size = self.reference(scopes, d, r, &site)?;
                    self.measures.scale_references.insert(size, r.to_string());
                    size
                }
                UnitArg::Expr(n, fs) => {
                    let coefficient = self.literal(scopes, d, &ParsedValue::Number(*n), &site)?;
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
        for ((d, name), &m) in &self.measures.names {
            if own.contains(&m) && !anchors.contains_key(&(*d, m)) {
                return Err(error(
                    self.measures.span(m),
                    format!("base measure {name} needs a positive constant unit"),
                ));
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
        let mut receivers = vec![BTreeMap::new(); scopes.len()];
        for (i, (d, measure, label, name, site, coefficient, fs)) in pending.into_iter().enumerate()
        {
            let mut terms = Vec::new();
            for (reference, exponent) in fs {
                let mut path = reference.split('.').collect::<Vec<_>>();
                let unit = path.pop().expect("BUG: unit path has a final name");
                let unknown = || {
                    error(
                        &site,
                        format!("Unknown unit '{reference}' in the definition of '{name}'"),
                    )
                };
                let (owner, receiver, wanted) =
                    if let Some(&source) = self.measures.inherited.get(&(d, measure, label)) {
                        (
                            source,
                            self.import_receiver(scopes, d, source, None, &site)?,
                            Some(measure),
                        )
                    } else if path.is_empty() {
                        let owner = factor_owner(self, d, unit, &site)?.ok_or_else(unknown)?;
                        (
                            owner,
                            self.import_receiver(scopes, d, owner, None, &site)?,
                            None,
                        )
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
                    return Err(error(&site, format!("ambiguous factor {unit}")));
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
                        &site,
                        format!("ambiguous unit signature for '{first}' and '{second}'"),
                    ));
                }
            }
            rows.push((d, measure, label, name, site, coefficient, terms));
        }
        let order =
            super::evidence::dependency_order(dependencies, 0..rows.len(), |i| rows[i].4.clone())?;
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
                if own.contains(&measure) {
                    return Err(error(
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
                            supplied_product(&product.coefficient, &values, &powers)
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
        if !mixed.is_empty() {
            self.measures.next_basis = labels.len() + 2;
            self.normalize_sizes(&ordered, &mixed, &constants, &program, &receivers)?;
            program.measures = self.measures.declarations(self.measures.spans.len() + 1);
        }
        for &m in self.measures.derived.keys() {
            let dimension = dim(&program, m);
            if dimension.as_ref().is_some_and(Vec::is_empty) {
                return Err(error(
                    self.measures.span(m),
                    "a derived measure needs a nonempty dimension, but all factors cancel",
                ));
            }
            if !measure_ok(&program, m) {
                return Err(error(
                    self.measures.span(m),
                    "invalid or circular measure dimension",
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
                .ok_or_else(|| error(first, "invalid derived unit dimension"))?;
            let mut conflict = false;
            for (_, unit, size) in &rows {
                let factors = size.pairs();
                let at = &self.nodes[unit.size].at;
                if comb_dim(program, &factors).as_ref() != Some(&dimension) {
                    return Err(error(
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
                let dimension = dim(program, measure)
                    .filter(|v| !v.is_empty())
                    .ok_or_else(|| error(at, "invalid factor dimension"))?;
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
            Form::Junction(crate::parsing::LogicalConnective::Or),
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
                let name = self
                    .measures
                    .names
                    .iter()
                    .find_map(|((definition, name), &m)| {
                        (*definition == owner && m == measure).then_some(name)
                    })
                    .expect("BUG: a base unit has a declaring measure");
                let name = format!("{}{name}", lemma_core::BASIS_PREFIX);
                let label = self.measures.next_basis;
                self.measures.next_basis += 1;
                let at = self.measures.span(measure).clone();
                let size = self.push(&at, Form::Number(one()), vec![]);
                let unit = Unit {
                    measure,
                    label,
                    size,
                };
                self.measures
                    .tables
                    .get_mut(&owner)
                    .expect("BUG: existing base table")
                    .push((name, unit));
                unit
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
            let Product::Done(product) = unit_product(one(), &values, &powers) else {
                return original.clone();
            };
            let Exact::Value(scale) = divide(value, &product) else {
                return original.clone();
            };
            if !matches!(supplied_product(&scale,&values,&powers),Product::Done(n) if same(&n,value))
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
            return Err(error(site, "unit coefficient is outside the exact limit"));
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
                    if candidate.is_time() != time
                        || !lemma_core::ir::syntax::same_elem(
                            &elem,
                            &self.path_element(scopes, &candidate, at)?,
                        )
                    {
                        return Err(error(at, "selected versions need one common data type"));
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
                for command in commands
                    .iter()
                    .filter(|c| c.command == TypeConstraintCommand::Suggest)
                {
                    let site = span(&command.source_location);
                    let [CommandArg::Literal(value)] = command.args.as_slice() else {
                        return Err(error(&site, "a suggestion requires a literal"));
                    };
                    self.check_suggestion(scopes, (d, l), &path, &elem, value, &site)?;
                }
            }
            if !parents.is_empty() {
                self.parents.insert((d, l), parents);
            }
        } else if time {
            return Err(error(at, "time lists require a declared field"));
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
                    .ok_or_else(|| error(at, "expected a named measure"))?;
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
                    return Err(error(at, "expected a named measure"));
                };
                self.measures.element(m)
            }
            _ => input_type(path.base, at)?,
        };
        let range = path.range;
        use lemma_core::ir::syntax::RangeOf;
        if !range {
            return Ok(elem);
        }
        match elem {
            Elem::Number => Ok(Elem::Range(RangeOf::Number)),
            Elem::Measure(m) => Ok(Elem::Range(RangeOf::Measure(m))),
            _ => Err(error(
                at,
                "expected a rangeable type (number, ratio, measure, date or time)",
            )),
        }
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
        loop {
            match ty {
                ParentType::Ranged { inner } => {
                    if range {
                        return Err(error(at, "a range cannot contain ranges"));
                    }
                    range = true;
                    ty = inner;
                }
                ParentType::Qualified { spec_alias, inner } => {
                    let scope = &scopes[owner];
                    let &label = scope
                        .labels
                        .get(spec_alias.as_str())
                        .ok_or_else(|| error(at, format!("unknown type owner {spec_alias}")))?;
                    if let Some(versions) = scope.alternatives.get(&label) {
                        if selection.is_some() {
                            return Err(error(
                                at,
                                "an inherited type may cross only one dynamic selection",
                            ));
                        }
                        selection = Some(((owner, label), parents.len()));
                        owner = versions[version].1;
                    } else {
                        owner = *scope
                            .children
                            .get(&label)
                            .ok_or_else(|| error(at, format!("unknown type owner {spec_alias}")))?;
                    }
                    ty = inner;
                }
                ParentType::Custom { name } => {
                    let s = &scopes[owner];
                    let parent_label = *s.labels.get(name.as_str()).ok_or_else(|| {
                        if let Some(((caller, _), _)) = selection {
                            s.missing(&scopes[caller], name, at)
                        } else {
                            error(at, format!("unknown type {name}"))
                        }
                    })?;
                    member = Some(parent_label);
                    if !visited.insert((owner, parent_label)) {
                        return Err(error(at, "cyclic data type"));
                    }
                    let Some(DataValue::Definition {
                        base: Some(parent), ..
                    }) = s.spec.data.get(parent_label).map(|a| &a.value)
                    else {
                        return Err(error(at, format!("{name} does not declare a type")));
                    };
                    parents.push(((owner, parent_label), range));
                    ty = parent;
                }
                _ => {
                    return Ok(TypePath {
                        owner,
                        member,
                        base: ty,
                        range,
                        parents,
                        selection,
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
        receiver: Option<usize>,
        at: &Span,
    ) -> Result<Option<usize>, Error> {
        let members = Self::import_path(scopes, d, owner, at)?;
        Ok(self.unit_receiver(members, receiver, at))
    }

    fn import_path(
        scopes: &[Scope],
        d: usize,
        mut owner: usize,
        at: &Span,
    ) -> Result<Vec<MemberId>, Error> {
        let mut path = Vec::new();
        while d != owner {
            let parent = scopes[owner]
                .parent
                .ok_or_else(|| error(at, "expected a static import"))?;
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
                .ok_or_else(|| error(at, "expected a statically selected type"))?;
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
                    at,
                    format!("expected a measure of the selected instance at {part}"),
                ));
            }
            let scope = &scopes[owner];
            let Some(&label) = scope.labels.get(part) else {
                return Err(error(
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

    pub(super) fn ratio_factor(
        &self,
        scopes: &[Scope],
        d: usize,
        path: &str,
        at: &Span,
    ) -> Result<Option<Rational>, Error> {
        let builtin = match path {
            "percent" => Some(from_i64(100)),
            "permille" => Some(from_i64(1000)),
            _ => None,
        };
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
        let mut amount = false;
        let mut pending = vec![owner];
        while let Some(scope) = pending.pop() {
            if segments.is_empty() {
                pending.extend(scopes[scope].children.values());
                pending.extend(
                    scopes[scope]
                        .alternatives
                        .values()
                        .map(|versions| versions[0].1),
                );
            }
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
                amount |= ty.is_none() && self.has_unit(v, name);
                for (t, unit, value) in self.measures.ratios.get(&v).into_iter().flatten() {
                    if unit == name && ty.is_none_or(|wanted| t == wanted) {
                        if factor.as_ref().is_some_and(|q| !same(q, value)) {
                            return Err(error(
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
        if amount && factor.is_some() {
            return Err(error(at, format!("ambiguous amount or ratio unit {path}")));
        }
        Ok(factor)
    }

    fn literal_path<'a>(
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
            self.unit_path(scopes, d, &segments, path, at)?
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
                .ok_or_else(|| error(at, format!("Unknown unit '{path}'")));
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
            Some((true, _)) => self
                .measures
                .month
                .map(dimension)
                .ok_or_else(|| error(at, "calendar unit in a non-calendar suggestion")),
            Some((false, _)) => Ok(super::dates::duration()),
            None => Err(error(at, format!("Unknown unit '{path}'"))),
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
            .filter(|(_, unit)| unit.measure == *id)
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
        use lemma_core::Temporal;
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
                endpoint = lemma_core::plan::types::range_elem(kind);
                (&endpoint, [Some(lo.as_ref()), Some(hi.as_ref())])
            }
            (Elem::Range(_), _) => {
                return Err(error(at, input_mismatch("suggestion", ty, temporal)))
            }
            (_, ParsedValue::Range(..)) => {
                let message = if self.measures.is_calendar(ty) {
                    "a calendar amount cannot have a range suggestion"
                } else {
                    "a scalar input cannot have a range suggestion"
                };
                return Err(error(at, message));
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
                    crate::resolve::instant(t, at)?;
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
                            message.push_str(". Use double quotes for a text suggestion.");
                        } else if temporal == Temporal::Plain {
                            if let Some(hint) = self.unit_hint(scopes, path) {
                                message.push_str(". ");
                                message.push_str(&hint);
                            }
                        }
                        return Err(error(at, message));
                    }
                    temporal == Temporal::Plain
                        && lemma_core::ir::syntax::same_elem(&supplied, expected)
                }
                ParsedValue::Range(..) => false,
            };
            if !valid {
                return Err(error(at, input_mismatch("suggestion", ty, temporal)));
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
            matches!((&self.nodes[a].form, &self.nodes[b].form),
                (Form::Number(a), Form::Number(b)) if same(a,b))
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
        // Equal constant sizes permit shorthand on input, but do not
        // identify which instance an explicit display unit came from.
        if let Ok(Some((source, resolved))) =
            self.bare_unit_matching(scopes, d, bare, at, |_, _| false)
        {
            if source == owner && resolved.measure == unit.measure && resolved.label == unit.label {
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
        let mut pending = vec![d];
        while let Some(owner) = pending.pop() {
            pending.extend(scopes[owner].children.values().rev());
            pending.extend(
                scopes[owner]
                    .alternatives
                    .values()
                    .rev()
                    .map(|versions| versions[0].1),
            );
            for row in rows(owner) {
                if let Some((other, first)) = candidate {
                    // Independent instances share a bare spelling only for
                    // the very same measure with a provably identical size.
                    if first.measure == row.measure
                        && first.label == row.label
                        && self
                            .measures
                            .inherited
                            .get(&(other, first.measure, first.label))
                            == Some(&owner)
                    {
                        continue;
                    }
                    if first.measure == row.measure && same_size(first.size, row.size) {
                        continue;
                    }
                    return Err(error(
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
        let (mut owner, mut receiver, measure) = self.unit_owner(scopes, d, &segments, path, at)?;
        if segments.is_empty() {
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
                return Err(error(at, format!("qualify ambiguous unit {name}")));
            }
            if let Some((v, r)) = candidates.pop_first() {
                owner = v;
                receiver = r;
            }
        }
        if segments.is_empty() && receiver.is_none() && owner == d {
            return self.literal_unit(scopes, d, None, path, at);
        }
        self.resolve_unit(scopes, owner, receiver, measure, name, at)
    }

    fn has_unit(&self, d: usize, name: &str) -> bool {
        self.measures
            .tables
            .get(&d)
            .is_some_and(|table| table.iter().any(|(u, _)| u == name))
    }

    fn lookup_unit(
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
        Ok(self.push(at, Form::NamedUnit(unit), vec![receiver]))
    }
}
