//! Elaboration: the Lemma AST onto core terms, following `SUGAR.md`.
//!
//! Elaboration resolves names and builds core terms; the static semantics of the
//! core (`check`) then types the result. Invalid Lemma is an [`Error`]. A construct
//! the core does not implement yet is a `todo!()` naming it (rule 9 of `AGENTS.md`).

use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};

use rust_decimal::Decimal;

use crate::check::{check, Checked};
use crate::date::{Date, Granularity};
use crate::error::Error;
use crate::literals::{DateGranularity, DateTimeValue, Value};
use crate::parsing::arena::ExprRef;
use crate::parsing::ast::{
    ArithmeticComputation, CommandArg, ComparisonComputation, ConversionTarget, ConversionTypeKind,
    DataValue, Expression, ExpressionKind, LemmaSpec, LogicalConnective, MathematicalComputation,
    ParentType, PrimitiveKind, Reference, RoundingMode as AstRounding, TypeConstraintCommand,
    UnitArg, UsesBindingRhs,
};
use crate::parsing::source::Source;
use crate::parsing::ParseResult;
use crate::rational::{decimal_to_rational, RationalInteger};
use crate::term::{
    DefId, FamilyId, ImplicitId, Literal, Op, Predicate, ProgramBuilder, RoundingMode, Scale, Term,
    TermId, Type,
};

/// An elaborated program: the checked core program and the versions of each spec.
pub struct Elaborated {
    pub checked: Checked,
    /// The versions of each spec, ordered by start (`None` is the beginning of time).
    pub versions: BTreeMap<String, Vec<(Option<Date>, DefId)>>,
    /// The rules of each version, in source order. Its other results are `uses` aliases.
    pub rules: BTreeMap<DefId, Vec<String>>,
}

impl Elaborated {
    /// The version of `spec` in force at `instant`: the root a request at that
    /// effective date evaluates.
    pub fn version_at(&self, spec: &str, instant: &Date) -> Option<DefId> {
        let request_zone = instant.offset_minutes.unwrap_or(0);
        let instant = instant.in_zone(request_zone);
        let mut chosen = None;
        for (start, def) in self.versions.get(spec)? {
            let in_force = match start {
                None => true,
                Some(start) => {
                    let zone = self.checked.program.def(*def).zone.unwrap_or(request_zone);
                    start
                        .in_zone(zone)
                        .compare(&instant)
                        .expect("BUG: version dates and request dates are valid")
                        != Ordering::Greater
                }
            };
            if in_force {
                chosen = Some(*def);
            }
        }
        chosen
    }
}

/// A spec version: the spec's name and its position in date order.
type Version = (String, usize);

/// Orders two static dates, as written. Dates of one repository are local to the
/// same zone, so they compare by their fields.
fn static_order(left: &DateTimeValue, right: &DateTimeValue) -> Ordering {
    core_date(left)
        .in_zone(0)
        .compare(&core_date(right).in_zone(0))
        .expect("BUG: parsed dates are valid")
}

/// The index of the version of `starts` in force at `date`.
fn version_in_force(starts: &[Option<DateTimeValue>], date: &DateTimeValue) -> Option<usize> {
    starts.iter().rposition(|start| {
        start
            .as_ref()
            .is_none_or(|start| static_order(start, date) != Ordering::Greater)
    })
}

pub fn elaborate(parsed: &ParseResult) -> Result<Elaborated, Vec<Error>> {
    let mut by_name: BTreeMap<String, Vec<&LemmaSpec>> = BTreeMap::new();
    for spec in parsed.flatten_specs() {
        by_name.entry(spec.name.clone()).or_default().push(spec);
    }
    let mut errors = Vec::new();
    for (name, versions) in by_name.iter_mut() {
        versions.sort_by(
            |a, b| match (a.effective_from.as_ref(), b.effective_from.as_ref()) {
                (None, None) => Ordering::Equal,
                (None, Some(_)) => Ordering::Less,
                (Some(_), None) => Ordering::Greater,
                (Some(a), Some(b)) => static_order(a, b),
            },
        );
        for pair in versions.windows(2) {
            let same = match (
                pair[0].effective_from.as_ref(),
                pair[1].effective_from.as_ref(),
            ) {
                (None, None) => true,
                (Some(a), Some(b)) => static_order(a, b) == Ordering::Equal,
                _ => false,
            };
            if same {
                errors.push(Error::validation(
                    format!("Spec '{name}' has two versions with the same effective date."),
                    None,
                    None::<String>,
                ));
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let starts: BTreeMap<String, Vec<Option<DateTimeValue>>> = by_name
        .iter()
        .map(|(name, versions)| {
            (
                name.clone(),
                versions
                    .iter()
                    .map(|spec| spec.effective_from.as_ref().cloned())
                    .collect(),
            )
        })
        .collect();
    let order = dependency_order(&by_name, &starts)?;
    let mut elaborator = Elaborator {
        builder: ProgramBuilder::new(),
        scopes: HashMap::new(),
        now: None,
        effective: None,
        errors: Vec::new(),
    };
    let mut versions: BTreeMap<String, Vec<(Option<Date>, DefId)>> = BTreeMap::new();
    let mut rules = BTreeMap::new();
    for version in order {
        let spec = by_name[&version.0][version.1];
        let def = elaborator.spec(spec, &version, &starts);
        rules.insert(
            def,
            spec.rules.iter().map(|rule| rule.name.clone()).collect(),
        );
        versions
            .entry(version.0.clone())
            .or_default()
            .push((spec.effective_from.as_ref().map(core_date), def));
    }
    for list in versions.values_mut() {
        list.sort_by(|a, b| match (&a.0, &b.0) {
            (None, _) => Ordering::Less,
            (_, None) => Ordering::Greater,
            (Some(a), Some(b)) => a
                .in_zone(0)
                .compare(&b.in_zone(0))
                .expect("BUG: parsed dates are valid"),
        });
    }
    if !elaborator.errors.is_empty() {
        return Err(elaborator.errors);
    }
    let checked = check(elaborator.builder.finish()).map_err(|errors| {
        errors
            .into_iter()
            .map(|error| Error::validation(error.to_string(), None, None::<String>))
            .collect::<Vec<_>>()
    })?;
    Ok(Elaborated {
        checked,
        versions,
        rules,
    })
}

/// How a `uses` selects the version of its target (`CORE.md` 5.7).
#[derive(Clone)]
enum Pin {
    /// By the version instant in scope.
    Unpinned,
    /// At a date written on the `uses` line.
    Date(DateTimeValue),
    /// By a data or rule value of the importer (`-> effective`).
    Value(Reference),
}

fn pin_of(spec_ref: &crate::parsing::ast::SpecRef, effective_ref: &Option<Reference>) -> Pin {
    match (&spec_ref.effective, effective_ref) {
        (Some(date), _) => Pin::Date(date.clone()),
        (None, Some(reference)) => Pin::Value(reference.clone()),
        (None, None) => Pin::Unpinned,
    }
}

/// Versions ordered so that every version a `uses` can select comes before its importer.
fn dependency_order(
    specs: &BTreeMap<String, Vec<&LemmaSpec>>,
    starts: &BTreeMap<String, Vec<Option<DateTimeValue>>>,
) -> Result<Vec<Version>, Vec<Error>> {
    let mut edges: BTreeMap<Version, Vec<Version>> = BTreeMap::new();
    let mut errors = Vec::new();
    for (name, versions) in specs {
        for (index, spec) in versions.iter().enumerate() {
            let mut targets = Vec::new();
            for data in &spec.data {
                let DataValue::Import {
                    spec_ref,
                    effective_ref,
                    ..
                } = &data.value
                else {
                    continue;
                };
                let target = &spec_ref.name;
                let Some(target_starts) = starts.get(target) else {
                    errors.push(Error::validation(
                        format!("Spec '{name}' uses '{target}', which is not loaded."),
                        Some(data.source_location.clone()),
                        None::<String>,
                    ));
                    continue;
                };
                match pin_of(spec_ref, effective_ref) {
                    Pin::Date(date) => match version_in_force(target_starts, &date) {
                        Some(found) if target == name && found >= index => errors.push(Error::validation(
                            format!("Spec '{name}' uses itself: the pinned version is this one or a later one."),
                            Some(data.source_location.clone()),
                            None::<String>,
                        )),
                        Some(found) => targets.push((target.clone(), found)),
                        None => errors.push(Error::validation(
                            format!("No version of '{target}' is in force at {date}."),
                            Some(data.source_location.clone()),
                            None::<String>,
                        )),
                    },
                    Pin::Unpinned | Pin::Value(_) if target == name => errors.push(Error::validation(
                        format!("Spec '{name}' uses itself without a pin to an earlier version."),
                        Some(data.source_location.clone()),
                        None::<String>,
                    )),
                    Pin::Unpinned | Pin::Value(_) => {
                        targets.extend((0..target_starts.len()).map(|found| (target.clone(), found)));
                    }
                }
            }
            edges.insert((name.clone(), index), targets);
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let mut order = Vec::new();
    let mut state: BTreeMap<Version, bool> = BTreeMap::new();
    fn visit(
        version: &Version,
        edges: &BTreeMap<Version, Vec<Version>>,
        state: &mut BTreeMap<Version, bool>,
        order: &mut Vec<Version>,
        errors: &mut Vec<Error>,
    ) {
        match state.get(version) {
            Some(true) => return,
            Some(false) => {
                errors.push(Error::validation(
                    format!(
                        "Spec '{}' imports itself through a cycle of uses.",
                        version.0
                    ),
                    None,
                    None::<String>,
                ));
                return;
            }
            None => {}
        }
        state.insert(version.clone(), false);
        for target in &edges[version] {
            visit(target, edges, state, order, errors);
        }
        state.insert(version.clone(), true);
        order.push(version.clone());
    }
    for version in edges.keys() {
        visit(version, &edges, &mut state, &mut order, &mut errors);
    }
    if errors.is_empty() {
        Ok(order)
    } else {
        Err(errors)
    }
}

/// A unit in scope: its family and index, and the instance that sizes it when the
/// family is imported and has a dynamic scale.
#[derive(Clone, Copy)]
struct UnitRef {
    family: FamilyId,
    unit: usize,
    owner: Option<TermId>,
}

/// The type a data declaration gives: what a parameter of it holds and the
/// refinements it carries.
#[derive(Clone)]
struct DataType {
    ty: Type,
    predicates: Vec<Predicate>,
}

/// A `uses` of a spec: the result that holds the instance, the versions it can
/// select, and how it selects.
#[derive(Clone)]
struct Alias {
    result: TermId,
    target: String,
    candidates: Vec<usize>,
    pin: Pin,
}

/// What a spec exposes to the specs that import it.
struct Scope {
    def: DefId,
    data: BTreeMap<String, (TermId, DataType)>,
    rules: BTreeMap<String, TermId>,
    aliases: BTreeMap<String, Alias>,
    /// Units declared by the spec's own types.
    units: BTreeMap<String, UnitRef>,
}

struct Elaborator {
    builder: ProgramBuilder,
    scopes: HashMap<Version, Scope>,
    now: Option<ImplicitId>,
    effective: Option<ImplicitId>,
    errors: Vec<Error>,
}

fn decimal(value: Decimal) -> RationalInteger {
    decimal_to_rational(value).expect("BUG: a parsed decimal literal is a rational")
}

fn core_date(value: &DateTimeValue) -> Date {
    Date {
        year: value.year,
        month: value.month,
        day: value.day,
        hour: value.hour,
        minute: value.minute,
        second: value.second,
        microsecond: value.microsecond,
        offset_minutes: value
            .timezone
            .as_ref()
            .map(|zone| i32::from(zone.offset_minutes)),
        granularity: match value.granularity {
            DateGranularity::DateTime => Granularity::DateTime,
            DateGranularity::Year
            | DateGranularity::YearMonth
            | DateGranularity::IsoWeek { .. }
            | DateGranularity::Full => Granularity::Date,
        },
    }
}

impl Elaborator {
    fn error(&mut self, message: String, source: Option<&Source>) {
        self.errors
            .push(Error::validation(message, source.cloned(), None::<String>));
    }

    fn now(&mut self) -> ImplicitId {
        match self.now {
            Some(now) => now,
            None => {
                let now = self.builder.now();
                self.now = Some(now);
                now
            }
        }
    }

    fn effective(&mut self) -> ImplicitId {
        match self.effective {
            Some(effective) => effective,
            None => {
                let effective = self.builder.effective();
                self.effective = Some(effective);
                effective
            }
        }
    }

    /// The scope of the latest version a `uses` can select: the one its units and
    /// types are read from.
    fn alias_scope(&self, alias: &Alias) -> &Scope {
        let latest = *alias
            .candidates
            .last()
            .expect("BUG: a uses selects at least one version");
        &self.scopes[&(alias.target.clone(), latest)]
    }

    fn spec(
        &mut self,
        spec: &LemmaSpec,
        version: &Version,
        starts: &BTreeMap<String, Vec<Option<DateTimeValue>>>,
    ) -> DefId {
        let from = starts[&version.0][version.1].clone();
        let to = starts[&version.0].get(version.1 + 1).cloned().flatten();
        let def = self.builder.def(&match &from {
            None => spec.name.clone(),
            Some(date) => format!("{} {date}", spec.name),
        });
        let mut scope = Scope {
            def,
            data: BTreeMap::new(),
            rules: BTreeMap::new(),
            aliases: BTreeMap::new(),
            units: BTreeMap::new(),
        };

        // Imports first: aliases name instances whose units and types the data may use.
        for data in &spec.data {
            if let DataValue::Import {
                spec_ref,
                global,
                effective_ref,
                ..
            } = &data.value
            {
                if *global {
                    todo!("uses global (`SUGAR.md` section 4)");
                }
                if spec_ref.repository.is_some() {
                    todo!("repository qualifiers on uses");
                }
                let target = spec_ref.name.clone();
                let target_starts = &starts[&target];
                let pin = pin_of(spec_ref, effective_ref);
                let candidates: Vec<usize> = match &pin {
                    Pin::Date(date) => vec![version_in_force(target_starts, date)
                        .expect("BUG: dependency_order checks that a pin selects a version")],
                    Pin::Value(_) => (0..target_starts.len()).collect(),
                    Pin::Unpinned => {
                        let covered = match (&target_starts[0], &from) {
                            (None, _) => true,
                            (Some(_), None) => false,
                            (Some(first), Some(start)) => {
                                static_order(first, start) != Ordering::Greater
                            }
                        };
                        if !covered {
                            let first = target_starts[0]
                                .as_ref()
                                .expect("BUG: an uncovered target has a first date");
                            self.error(
                                match &from {
                                    None => format!("'{}' depends on '{target}', but '{}' has no effective date and the first '{target}' starts at {first}.", spec.name, spec.name),
                                    Some(start) => format!("'{}' depends on '{target}' from {start}, but the first '{target}' starts at {first}.", spec.name),
                                },
                                Some(&data.source_location),
                            );
                        }
                        let in_period: Vec<usize> = (0..target_starts.len())
                            .filter(|&index| {
                                let begins_before_end = match (&target_starts[index], &to) {
                                    (None, _) | (_, None) => true,
                                    (Some(begin), Some(end)) => {
                                        static_order(begin, end) == Ordering::Less
                                    }
                                };
                                let ends_after_start = match (
                                    target_starts.get(index + 1).cloned().flatten(),
                                    &from,
                                ) {
                                    (None, _) | (_, None) => true,
                                    (Some(next), Some(start)) => {
                                        static_order(&next, start) == Ordering::Greater
                                    }
                                };
                                begins_before_end && ends_after_start
                            })
                            .collect();
                        if in_period.is_empty() {
                            vec![0]
                        } else {
                            in_period
                        }
                    }
                };
                let alias = data.reference.name.clone();
                let result = self.builder.result(def, &alias);
                scope.aliases.insert(
                    alias,
                    Alias {
                        result,
                        target,
                        candidates,
                        pin,
                    },
                );
            }
        }
        for rule in &spec.rules {
            let result = self.builder.result(def, &rule.name);
            scope.rules.insert(rule.name.clone(), result);
        }

        // Types and parameters, in declaration order: a parent type is declared before
        // the data that extends it.
        let mut pending_units = Vec::new();
        for data in &spec.data {
            let DataValue::Definition {
                base,
                constraints,
                value,
                list,
            } = &data.value
            else {
                continue;
            };
            if list.is_some() {
                todo!("instance lists (`SUGAR.md` section 3)");
            }
            let name = data.reference.name.clone();
            let constraints = constraints.clone().unwrap_or_default();
            let unit_rows: Vec<_> = constraints
                .iter()
                .filter(|constraint| constraint.command == TypeConstraintCommand::Unit)
                .collect();
            let mut data_type = match (base, value) {
                (Some(ParentType::Primitive { primitive }), _) => match primitive {
                    PrimitiveKind::Boolean => DataType {
                        ty: Type::Bool,
                        predicates: Vec::new(),
                    },
                    PrimitiveKind::Number => DataType {
                        ty: Type::Number,
                        predicates: Vec::new(),
                    },
                    PrimitiveKind::Text => DataType {
                        ty: Type::Text,
                        predicates: Vec::new(),
                    },
                    PrimitiveKind::Date => DataType {
                        ty: Type::Date,
                        predicates: Vec::new(),
                    },
                    PrimitiveKind::Ratio => DataType {
                        ty: Type::Ratio,
                        predicates: Vec::new(),
                    },
                    PrimitiveKind::Measure => {
                        let family = self.builder.family(def);
                        DataType {
                            ty: Type::Measure(family),
                            predicates: Vec::new(),
                        }
                    }
                    PrimitiveKind::Time
                    | PrimitiveKind::NumberRange
                    | PrimitiveKind::MeasureRange
                    | PrimitiveKind::RatioRange
                    | PrimitiveKind::DateRange
                    | PrimitiveKind::TimeRange => {
                        todo!("time values and ranges (`SUGAR.md` section 2)")
                    }
                },
                (Some(ParentType::Custom { name: parent }), _) => match scope.data.get(parent) {
                    Some((_, parent_type)) => parent_type.clone(),
                    None => {
                        self.error(
                            format!("'{parent}' is not a type declared before '{name}'."),
                            Some(&data.source_location),
                        );
                        continue;
                    }
                },
                (Some(ParentType::Qualified { spec_alias, inner }), _) => {
                    let ParentType::Custom { name: inner } = inner.as_ref() else {
                        todo!("qualified primitive parent types");
                    };
                    let Some(alias) = scope.aliases.get(spec_alias) else {
                        self.error(
                            format!("'{spec_alias}' is not a uses alias of this spec."),
                            Some(&data.source_location),
                        );
                        continue;
                    };
                    let target = alias.target.clone();
                    match self.alias_scope(alias).data.get(inner) {
                        Some((_, parent_type)) => parent_type.clone(),
                        None => {
                            self.error(
                                format!("'{target}' has no data '{inner}' to use as a type."),
                                Some(&data.source_location),
                            );
                            continue;
                        }
                    }
                }
                (Some(ParentType::Ranged { .. }), _) => todo!("range types (`SUGAR.md` section 2)"),
                (Some(ParentType::List { .. }), _) => todo!("list types (`SUGAR.md` section 3)"),
                (None, Some(literal)) => DataType {
                    ty: self.literal_type(literal, &scope, &data.source_location),
                    predicates: Vec::new(),
                },
                (None, None) => {
                    unreachable!("BUG: the parser gives every data declaration a type or a value")
                }
            };
            if !unit_rows.is_empty() {
                let Type::Measure(family) = data_type.ty else {
                    todo!("units on ratio types (`SUGAR.md` section 2)");
                };
                if self.builder.program().families[family.0].owner != def
                    || !self.builder.program().families[family.0].units.is_empty()
                {
                    todo!(
                        "a child type that adds units to its parent's family (`SUGAR.md` gap G3)"
                    );
                }
                pending_units.push((family, unit_rows.into_iter().cloned().collect::<Vec<_>>()));
                for constraint in pending_units.last().expect("pushed").1.iter() {
                    let Some(CommandArg::Label(unit)) = constraint.args.first() else {
                        unreachable!("BUG: the parser gives -> unit a name");
                    };
                    let index = pending_units.last().expect("pushed").1.iter().position(|row| {
                        matches!(row.args.first(), Some(CommandArg::Label(name)) if name == unit)
                    }).expect("BUG: the unit is in its own rows");
                    scope.units.insert(
                        unit.clone(),
                        UnitRef {
                            family,
                            unit: index,
                            owner: None,
                        },
                    );
                }
            }
            let mut default = None;
            for constraint in &constraints {
                match constraint.command {
                    TypeConstraintCommand::Unit
                    | TypeConstraintCommand::Help
                    | TypeConstraintCommand::Suggest => {}
                    TypeConstraintCommand::With => {
                        let [CommandArg::Literal(literal)] = constraint.args.as_slice() else {
                            todo!("-> with that is not one literal");
                        };
                        default = Some(self.literal(
                            literal,
                            &data_type.ty,
                            &scope,
                            &constraint.source_location,
                        ));
                    }
                    TypeConstraintCommand::Minimum | TypeConstraintCommand::Maximum => {
                        let [CommandArg::Literal(literal)] = constraint.args.as_slice() else {
                            todo!("-> minimum or -> maximum that is not one literal");
                        };
                        let bound = self.literal(
                            literal,
                            &data_type.ty,
                            &scope,
                            &constraint.source_location,
                        );
                        data_type.predicates.push(
                            if constraint.command == TypeConstraintCommand::Minimum {
                                Predicate::Minimum(bound)
                            } else {
                                Predicate::Maximum(bound)
                            },
                        );
                    }
                    TypeConstraintCommand::Option | TypeConstraintCommand::Options => {
                        let mut options = Vec::new();
                        for arg in &constraint.args {
                            match arg {
                                CommandArg::Literal(literal) => options.push(self.literal(
                                    literal,
                                    &data_type.ty,
                                    &scope,
                                    &constraint.source_location,
                                )),
                                CommandArg::Label(_) | CommandArg::UnitExpr(_) => {
                                    todo!("-> options naming a rule (`SUGAR.md` gap G5)")
                                }
                            }
                        }
                        data_type.predicates.push(Predicate::Options(options));
                    }
                    TypeConstraintCommand::Decimals | TypeConstraintCommand::Length => {
                        todo!("-> decimals and -> length (`SUGAR.md` gap G4)")
                    }
                    TypeConstraintCommand::Lower | TypeConstraintCommand::Upper => {
                        todo!("range constraints (`SUGAR.md` section 2)")
                    }
                    TypeConstraintCommand::Trait => todo!("-> trait (`SUGAR.md` gap G2)"),
                }
            }
            if let Some(literal) = value {
                default = Some(self.literal(literal, &data_type.ty, &scope, &data.source_location));
            }
            let term = self.builder.param(
                def,
                &name,
                data_type.ty.clone(),
                default,
                data_type.predicates.clone(),
            );
            scope.data.insert(name, (term, data_type));
        }

        // Unit scales, now that every data and rule they may read has a term.
        for (family, rows) in pending_units {
            for row in rows {
                let [CommandArg::Label(unit), CommandArg::UnitExpr(arg)] = row.args.as_slice()
                else {
                    unreachable!("BUG: the parser gives -> unit a name and a scale");
                };
                let scale = match arg {
                    UnitArg::Factor(factor) => Scale::Literal(decimal(*factor)),
                    UnitArg::Reference(reference) if reference.segments.is_empty() => {
                        match self.local(&scope, &reference.name) {
                            Some(term) => Scale::Term(term),
                            None => {
                                self.error(
                                    format!("The scale of unit '{unit}' names '{}', which is not data or a rule of this spec.", reference.name),
                                    Some(&row.source_location),
                                );
                                continue;
                            }
                        }
                    }
                    UnitArg::Reference(_) => todo!("a unit scale read from an imported spec"),
                    UnitArg::Expr(..) => todo!("compound units (`SUGAR.md` gap G1)"),
                };
                self.builder.unit(family, unit, scale);
            }
        }

        // Import arguments: one application per version the `uses` can select.
        for data in &spec.data {
            let DataValue::Import { bindings, .. } = &data.value else {
                continue;
            };
            let alias_name = &data.reference.name;
            let alias = scope.aliases[alias_name].clone();
            let key = match &alias.pin {
                Pin::Unpinned => {
                    let effective = self.effective();
                    self.builder.implicit(effective)
                }
                Pin::Date(date) => self
                    .builder
                    .term(Term::Literal(Literal::Date(core_date(date)))),
                Pin::Value(reference) => {
                    match self.reference(&scope, reference, &data.source_location) {
                        Some(term) => term,
                        None => continue,
                    }
                }
            };
            let mut applications = Vec::new();
            for &candidate in &alias.candidates {
                let target = alias.target.clone();
                let callee_def = self.scopes[&(target.clone(), candidate)].def;
                let mut args = Vec::new();
                for binding in bindings {
                    if !binding.path.segments.is_empty() {
                        todo!("a -> with path into a nested instance (`SUGAR.md` gap G6)");
                    }
                    let Some(index) = self
                        .builder
                        .program()
                        .def(callee_def)
                        .params
                        .iter()
                        .position(|param| param.name == binding.path.name)
                    else {
                        let is_rule = self.scopes[&(target.clone(), candidate)]
                            .rules
                            .contains_key(&binding.path.name);
                        self.error(
                            if is_rule {
                                format!(
                                    "'{}' of '{target}' is a rule; only data can be bound.",
                                    binding.path.name
                                )
                            } else {
                                format!("'{target}' has no data '{}'.", binding.path.name)
                            },
                            Some(&binding.source_location),
                        );
                        continue;
                    };
                    let param_type = self.builder.program().def(callee_def).params[index]
                        .ty
                        .clone();
                    let callee_units = self.scopes[&(target.clone(), candidate)].units.clone();
                    let value = match &binding.rhs {
                        UsesBindingRhs::Literal(literal) => {
                            let mut units = scope.units.clone();
                            for (name, unit) in callee_units {
                                units.entry(name).or_insert(UnitRef {
                                    owner: None,
                                    ..unit
                                });
                            }
                            self.literal_with_units(
                                literal,
                                &param_type,
                                &units,
                                &binding.source_location,
                            )
                        }
                        UsesBindingRhs::References { targets } => match targets.as_slice() {
                            [reference] => {
                                match self.reference(&scope, reference, &binding.source_location) {
                                    Some(term) => term,
                                    None => continue,
                                }
                            }
                            _ => {
                                todo!("a list slot bound to named instances (`SUGAR.md` section 3)")
                            }
                        },
                    };
                    args.push((index, value));
                }
                let provides = match &alias.pin {
                    Pin::Unpinned => Vec::new(),
                    Pin::Date(_) | Pin::Value(_) => vec![(self.effective(), key)],
                };
                let application = self
                    .builder
                    .apply_providing(callee_def, alias_name, args, provides);
                let start = starts[&target][candidate].as_ref().map(core_date);
                applications.push((start, application));
            }
            let body = match (applications.as_slice(), &alias.pin) {
                ([(_, application)], Pin::Unpinned | Pin::Date(_)) => *application,
                _ => self.builder.select(key, applications),
            };
            self.builder.define(alias.result, body);
        }

        // Rule bodies.
        for rule in &spec.rules {
            let default = self.expression(&scope, &rule.expression);
            let branches: Vec<(TermId, TermId)> = rule
                .unless_clauses
                .iter()
                .map(|clause| {
                    (
                        self.expression(&scope, &clause.condition),
                        self.expression(&scope, &clause.result),
                    )
                })
                .collect();
            let body = if branches.is_empty() {
                default
            } else {
                self.builder.choose(default, branches)
            };
            self.builder.define(scope.rules[&rule.name], body);
        }

        self.scopes.insert(version.clone(), scope);
        def
    }

    /// The units a spec sees: its own, then those of the specs it imports.
    fn units_in_scope(&self, scope: &Scope) -> BTreeMap<String, Vec<UnitRef>> {
        let mut units: BTreeMap<String, Vec<UnitRef>> = BTreeMap::new();
        for (name, unit) in &scope.units {
            units.entry(name.clone()).or_default().push(*unit);
        }
        for alias in scope.aliases.values() {
            let alias_result = &alias.result;
            for (name, unit) in &self.alias_scope(alias).units {
                let dynamic = self.builder.program().families[unit.family.0]
                    .units
                    .iter()
                    .any(|(_, scale)| matches!(scale, Scale::Term(_)));
                units.entry(name.clone()).or_default().push(UnitRef {
                    owner: if dynamic { Some(*alias_result) } else { None },
                    ..*unit
                });
            }
        }
        units
    }

    fn unit(&mut self, scope: &Scope, name: &str, source: &Source) -> Option<UnitRef> {
        let units = self.units_in_scope(scope);
        match units.get(name).map(Vec::as_slice) {
            Some([unit]) => Some(*unit),
            Some(_) => {
                self.error(
                    format!(
                        "Unit '{name}' is declared by more than one type in scope; qualify it."
                    ),
                    Some(source),
                );
                None
            }
            None => {
                self.error(format!("Unknown unit '{name}'."), Some(source));
                None
            }
        }
    }

    fn literal_type(&mut self, literal: &Value, scope: &Scope, source: &Source) -> Type {
        match literal {
            Value::Number(_) => Type::Number,
            Value::Text(_) => Type::Text,
            Value::Boolean(_) => Type::Bool,
            Value::Date(_) => Type::Date,
            Value::NumberWithUnit(_, unit) if unit == "percent" || unit == "permille" => {
                Type::Ratio
            }
            Value::NumberWithUnit(_, unit) => match self.unit(scope, unit, source) {
                Some(unit) => Type::Measure(unit.family),
                None => Type::Never,
            },
            Value::Time(_) | Value::Range(..) => {
                todo!("time values and ranges (`SUGAR.md` section 2)")
            }
        }
    }

    fn literal(
        &mut self,
        literal: &Value,
        expected: &Type,
        scope: &Scope,
        source: &Source,
    ) -> TermId {
        let units: BTreeMap<String, UnitRef> = self
            .units_in_scope(scope)
            .into_iter()
            .filter_map(|(name, units)| match units.as_slice() {
                [unit] => Some((name, *unit)),
                _ => None,
            })
            .collect();
        self.literal_with_units(literal, expected, &units, source)
    }

    fn literal_with_units(
        &mut self,
        literal: &Value,
        expected: &Type,
        units: &BTreeMap<String, UnitRef>,
        source: &Source,
    ) -> TermId {
        match literal {
            Value::Number(value) => {
                let value = decimal(*value);
                match expected {
                    Type::Ratio => self.builder.term(Term::Literal(Literal::Ratio(value))),
                    _ => self.builder.term(Term::Literal(Literal::Number(value))),
                }
            }
            Value::Text(text) => self
                .builder
                .term(Term::Literal(Literal::Text(text.clone()))),
            Value::Boolean(value) => self.builder.boolean(bool::from(value)),
            Value::Date(date) => self
                .builder
                .term(Term::Literal(Literal::Date(core_date(date)))),
            Value::NumberWithUnit(value, unit) if unit == "percent" || unit == "permille" => {
                let divisor = if unit == "percent" { 100 } else { 1_000 };
                let value = crate::rational::try_div(
                    &decimal(*value),
                    &crate::rational::rational_new(divisor, 1),
                )
                .expect("BUG: dividing by a positive integer cannot fail");
                self.builder.term(Term::Literal(Literal::Ratio(value)))
            }
            Value::NumberWithUnit(value, unit) => match units.get(unit) {
                Some(unit) => self.builder.term(Term::MeasureLiteral {
                    magnitude: decimal(*value),
                    family: unit.family,
                    unit: unit.unit,
                    owner: unit.owner,
                }),
                None => {
                    self.error(format!("Unknown unit '{unit}'."), Some(source));
                    self.builder.veto(Some("unknown unit"))
                }
            },
            Value::Time(_) | Value::Range(..) => {
                todo!("time values and ranges (`SUGAR.md` section 2)")
            }
        }
    }

    fn local(&self, scope: &Scope, name: &str) -> Option<TermId> {
        scope
            .data
            .get(name)
            .map(|(term, _)| *term)
            .or_else(|| scope.rules.get(name).copied())
            .or_else(|| scope.aliases.get(name).map(|alias| alias.result))
    }

    fn reference(
        &mut self,
        scope: &Scope,
        reference: &Reference,
        source: &Source,
    ) -> Option<TermId> {
        let path: Vec<&String> = reference
            .segments
            .iter()
            .chain(std::iter::once(&reference.name))
            .collect();
        let Some(mut term) = self.local(scope, path[0]) else {
            self.error(format!("Unknown name '{}'.", path[0]), Some(source));
            return None;
        };
        for field in &path[1..] {
            term = self.builder.project(term, field);
        }
        Some(term)
    }

    fn expression(&mut self, scope: &Scope, expression: &Expression) -> TermId {
        self.node(scope, expression.root())
    }

    fn node(&mut self, scope: &Scope, node: ExprRef<'_, ExpressionKind>) -> TermId {
        let source = node
            .source()
            .cloned()
            .expect("BUG: every parsed expression node has a source location");
        match node.kind() {
            ExpressionKind::Literal(literal) => {
                let ty = self.literal_type(literal, scope, &source);
                self.literal(literal, &ty, scope, &source)
            }
            ExpressionKind::Reference(reference) => self
                .reference(scope, reference, &source)
                .unwrap_or_else(|| self.builder.veto(Some("unknown name"))),
            ExpressionKind::Now => {
                let now = self.now();
                self.builder.implicit(now)
            }
            ExpressionKind::Logical {
                connective,
                first,
                steps,
            } => {
                let operands = std::iter::once(*first)
                    .chain(steps.iter().map(|step| step.operand))
                    .map(|id| self.node(scope, node.child(id)))
                    .collect();
                match connective {
                    LogicalConnective::And => self.builder.and(operands),
                    LogicalConnective::Or => self.builder.or(operands),
                }
            }
            ExpressionKind::Arithmetic { first, steps } => {
                let mut left = self.node(scope, node.child(*first));
                for step in steps {
                    let right = self.node(scope, node.child(step.operand));
                    let op = match step.op {
                        ArithmeticComputation::Add => Op::Add,
                        ArithmeticComputation::Subtract => Op::Sub,
                        ArithmeticComputation::Multiply => Op::Mul,
                        ArithmeticComputation::Divide => Op::Div,
                        ArithmeticComputation::Modulo => Op::Mod,
                        ArithmeticComputation::Power => Op::Pow,
                    };
                    left = self.builder.op(op, vec![left, right]);
                }
                left
            }
            ExpressionKind::Comparison(left, op, right) => {
                let left = self.node(scope, node.child(*left));
                let right = self.node(scope, node.child(*right));
                let op = match op {
                    ComparisonComputation::GreaterThan => Op::Gt,
                    ComparisonComputation::LessThan => Op::Lt,
                    ComparisonComputation::GreaterThanOrEqual => Op::Ge,
                    ComparisonComputation::LessThanOrEqual => Op::Le,
                    ComparisonComputation::Is => Op::Is,
                    ComparisonComputation::IsNot => Op::IsNot,
                };
                self.builder.op(op, vec![left, right])
            }
            ExpressionKind::UnitConversion(operand, target) => match target {
                ConversionTarget::Unit { unit_name }
                    if unit_name == "percent" || unit_name == "permille" =>
                {
                    let operand = self.node(scope, node.child(*operand));
                    self.builder.op(Op::ToRatio, vec![operand])
                }
                ConversionTarget::Unit { unit_name } => {
                    let operand = self.node(scope, node.child(*operand));
                    match self.unit(scope, unit_name, &source) {
                        Some(unit) => self.builder.as_unit(operand, unit.family, unit.unit),
                        None => self.builder.veto(Some("unknown unit")),
                    }
                }
                ConversionTarget::Type(ConversionTypeKind::Number) => {
                    match node.child(*operand).kind() {
                        ExpressionKind::UnitConversion(
                            inner,
                            ConversionTarget::Unit { unit_name },
                        ) => {
                            let inner = self.node(scope, node.child(*inner));
                            match self.unit(scope, unit_name, &source) {
                                Some(unit) => self.builder.in_unit(inner, unit.family, unit.unit),
                                None => self.builder.veto(Some("unknown unit")),
                            }
                        }
                        ExpressionKind::Literal(Value::NumberWithUnit(_, unit_name))
                            if unit_name != "percent" && unit_name != "permille" =>
                        {
                            let literal = self.node(scope, node.child(*operand));
                            match self.unit(scope, unit_name, &source) {
                                Some(unit) => self.builder.in_unit(literal, unit.family, unit.unit),
                                None => self.builder.veto(Some("unknown unit")),
                            }
                        }
                        _ => todo!("`as number` other than after a unit"),
                    }
                }
                ConversionTarget::Type(_) => todo!("conversions to types other than number"),
            },
            ExpressionKind::LogicalNegation(operand, _) => {
                let operand = self.node(scope, node.child(*operand));
                self.builder.op(Op::Not, vec![operand])
            }
            ExpressionKind::MathematicalComputation(MathematicalComputation::Abs, operand) => {
                let operand = self.node(scope, node.child(*operand));
                self.builder.op(Op::Abs, vec![operand])
            }
            ExpressionKind::MathematicalComputation(..) => {
                todo!("sqrt, sin and the other approximate functions (`SUGAR.md` section 6)")
            }
            ExpressionKind::Veto(veto) => self.builder.veto(veto.message.as_deref()),
            ExpressionKind::ResultIsVeto(operand) => {
                let operand = self.node(scope, node.child(*operand));
                self.builder.is_veto(operand)
            }
            ExpressionKind::StepRounding {
                operand,
                mode,
                step,
            } => {
                let operand = self.node(scope, node.child(*operand));
                let step = step.map(|step| self.node(scope, node.child(step)));
                let mode = match mode {
                    AstRounding::Round => RoundingMode::Round,
                    AstRounding::Floor => RoundingMode::Floor,
                    AstRounding::Ceil => RoundingMode::Ceil,
                };
                self.builder.round(mode, operand, step)
            }
            ExpressionKind::Member { base, path } => {
                let mut term = self.node(scope, node.child(*base));
                for field in path.segments.iter().chain(std::iter::once(&path.name)) {
                    term = self.builder.project(term, field);
                }
                term
            }
            ExpressionKind::DateRelative(..)
            | ExpressionKind::DateCalendar(..)
            | ExpressionKind::PastFutureRange(..) => {
                todo!("date windows relative to now (`SUGAR.md` section 6)")
            }
            ExpressionKind::RangeLiteral(..)
            | ExpressionKind::RangeContainment(..)
            | ExpressionKind::RangeBound(..) => todo!("ranges (`SUGAR.md` section 6)"),
            ExpressionKind::ListType { .. }
            | ExpressionKind::ListCommand { .. }
            | ExpressionKind::ImplicitRowValue => todo!("list expressions (`SUGAR.md` section 6)"),
        }
    }
}
