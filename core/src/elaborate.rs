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
use crate::literal_keys::literal_key_errors;
use crate::literals::{DateGranularity, DateTimeValue, Value};
use crate::parsing::arena::ExprRef;
use crate::parsing::ast::{
    ArithmeticComputation, CommandArg, ComparisonComputation, ConversionTarget, ConversionTypeKind,
    DataValue, Expression, ExpressionKind, InstanceListRow, LemmaSpec, ListCommand, ListPredicate,
    ListWithRows, LogicalConnective, MathematicalComputation, ParentType, PrimitiveKind, Reference,
    RoundingMode as AstRounding, TypeConstraintCommand, UnitArg, UsesBindingRhs, WithRhs,
};
use crate::parsing::source::Source;
use crate::parsing::ParseResult;
use crate::rational::{decimal_to_rational, RationalInteger};
use crate::term::{
    DefId, FamilyId, FamilyKind, FoldKind, ImplicitId, Literal, MathFunction, Op, Predicate,
    ProgramBuilder, RoundingMode, Scale, Term, TermId, Type, UnitOwner,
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
                    start
                        .in_zone(request_zone)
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

/// The standard library the engine embeds, copied from `engine/src/lemma/units.lemma.std`.
const UNITS_LEMMA: &str = include_str!("lemma/units.lemma.std");

/// The rows of a list term written out in the source: the elements of list literals,
/// through appends. Rows of any other list term are known only at evaluation.
fn literal_rows(program: &crate::term::Program, list: TermId) -> Vec<TermId> {
    match program.term(list) {
        Term::ListLiteral(elements) => elements.clone(),
        Term::Append { left, right } => {
            let mut rows = literal_rows(program, *left);
            rows.extend(literal_rows(program, *right));
            rows
        }
        _ => Vec::new(),
    }
}

/// A spec's key: its name, qualified by its repository outside the default one.
fn spec_key(repository: Option<&str>, name: &str) -> String {
    match repository {
        None => name.to_string(),
        Some(repository) => format!("{repository} {name}"),
    }
}

/// The key of the spec a `uses` names: in the repository it qualifies, else in the importer's.
fn target_key(
    repositories: &BTreeMap<String, Option<String>>,
    importer: &str,
    spec_ref: &crate::parsing::ast::SpecRef,
) -> String {
    let repository = match &spec_ref.repository {
        Some(qualifier) => Some(qualifier.name.clone()),
        None => repositories[importer].clone(),
    };
    spec_key(repository.as_deref(), &spec_ref.name)
}

/// A spec's own names (data, `uses` aliases and rules) are one namespace: a name
/// declared twice is an error at its second declaration.
fn duplicate_names(spec: &LemmaSpec) -> Vec<Error> {
    let mut seen: HashMap<&str, &'static str> = HashMap::new();
    let mut errors = Vec::new();
    let data = spec
        .data
        .iter()
        .filter(|data| data.reference.segments.is_empty())
        .map(|data| {
            let kind = match data.value {
                DataValue::Import { .. } => "a 'uses' alias",
                _ => "data",
            };
            (data.reference.name.as_str(), kind, &data.source_location)
        });
    let rules = spec
        .rules
        .iter()
        .map(|rule| (rule.name.as_str(), "a rule", &rule.source_location));
    for (name, kind, source) in data.chain(rules) {
        match seen.get(name) {
            Some(earlier) => errors.push(Error::validation(
                format!(
                    "The name '{name}' is declared as {kind} but is already used for {earlier} in spec '{}'.",
                    spec.name
                ),
                Some(source.clone()),
                None::<String>,
            )),
            None => {
                seen.insert(name, kind);
            }
        }
    }
    errors
}

pub fn elaborate(parsed: &ParseResult) -> Result<Elaborated, Vec<Error>> {
    let stdlib = crate::parsing::parse(
        UNITS_LEMMA,
        crate::parsing::source::SourceType::Dependency("lemma".to_string()),
        &crate::limits::ResourceLimits::default(),
    )
    .expect("BUG: the embedded standard library parses");
    let mut by_name: BTreeMap<String, Vec<&LemmaSpec>> = BTreeMap::new();
    let mut repositories: BTreeMap<String, Option<String>> = BTreeMap::new();
    for (repository, specs) in parsed.repositories.iter().chain(stdlib.repositories.iter()) {
        for spec in specs {
            let key = spec_key(repository.name.as_deref(), &spec.name);
            repositories.insert(key.clone(), repository.name.clone());
            by_name.entry(key).or_default().push(spec);
        }
    }
    let mut errors = Vec::new();
    for spec in by_name.values().flatten() {
        errors.extend(duplicate_names(spec));
    }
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
    let order = dependency_order(&by_name, &starts, &repositories)?;
    let mut elaborator = Elaborator {
        builder: ProgramBuilder::new(),
        scopes: HashMap::new(),
        now: None,
        effective: None,
        errors: Vec::new(),
        rows: Vec::new(),
        key_checks: Vec::new(),
    };
    let mut versions: BTreeMap<String, Vec<(Option<Date>, DefId)>> = BTreeMap::new();
    let mut rules = BTreeMap::new();
    for version in order {
        let spec = by_name[&version.0][version.1];
        let def = elaborator.spec(spec, &version, &starts, &repositories);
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
    // The literal keys are compared once every key has its field's type: a key of
    // another type is a type error, which the check above reports.
    let key_errors: Vec<Error> = elaborator
        .key_checks
        .iter()
        .flat_map(|pending| {
            literal_key_errors(
                &checked.program,
                &pending.list,
                &pending.rows,
                pending.added,
                &pending.fields,
            )
            .into_iter()
            .map(|message| Error::validation(message, Some(pending.source.clone()), None::<String>))
        })
        .collect();
    if !key_errors.is_empty() {
        return Err(key_errors);
    }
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
    repositories: &BTreeMap<String, Option<String>>,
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
                let target = &target_key(repositories, name, spec_ref);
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
/// What a `-> with` field value is elaborated against: the field's type, the
/// units that size its literals, and where it is written.
#[derive(Clone, Copy)]
struct RowField<'a> {
    expected: &'a Type,
    units: &'a BTreeMap<String, UnitRef>,
    source: &'a Source,
}

#[derive(Clone, Copy)]
struct UnitRef {
    family: FamilyId,
    unit: usize,
    owner: UnitOwner,
}

/// The type a data declaration gives: what a parameter of it holds, the
/// refinements it carries, and for a measure of a dynamic family declared by
/// another spec, the `uses` instance its type was named through (its origin).
#[derive(Clone)]
struct DataType {
    ty: Type,
    predicates: Vec<Predicate>,
    origin: Option<TermId>,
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
    /// What the list-valued data and rules hold.
    lists: BTreeMap<String, ListInfo>,
}

/// Where the rows of an instance list come from: another spec's version, or the
/// spec being elaborated (a self-list).
#[derive(Clone, PartialEq, Eq)]
enum RowScope {
    Own,
    Version(Version),
}

/// What a list holds: the rows' spec for an instance list, and its key fields.
#[derive(Clone)]
struct ListInfo {
    row: Option<(DefId, RowScope)>,
    key: Option<Vec<String>>,
}

/// The row in scope inside a list command's argument (`SUGAR.md` section 6).
#[derive(Clone)]
struct RowContext {
    binder: TermId,
    row: Option<(DefId, RowScope)>,
    /// The list's own name, which qualifies a row field (`components.quantity`).
    list_name: Option<String>,
}

struct Elaborator {
    builder: ProgramBuilder,
    scopes: HashMap<Version, Scope>,
    now: Option<ImplicitId>,
    effective: Option<ImplicitId>,
    errors: Vec<Error>,
    rows: Vec<RowContext>,
    /// The literal key checks of keyed list literals, run after type checking.
    key_checks: Vec<KeyCheck>,
}

/// A keyed list literal whose literal keys are compared (`CORE.md` 6.5): the rows
/// from position `added` on against all rows before them.
struct KeyCheck {
    list: String,
    rows: Vec<TermId>,
    added: usize,
    fields: Vec<String>,
    source: Source,
}

/// The `uses` instance a type is named through, as in `pricing.money`, directly or
/// as the element of a range or a list.
fn named_through(base: &ParentType, scope: &Scope) -> Option<TermId> {
    match base {
        ParentType::Qualified { spec_alias, .. } => {
            scope.aliases.get(spec_alias).map(|alias| alias.result)
        }
        ParentType::Ranged { inner } | ParentType::List { inner } => named_through(inner, scope),
        ParentType::Primitive { .. } | ParentType::Custom { .. } => None,
    }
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
        repositories: &BTreeMap<String, Option<String>>,
    ) -> DefId {
        let from = starts[&version.0][version.1].clone();
        let to = starts[&version.0].get(version.1 + 1).cloned().flatten();
        let def = self.builder.def(&match &from {
            None => version.0.clone(),
            Some(date) => format!("{} {date}", version.0),
        });
        let mut scope = Scope {
            def,
            data: BTreeMap::new(),
            rules: BTreeMap::new(),
            aliases: BTreeMap::new(),
            units: BTreeMap::new(),
            lists: BTreeMap::new(),
        };
        let mut pending_lists = Vec::new();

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
                let target = target_key(repositories, &version.0, spec_ref);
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
            let name = data.reference.name.clone();
            let constraints = constraints.clone().unwrap_or_default();
            let unit_rows: Vec<_> = constraints
                .iter()
                .filter(|constraint| constraint.command == TypeConstraintCommand::Unit)
                .collect();
            let mut data_type = match (base, value) {
                (Some(ParentType::Primitive { primitive }), _) => {
                    match primitive {
                        PrimitiveKind::Boolean => DataType {
                            ty: Type::Bool,
                            predicates: Vec::new(),
                            origin: None,
                        },
                        PrimitiveKind::Number => DataType {
                            ty: Type::Number,
                            predicates: Vec::new(),
                            origin: None,
                        },
                        PrimitiveKind::Text => DataType {
                            ty: Type::Text,
                            predicates: Vec::new(),
                            origin: None,
                        },
                        PrimitiveKind::Date => DataType {
                            ty: Type::Date,
                            predicates: Vec::new(),
                            origin: None,
                        },
                        PrimitiveKind::Ratio => DataType {
                            ty: Type::Ratio,
                            predicates: Vec::new(),
                            origin: None,
                        },
                        PrimitiveKind::Measure => {
                            let family = self.builder.family(def);
                            DataType {
                                ty: Type::Measure(family),
                                predicates: Vec::new(),
                                origin: None,
                            }
                        }
                        PrimitiveKind::Time => DataType {
                            ty: Type::Time,
                            predicates: Vec::new(),
                            origin: None,
                        },
                        PrimitiveKind::NumberRange
                        | PrimitiveKind::RatioRange
                        | PrimitiveKind::DateRange
                        | PrimitiveKind::TimeRange
                        | PrimitiveKind::MeasureRange => {
                            let element = match primitive {
                                PrimitiveKind::NumberRange => PrimitiveKind::Number,
                                PrimitiveKind::RatioRange => PrimitiveKind::Ratio,
                                PrimitiveKind::DateRange => PrimitiveKind::Date,
                                PrimitiveKind::TimeRange => PrimitiveKind::Time,
                                _ => PrimitiveKind::Measure,
                            };
                            DataType {
                                ty: Type::Range(Box::new(self.range_element(element, def).expect(
                                    "BUG: the element of a primitive range kind is ordered",
                                ))),
                                predicates: Vec::new(),
                                origin: None,
                            }
                        }
                    }
                }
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
                (Some(ParentType::Ranged { inner }), _) => {
                    let element = match inner.as_ref() {
                        ParentType::Custom { name: element } => scope
                            .data
                            .get(element)
                            .map(|(_, data_type)| data_type.ty.clone()),
                        ParentType::Qualified { spec_alias, inner } => {
                            match (scope.aliases.get(spec_alias), inner.as_ref()) {
                                (Some(alias), ParentType::Custom { name: field }) => self
                                    .alias_scope(alias)
                                    .data
                                    .get(field)
                                    .map(|(_, data_type)| data_type.ty.clone()),
                                _ => None,
                            }
                        }
                        ParentType::Primitive { primitive } => {
                            match self.range_element(*primitive, def) {
                                Some(element) => Some(element),
                                None => {
                                    self.error(
                                        format!(
                                            "The range '{name}' is of {primitive}, which has no order; a range is of number, ratio, measure, date or time."
                                        ),
                                        Some(&data.source_location),
                                    );
                                    continue;
                                }
                            }
                        }
                        ParentType::Ranged { .. } | ParentType::List { .. } => {
                            todo!("ranges of nested element types")
                        }
                    };
                    match element {
                        Some(element) => DataType {
                            ty: Type::Range(Box::new(element)),
                            predicates: Vec::new(),
                            origin: None,
                        },
                        None => {
                            self.error(
                                format!("The element type of the range '{name}' is not declared."),
                                Some(&data.source_location),
                            );
                            continue;
                        }
                    }
                }
                (Some(ParentType::List { inner }), _) => {
                    let element = match inner.as_ref() {
                        ParentType::Custom { name: element } if element == &spec.name => {
                            Some((def, RowScope::Own))
                        }
                        ParentType::Custom { name: element }
                            if scope.aliases.contains_key(element) =>
                        {
                            let alias = scope.aliases[element].clone();
                            if alias.candidates.len() > 1 {
                                todo!("an instance list of a spec with several versions in force");
                            }
                            let version = (alias.target.clone(), alias.candidates[0]);
                            Some((self.scopes[&version].def, RowScope::Version(version)))
                        }
                        _ => None,
                    };
                    match element {
                        Some((row_def, row_scope)) => {
                            scope.lists.insert(
                                name.clone(),
                                ListInfo {
                                    row: Some((row_def, row_scope)),
                                    key: list.as_ref().and_then(|body| {
                                        body.key.as_ref().map(|key| {
                                            key.fields
                                                .iter()
                                                .map(|field| field.name.clone())
                                                .collect()
                                        })
                                    }),
                                },
                            );
                            DataType {
                                ty: Type::List(Box::new(Type::Instance(row_def))),
                                predicates: Vec::new(),
                                origin: None,
                            }
                        }
                        None => {
                            let element_type = match inner.as_ref() {
                                ParentType::Primitive { primitive } => match primitive {
                                    PrimitiveKind::Boolean => Type::Bool,
                                    PrimitiveKind::Number => Type::Number,
                                    PrimitiveKind::Text => Type::Text,
                                    PrimitiveKind::Date => Type::Date,
                                    PrimitiveKind::Ratio => Type::Ratio,
                                    _ => todo!(
                                        "lists of measures without a named type, times and ranges"
                                    ),
                                },
                                ParentType::Custom { name: element } => {
                                    match scope.data.get(element) {
                                        Some((_, element_type)) => element_type.ty.clone(),
                                        None => {
                                            self.error(
                                            format!("'{element}' is not a type or a spec for the list '{name}'."),
                                            Some(&data.source_location),
                                        );
                                            continue;
                                        }
                                    }
                                }
                                ParentType::Qualified { spec_alias, inner } => {
                                    let ParentType::Custom { name: field } = inner.as_ref() else {
                                        todo!("qualified primitive list element types");
                                    };
                                    let Some(alias) = scope.aliases.get(spec_alias) else {
                                        self.error(
                                            format!(
                                                "'{spec_alias}' is not a uses alias of this spec."
                                            ),
                                            Some(&data.source_location),
                                        );
                                        continue;
                                    };
                                    match self.alias_scope(alias).data.get(field) {
                                        Some((_, element_type)) => element_type.ty.clone(),
                                        None => {
                                            self.error(
                                                format!(
                                                    "'{spec_alias}' has no data '{field}' to list."
                                                ),
                                                Some(&data.source_location),
                                            );
                                            continue;
                                        }
                                    }
                                }
                                ParentType::Ranged { .. } | ParentType::List { .. } => {
                                    todo!("lists of ranges and nested lists")
                                }
                            };
                            scope.lists.insert(
                                name.clone(),
                                ListInfo {
                                    row: None,
                                    key: None,
                                },
                            );
                            DataType {
                                ty: Type::List(Box::new(element_type)),
                                predicates: Vec::new(),
                                origin: None,
                            }
                        }
                    }
                }
                (None, Some(literal)) => DataType {
                    ty: self.literal_type(literal, &scope, &data.source_location),
                    predicates: Vec::new(),
                    origin: None,
                },
                (None, None) => {
                    unreachable!("BUG: the parser gives every data declaration a type or a value")
                }
            };
            // A type named through a `uses` instance is sized by that instance, as is a
            // value written in one of its units (`CORE.md` 6.3).
            let named_through = match (base, value) {
                (Some(base), _) => named_through(base, &scope),
                (None, Some(literal)) => self.literal_owner(literal, &scope),
                (None, None) => None,
            };
            let foreign_dynamic =
                crate::check::measure_family(&data_type.ty).is_some_and(|family| {
                    let family = &self.builder.program().families[family.0];
                    family.owner != def && !family.is_static()
                });
            // A type read from an imported spec drops that spec's own origin.
            if named_through.is_some() {
                data_type.origin = named_through.filter(|_| foreign_dynamic);
            }
            if !unit_rows.is_empty() && matches!(data_type.ty, Type::Range(_)) {
                self.error(
                    format!(
                        "The range '{name}' takes no unit rows: declare the units on a measure type and write `<type> range`."
                    ),
                    Some(&data.source_location),
                );
                continue;
            }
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
                            owner: UnitOwner::Scope,
                        },
                    );
                }
            }
            let mut default = None;
            let mut own_options = None;
            for constraint in &constraints {
                match constraint.command {
                    TypeConstraintCommand::Unit
                    | TypeConstraintCommand::Help
                    | TypeConstraintCommand::Suggest => {}
                    TypeConstraintCommand::With if matches!(data_type.ty, Type::List(_)) => {
                        let Type::List(element) = data_type.ty.clone() else {
                            unreachable!("BUG: matched a list type");
                        };
                        let mut values = Vec::new();
                        for arg in &constraint.args {
                            let CommandArg::Literal(literal) = arg else {
                                todo!("-> with rows of a value list that are not literals");
                            };
                            values.push(self.literal(
                                literal,
                                &element,
                                &scope,
                                &constraint.source_location,
                            ));
                        }
                        let previous = match default {
                            Some(previous) => match self.builder.program().term(previous).clone() {
                                Term::ListLiteral(elements) => elements,
                                _ => unreachable!("BUG: a value list default is a list literal"),
                            },
                            None => Vec::new(),
                        };
                        default = Some(
                            self.builder
                                .list(previous.into_iter().chain(values).collect()),
                        );
                    }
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
                    // The span minimum and maximum of a range (`CORE.md` 4.3).
                    TypeConstraintCommand::Minimum | TypeConstraintCommand::Maximum
                        if matches!(data_type.ty, Type::Range(_)) =>
                    {
                        todo!("range constraints (`SUGAR.md` section 2)")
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
                        // Every `-> option` and `-> options` row of one declaration adds to
                        // one set (`cli/documentation/reference/readme.md`, data commands).
                        match own_options {
                            Some(index) => match &mut data_type.predicates[index] {
                                Predicate::Options(existing) => existing.extend(options),
                                _ => unreachable!("BUG: own_options indexes an options predicate"),
                            },
                            None => {
                                own_options = Some(data_type.predicates.len());
                                data_type.predicates.push(Predicate::Options(options));
                            }
                        }
                    }
                    TypeConstraintCommand::Decimals | TypeConstraintCommand::Length => {
                        todo!("-> decimals and -> length (`SUGAR.md` gap G4)")
                    }
                    TypeConstraintCommand::Lower | TypeConstraintCommand::Upper => {
                        todo!("range constraints (`SUGAR.md` section 2)")
                    }
                    TypeConstraintCommand::Trait => {
                        let Type::Measure(family) = data_type.ty else {
                            self.error(
                                "-> trait applies to a measure type.".to_string(),
                                Some(&constraint.source_location),
                            );
                            continue;
                        };
                        let kind = match constraint.args.as_slice() {
                            [CommandArg::Label(kind)] if kind == "duration" => FamilyKind::Duration,
                            [CommandArg::Label(kind)] if kind == "calendar" => FamilyKind::Calendar,
                            _ => {
                                self.error(
                                    "-> trait takes duration or calendar.".to_string(),
                                    Some(&constraint.source_location),
                                );
                                continue;
                            }
                        };
                        self.builder.family_kind(family, kind);
                    }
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
            if let Some(origin) = data_type.origin {
                self.builder.param_origin(term, origin);
            }
            if let (
                Some(body),
                Some(ListInfo {
                    row: Some((row_def, _)),
                    ..
                }),
            ) = (list, scope.lists.get(&name))
            {
                pending_lists.push((
                    term,
                    *row_def,
                    name.clone(),
                    body.clone(),
                    data.source_location.clone(),
                ));
            }
            scope.data.insert(name, (term, data_type));
        }

        // Unit scales and dimensions, now that every data and rule a scale may read has
        // a term. A compound unit may name a unit declared later in the spec, so compound
        // scales are resolved in dependency order.
        enum UnitScale {
            Literal(RationalInteger),
            Term(TermId),
            Compound(Decimal, Vec<crate::parsing::ast::UnitFactor>),
        }
        let mut rows: Vec<(FamilyId, String, UnitScale, Source)> = Vec::new();
        for (family, family_rows) in &pending_units {
            for row in family_rows {
                let [CommandArg::Label(unit), CommandArg::UnitExpr(arg)] = row.args.as_slice()
                else {
                    unreachable!("BUG: the parser gives -> unit a name and a scale");
                };
                let scale = match arg {
                    UnitArg::Factor(factor) => UnitScale::Literal(decimal(*factor)),
                    UnitArg::Reference(reference) if reference.segments.is_empty() => {
                        match self.local(&scope, &reference.name) {
                            Some(term) => UnitScale::Term(term),
                            None => UnitScale::Compound(
                                Decimal::ONE,
                                vec![crate::parsing::ast::UnitFactor {
                                    measure_ref: reference.name.clone(),
                                    exp: 1,
                                }],
                            ),
                        }
                    }
                    UnitArg::Reference(_) => todo!("a unit scale read from an imported spec"),
                    UnitArg::Expr(prefix, factors) => UnitScale::Compound(*prefix, factors.clone()),
                };
                rows.push((*family, unit.clone(), scale, row.source_location.clone()));
            }
        }
        let pending_families: Vec<FamilyId> =
            pending_units.iter().map(|(family, _)| *family).collect();
        let compound_families: std::collections::BTreeSet<FamilyId> = rows
            .iter()
            .filter(|(_, _, scale, _)| matches!(scale, UnitScale::Compound(..)))
            .map(|(family, ..)| *family)
            .collect();
        let units_in_scope = self.units_in_scope(&scope);
        let mut resolved: Vec<Option<RationalInteger>> = rows
            .iter()
            .map(|(_, _, scale, _)| match scale {
                UnitScale::Literal(factor) => Some(factor.clone()),
                UnitScale::Term(_) | UnitScale::Compound(..) => None,
            })
            .collect();
        let mut dimensions: BTreeMap<FamilyId, crate::term::Dimension> = BTreeMap::new();
        let mut unit_errors = Vec::new();
        loop {
            let mut progress = false;
            for index in 0..rows.len() {
                let (family, unit_name, UnitScale::Compound(prefix, factors), source) =
                    &rows[index]
                else {
                    continue;
                };
                if resolved[index].is_some() {
                    continue;
                }
                let mut scale = decimal(*prefix);
                let mut dimension = crate::term::Dimension::new();
                let mut ready = true;
                for factor in factors {
                    let Some([unit]) = units_in_scope.get(&factor.measure_ref).map(Vec::as_slice)
                    else {
                        unit_errors.push((format!("Unit '{}' in the definition of '{unit_name}' is unknown or ambiguous.", factor.measure_ref), source.clone()));
                        ready = false;
                        break;
                    };
                    let (factor_scale, factor_dimension) =
                        if pending_families.contains(&unit.family) {
                            let position = rows
                                .iter()
                                .enumerate()
                                .filter(|(_, row)| row.0 == unit.family)
                                .nth(unit.unit)
                                .map(|(position, _)| position)
                                .expect("BUG: a unit in scope has a row");
                            let dimension = if compound_families.contains(&unit.family) {
                                dimensions.get(&unit.family).cloned()
                            } else {
                                Some(crate::term::Dimension::from([(unit.family, 1)]))
                            };
                            match (&resolved[position], dimension, &rows[position].2) {
                                (_, _, UnitScale::Term(_)) => {
                                    todo!("a compound unit with a factor whose scale is dynamic")
                                }
                                (Some(factor_scale), Some(dimension), _) => {
                                    (factor_scale.clone(), dimension)
                                }
                                _ => {
                                    ready = false;
                                    break;
                                }
                            }
                        } else {
                            let family = &self.builder.program().families[unit.family.0];
                            match &family.units[unit.unit].1 {
                                Scale::Literal(factor_scale) => {
                                    (factor_scale.clone(), family.dimension.clone())
                                }
                                Scale::Term(_) => {
                                    todo!("a compound unit with a factor whose scale is dynamic")
                                }
                            }
                        };
                    for (base, exponent) in &factor_dimension {
                        let entry = dimension.entry(*base).or_insert(0);
                        *entry += exponent * factor.exp;
                        if *entry == 0 {
                            dimension.remove(base);
                        }
                    }
                    for _ in 0..factor.exp.unsigned_abs() {
                        scale = if factor.exp > 0 {
                            crate::rational::try_mul(&scale, &factor_scale)
                        } else {
                            crate::rational::try_div(&scale, &factor_scale)
                        }
                        .expect("BUG: a product of positive literal scales is a rational");
                    }
                }
                if !ready {
                    continue;
                }
                match dimensions.get(family) {
                    Some(existing) if existing != &dimension => {
                        unit_errors.push((format!("Unit '{unit_name}' has another dimension than the other units of its type."), source.clone()));
                    }
                    _ => {
                        dimensions.insert(*family, dimension);
                    }
                }
                resolved[index] = Some(scale);
                progress = true;
            }
            if !progress {
                break;
            }
        }
        for (index, (_, unit_name, scale, source)) in rows.iter().enumerate() {
            if matches!(scale, UnitScale::Compound(..))
                && resolved[index].is_none()
                && unit_errors.is_empty()
            {
                unit_errors.push((
                    format!(
                        "Unit '{unit_name}' is defined through units that are defined through it."
                    ),
                    source.clone(),
                ));
            }
        }
        unit_errors.dedup();
        for (message, source) in unit_errors {
            self.error(message, Some(&source));
        }
        for (index, (family, unit_name, scale, _)) in rows.into_iter().enumerate() {
            let scale = match scale {
                UnitScale::Term(term) => Scale::Term(term),
                UnitScale::Literal(_) | UnitScale::Compound(..) => match resolved[index].take() {
                    Some(factor) => Scale::Literal(factor),
                    None => continue,
                },
            };
            self.builder.unit(family, &unit_name, scale);
        }
        for (family, dimension) in dimensions {
            self.builder.family_dimension(family, dimension);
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
                                    owner: UnitOwner::Callee,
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

        // Instance list rows: applications named by their row path, `staff.1`.
        for (param, row_def, name, body, source) in pending_lists {
            let mut rows = Vec::new();
            for row in &body.rows {
                let InstanceListRow::Fields { bindings, .. } = row else {
                    todo!("instance list rows that copy named instances (`SUGAR.md` section 3)");
                };
                let mut args = Vec::new();
                for binding in bindings {
                    if !binding.path.segments.is_empty() {
                        todo!(
                            "a row binding with a path into a nested instance (`SUGAR.md` gap G6)"
                        );
                    }
                    let Some(index) = self
                        .builder
                        .program()
                        .def(row_def)
                        .params
                        .iter()
                        .position(|param| param.name == binding.path.name)
                    else {
                        self.error(
                            format!("The rows of '{name}' have no data '{}'.", binding.path.name),
                            Some(&binding.source_location),
                        );
                        continue;
                    };
                    let param_type = self.builder.program().def(row_def).params[index].ty.clone();
                    let value = match &binding.rhs {
                        WithRhs::Literal(literal) => {
                            let units = self.row_literal_units(&scope, row_def);
                            self.literal_with_units(
                                literal,
                                &param_type,
                                &units,
                                &binding.source_location,
                            )
                        }
                        WithRhs::Reference { target } => {
                            match self.reference(&scope, target, &binding.source_location) {
                                Some(term) => term,
                                None => continue,
                            }
                        }
                    };
                    args.push((index, value));
                }
                let row_name = format!("{name}.{}", rows.len() + 1);
                rows.push(self.builder.apply(row_def, &row_name, args));
            }
            if rows.is_empty() {
                self.error(
                    format!("The list '{name}' has a body without rows."),
                    Some(&source),
                );
            }
            if let Some(fields) = scope.lists.get(&name).and_then(|info| info.key.clone()) {
                self.literal_keys(&name, &rows, 0, &fields, &source);
            }
            let default = self.builder.list(rows);
            self.builder.set_default(param, default);
        }

        // What list-valued rules hold, for the row scope of the commands that read them.
        let mut rule_lists = BTreeMap::new();
        for rule in &spec.rules {
            if let Some(info) = self.list_info(
                &scope,
                &rule_lists,
                Some(spec),
                rule.expression.root(),
                &mut Vec::new(),
            ) {
                rule_lists.insert(rule.name.clone(), info);
            }
        }
        scope.lists.extend(rule_lists);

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
                    owner: if dynamic {
                        UnitOwner::Term(*alias_result)
                    } else {
                        UnitOwner::Scope
                    },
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

    /// The instance that sizes a literal written in an imported unit with a dynamic scale.
    fn literal_owner(&self, literal: &Value, scope: &Scope) -> Option<TermId> {
        match literal {
            Value::NumberWithUnit(_, unit) => {
                match self.units_in_scope(scope).get(unit).map(Vec::as_slice) {
                    Some(
                        [UnitRef {
                            owner: UnitOwner::Term(owner),
                            ..
                        }],
                    ) => Some(*owner),
                    _ => None,
                }
            }
            Value::Range(low, _) => self.literal_owner(low, scope),
            _ => None,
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
            Value::Time(_) => Type::Time,
            Value::Range(low, _) => Type::Range(Box::new(self.literal_type(low, scope, source))),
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
            Value::Time(time) => {
                self.builder
                    .term(Term::Literal(Literal::Time(crate::date::Time {
                        hour: u32::from(time.hour),
                        minute: u32::from(time.minute),
                        second: u32::from(time.second),
                        microsecond: time.microsecond,
                        offset_minutes: time
                            .timezone
                            .as_ref()
                            .map(|zone| i32::from(zone.offset_minutes)),
                    })))
            }
            Value::Range(low, high) => {
                let element = match expected {
                    Type::Range(element) => (**element).clone(),
                    other => other.clone(),
                };
                let low = self.literal_with_units(low, &element, units, source);
                let high = self.literal_with_units(high, &element, units, source);
                self.builder.op(Op::RangeOf, vec![low, high])
            }
        }
    }

    /// A `-> with` field value: a literal, and each literal end of a range
    /// `a...b`, is sized by the row instance it binds (`CORE.md` 6.3, D4 of the
    /// range design), as a literal row of a data list is. Any other value is an
    /// argument of the rule's scope.
    fn row_field(
        &mut self,
        scope: &Scope,
        node: ExprRef<'_, ExpressionKind>,
        field: &RowField<'_>,
    ) -> TermId {
        match node.kind() {
            ExpressionKind::Literal(literal) => {
                self.literal_with_units(literal, field.expected, field.units, field.source)
            }
            ExpressionKind::RangeLiteral(low, high) => {
                let element = match field.expected {
                    Type::Range(element) => (**element).clone(),
                    other => other.clone(),
                };
                let ends = RowField {
                    expected: &element,
                    ..*field
                };
                let low = self.row_field(scope, node.child(*low), &ends);
                let high = self.row_field(scope, node.child(*high), &ends);
                self.builder.op(Op::RangeOf, vec![low, high])
            }
            _ => self.node(scope, node),
        }
    }

    /// Units for a row's literal fields: the row spec's own, then the importer's.
    /// A literal in a row is sized by the row instance it binds (`CORE.md` 6.3).
    fn row_literal_units(&self, scope: &Scope, row_def: DefId) -> BTreeMap<String, UnitRef> {
        // The rows of a self-list are instances of the spec being elaborated.
        let row_units = match self
            .scopes
            .values()
            .find(|candidate| candidate.def == row_def)
        {
            Some(row) => &row.units,
            None => &scope.units,
        };
        let mut units: BTreeMap<String, UnitRef> = row_units
            .iter()
            .map(|(name, unit)| {
                (
                    name.clone(),
                    UnitRef {
                        owner: UnitOwner::Callee,
                        ..*unit
                    },
                )
            })
            .collect();
        for (name, unit) in self.units_in_scope(scope) {
            if let [unit] = unit.as_slice() {
                units.entry(name).or_insert(*unit);
            }
        }
        units
    }

    /// What a list expression holds, read from its shape: the data or rule it names,
    /// or the list a command passes on.
    fn list_info(
        &self,
        scope: &Scope,
        rule_lists: &BTreeMap<String, ListInfo>,
        spec: Option<&LemmaSpec>,
        node: ExprRef<'_, ExpressionKind>,
        visiting: &mut Vec<String>,
    ) -> Option<ListInfo> {
        match node.kind() {
            ExpressionKind::Reference(reference) if reference.segments.is_empty() => {
                let name = &reference.name;
                if let Some(info) = scope.lists.get(name).or_else(|| rule_lists.get(name)) {
                    return Some(info.clone());
                }
                if visiting.contains(name) {
                    return None;
                }
                let rule = spec?.rules.iter().find(|rule| &rule.name == name)?;
                visiting.push(name.clone());
                let info =
                    self.list_info(scope, rule_lists, spec, rule.expression.root(), visiting);
                visiting.pop();
                info
            }
            ExpressionKind::Reference(reference) => {
                let [alias] = reference.segments.as_slice() else {
                    return None;
                };
                let alias = scope.aliases.get(alias)?;
                self.alias_scope(alias).lists.get(&reference.name).cloned()
            }
            ExpressionKind::ListCommand { list, command } => match command {
                ListCommand::Where { .. }
                | ListCommand::Sort { .. }
                | ListCommand::Top { .. }
                | ListCommand::With { .. } => {
                    self.list_info(scope, rule_lists, spec, node.child(*list), visiting)
                }
                ListCommand::Key { fields } => {
                    let mut info =
                        self.list_info(scope, rule_lists, spec, node.child(*list), visiting)?;
                    info.key = Some(fields.iter().map(|field| field.name.clone()).collect());
                    Some(info)
                }
                _ => None,
            },
            ExpressionKind::ListType { element } => match element {
                ParentType::List { inner } => match inner.as_ref() {
                    ParentType::Custom { name } if scope.aliases.contains_key(name) => {
                        let alias = &scope.aliases[name];
                        let version = (
                            alias.target.clone(),
                            *alias
                                .candidates
                                .last()
                                .expect("BUG: a uses selects a version"),
                        );
                        Some(ListInfo {
                            row: Some((self.scopes[&version].def, RowScope::Version(version))),
                            key: None,
                        })
                    }
                    _ => Some(ListInfo {
                        row: None,
                        key: None,
                    }),
                },
                ParentType::Custom { name } if scope.aliases.contains_key(name) => {
                    let alias = &scope.aliases[name];
                    let version = (
                        alias.target.clone(),
                        *alias
                            .candidates
                            .last()
                            .expect("BUG: a uses selects a version"),
                    );
                    Some(ListInfo {
                        row: Some((self.scopes[&version].def, RowScope::Version(version))),
                        key: None,
                    })
                }
                _ => Some(ListInfo {
                    row: None,
                    key: None,
                }),
            },
            _ => None,
        }
    }

    /// A postfix list command (`SUGAR.md` section 6). Inside its argument the row
    /// is in scope; the keys of `find`, the count of `top` and the rows of `with`
    /// are read in the enclosing scope.
    fn list_command(
        &mut self,
        scope: &Scope,
        node: ExprRef<'_, ExpressionKind>,
        list: crate::parsing::arena::ExprId,
        command: &ListCommand,
    ) -> TermId {
        let source = node
            .source()
            .cloned()
            .expect("BUG: every parsed expression node has a source location");
        let list_node = node.child(list);
        let list_term = self.node(scope, list_node);
        let info = self.list_info(scope, &BTreeMap::new(), None, list_node, &mut Vec::new());
        let list_name = match list_node.kind() {
            ExpressionKind::Reference(reference) if reference.segments.is_empty() => {
                Some(reference.name.clone())
            }
            _ => None,
        };
        let binder = self.builder.binder(list_name.as_deref().unwrap_or("row"));
        let binder_term = self.builder.bound(binder);
        let row = RowContext {
            binder: binder_term,
            row: info.as_ref().and_then(|info| info.row.clone()),
            list_name,
        };
        let in_row = |elaborator: &mut Self, expression: crate::parsing::arena::ExprId| {
            elaborator.rows.push(row.clone());
            let term = elaborator.node(scope, node.child(expression));
            elaborator.rows.pop();
            term
        };
        match command {
            ListCommand::Count => {
                self.builder
                    .fold(FoldKind::Count, list_term, binder, binder_term)
            }
            ListCommand::Sum { argument }
            | ListCommand::Avg { argument }
            | ListCommand::Product { argument }
            | ListCommand::Min { argument }
            | ListCommand::Max { argument } => {
                let body = match argument {
                    Some(argument) => in_row(self, *argument),
                    None => binder_term,
                };
                let kind = match command {
                    ListCommand::Sum { .. } => FoldKind::Sum,
                    ListCommand::Avg { .. } => FoldKind::Avg,
                    ListCommand::Product { .. } => FoldKind::Product,
                    ListCommand::Min { .. } => FoldKind::Min,
                    _ => FoldKind::Max,
                };
                self.builder.fold(kind, list_term, binder, body)
            }
            ListCommand::Any { form } | ListCommand::All { form } | ListCommand::Where { form } => {
                let expression = match form {
                    ListPredicate::Value { expr } | ListPredicate::Instance { expr } => *expr,
                };
                let body = in_row(self, expression);
                match command {
                    ListCommand::Any { .. } => {
                        self.builder.fold(FoldKind::Any, list_term, binder, body)
                    }
                    ListCommand::All { .. } => {
                        self.builder.fold(FoldKind::All, list_term, binder, body)
                    }
                    _ => self.builder.filter(list_term, binder, body),
                }
            }
            ListCommand::Sort {
                descending,
                argument,
            } => {
                let body = match argument {
                    Some(argument) => in_row(self, *argument),
                    None => binder_term,
                };
                self.builder.sort(list_term, binder, body, *descending)
            }
            ListCommand::Top { n } => {
                let count = self.node(scope, node.child(*n));
                self.builder.top(list_term, count)
            }
            ListCommand::First => self.builder.first(list_term),
            ListCommand::Last => self.builder.last(list_term),
            ListCommand::Find { keys } => {
                let Some(fields) = info.as_ref().and_then(|info| info.key.clone()) else {
                    todo!("find by row number, or on a list whose key is not known statically");
                };
                if fields.len() != keys.len() {
                    self.error(
                        format!(
                            "find takes {} key value(s), one per key field, not {}.",
                            fields.len(),
                            keys.len()
                        ),
                        Some(&source),
                    );
                    return self
                        .builder
                        .veto(Some("find with the wrong number of keys"));
                }
                let row_def = info
                    .as_ref()
                    .and_then(|info| info.row.as_ref())
                    .map(|row| row.0);
                let mut conditions = Vec::new();
                for (field, key) in fields.iter().zip(keys) {
                    // A key field of a range type matches by containment (`CORE.md` 6.3).
                    let ranged = row_def.is_some_and(|row_def| {
                        self.builder
                            .program()
                            .def(row_def)
                            .params
                            .iter()
                            .any(|param| param.name == *field && matches!(param.ty, Type::Range(_)))
                    });
                    let key = self.node(scope, node.child(*key));
                    let field = self.builder.project(binder_term, field);
                    conditions.push(if ranged {
                        self.builder.op(Op::In, vec![key, field])
                    } else {
                        self.builder.op(Op::Is, vec![field, key])
                    });
                }
                let body = match conditions.as_slice() {
                    [single] => *single,
                    _ => self.builder.and(conditions),
                };
                self.builder.find(list_term, binder, body)
            }
            ListCommand::With { rows } => {
                let added = match rows {
                    ListWithRows::Values(values) => values
                        .iter()
                        .map(|value| self.node(scope, node.child(*value)))
                        .collect(),
                    ListWithRows::FieldPairs(pairs) => {
                        let Some((row_def, _)) = info.as_ref().and_then(|info| info.row.clone())
                        else {
                            todo!("-> with field pairs on a list whose rows cannot be inferred");
                        };
                        let mut args = Vec::new();
                        for (field, value) in pairs {
                            let Some(index) = self
                                .builder
                                .program()
                                .def(row_def)
                                .params
                                .iter()
                                .position(|param| param.name == field.name)
                            else {
                                self.error(
                                    format!("The rows have no data '{}'.", field.name),
                                    Some(&source),
                                );
                                continue;
                            };
                            let units = self.row_literal_units(scope, row_def);
                            let param_type =
                                self.builder.program().def(row_def).params[index].ty.clone();
                            let row_field = RowField {
                                expected: &param_type,
                                units: &units,
                                source: &source,
                            };
                            let term = self.row_field(scope, node.child(*value), &row_field);
                            args.push((index, term));
                        }
                        vec![self.builder.apply(row_def, "with", args)]
                    }
                };
                if let Some(fields) = info.as_ref().and_then(|info| info.key.clone()) {
                    let mut rows = literal_rows(self.builder.program(), list_term);
                    let earlier = rows.len();
                    rows.extend(added.iter().copied());
                    let name = row.list_name.clone().unwrap_or_else(|| "row".to_string());
                    self.literal_keys(&name, &rows, earlier, &fields, &source);
                }
                let added = self.builder.list(added);
                self.builder.append(list_term, added)
            }
            ListCommand::Key { fields } => {
                let fields: Vec<String> = fields.iter().map(|field| field.name.clone()).collect();
                let rows = literal_rows(self.builder.program(), list_term);
                let name = row.list_name.clone().unwrap_or_else(|| "row".to_string());
                self.literal_keys(&name, &rows, 0, &fields, &source);
                list_term
            }
        }
    }

    /// The element type of `<primitive> range`: an ordered type (`CORE.md` 4.1). A
    /// `measure range` is a range of a fresh family of `def`, as `measure` declares
    /// one; a range takes no unit rows, so that family has no units.
    fn range_element(&mut self, primitive: PrimitiveKind, def: DefId) -> Option<Type> {
        match primitive {
            PrimitiveKind::Number => Some(Type::Number),
            PrimitiveKind::Ratio => Some(Type::Ratio),
            PrimitiveKind::Date => Some(Type::Date),
            PrimitiveKind::Time => Some(Type::Time),
            PrimitiveKind::Measure => Some(Type::Measure(self.builder.family(def))),
            PrimitiveKind::Boolean
            | PrimitiveKind::Text
            | PrimitiveKind::NumberRange
            | PrimitiveKind::RatioRange
            | PrimitiveKind::DateRange
            | PrimitiveKind::TimeRange
            | PrimitiveKind::MeasureRange => None,
        }
    }

    /// Duplicate and overlapping literal keys are static errors (`CORE.md` 6.5). The
    /// keys are compared after type checking, when every key has its field's type.
    fn literal_keys(
        &mut self,
        list: &str,
        rows: &[TermId],
        added: usize,
        fields: &[String],
        source: &Source,
    ) {
        self.key_checks.push(KeyCheck {
            list: list.to_string(),
            rows: rows.to_vec(),
            added,
            fields: fields.to_vec(),
            source: source.clone(),
        });
    }

    /// Whether a row's spec has a data, rule or alias named `name`.
    fn row_has(&self, scope: &Scope, row: &RowScope, name: &str) -> bool {
        let row_scope = match row {
            RowScope::Own => scope,
            RowScope::Version(version) => &self.scopes[version],
        };
        row_scope.data.contains_key(name)
            || row_scope.rules.contains_key(name)
            || row_scope.aliases.contains_key(name)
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
        if let Some(row) = self.rows.last().cloned() {
            if row.list_name.as_deref() == Some(path[0].as_str()) && path.len() > 1 {
                let mut term = row.binder;
                for field in &path[1..] {
                    term = self.builder.project(term, field);
                }
                return Some(term);
            }
            if let Some((_, row_scope)) = &row.row {
                if self.row_has(scope, row_scope, path[0]) {
                    if self.local(scope, path[0]).is_some() {
                        self.error(
                            format!(
                                "'{}' names a field of the row and data of the spec; qualify it with the list name.",
                                path[0]
                            ),
                            Some(source),
                        );
                        return None;
                    }
                    let mut term = row.binder;
                    for field in &path {
                        term = self.builder.project(term, field);
                    }
                    return Some(term);
                }
            }
        }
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
                        _ => {
                            let operand = self.node(scope, node.child(*operand));
                            self.builder.op(Op::ToNumber, vec![operand])
                        }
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
            ExpressionKind::MathematicalComputation(function, operand) => {
                let function = match function {
                    MathematicalComputation::Sqrt => MathFunction::Sqrt,
                    MathematicalComputation::Sin => MathFunction::Sin,
                    MathematicalComputation::Cos => MathFunction::Cos,
                    MathematicalComputation::Tan => MathFunction::Tan,
                    MathematicalComputation::Asin => MathFunction::Asin,
                    MathematicalComputation::Acos => MathFunction::Acos,
                    MathematicalComputation::Atan => MathFunction::Atan,
                    MathematicalComputation::Log => MathFunction::Log,
                    MathematicalComputation::Exp => MathFunction::Exp,
                    MathematicalComputation::Abs => {
                        unreachable!("BUG: abs is elaborated above")
                    }
                };
                let operand = self.node(scope, node.child(*operand));
                self.builder.op(Op::Math(function), vec![operand])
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
            ExpressionKind::RangeLiteral(low, high) => {
                let low = self.node(scope, node.child(*low));
                let high = self.node(scope, node.child(*high));
                self.builder.op(Op::RangeOf, vec![low, high])
            }
            ExpressionKind::RangeContainment(value, range) => {
                let value = self.node(scope, node.child(*value));
                let range = self.node(scope, node.child(*range));
                self.builder.op(Op::In, vec![value, range])
            }
            ExpressionKind::RangeBound(bound, range) => {
                let range = self.node(scope, node.child(*range));
                let op = match bound {
                    crate::parsing::ast::RangeBound::Lower => Op::Lower,
                    crate::parsing::ast::RangeBound::Upper => Op::Upper,
                };
                self.builder.op(op, vec![range])
            }
            ExpressionKind::ImplicitRowValue => {
                self.rows
                    .last()
                    .expect("BUG: the parser puts the implicit row value inside a list command")
                    .binder
            }
            ExpressionKind::ListType { element } => {
                let ParentType::List { inner } = element else {
                    unreachable!(
                        "BUG: the parser gives a list type in expression position a list element"
                    );
                };
                let element = match inner.as_ref() {
                    ParentType::Custom { name } if scope.aliases.contains_key(name) => {
                        let alias = scope.aliases[name].clone();
                        Type::Instance(self.alias_scope(&alias).def)
                    }
                    ParentType::Custom { name } => match scope.data.get(name) {
                        Some((_, data_type)) => data_type.ty.clone(),
                        None => {
                            self.error(
                                format!("'{name}' is not a type or a uses alias."),
                                Some(&source),
                            );
                            Type::Never
                        }
                    },
                    ParentType::Primitive { primitive } => match primitive {
                        PrimitiveKind::Boolean => Type::Bool,
                        PrimitiveKind::Number => Type::Number,
                        PrimitiveKind::Text => Type::Text,
                        PrimitiveKind::Date => Type::Date,
                        PrimitiveKind::Ratio => Type::Ratio,
                        _ => todo!("lists of measures without a named type, times and ranges"),
                    },
                    _ => todo!(
                        "list types of qualified, ranged or nested elements in expression position"
                    ),
                };
                self.builder.empty_list(element)
            }
            ExpressionKind::ListCommand { list, command } => {
                self.list_command(scope, node, *list, command)
            }
        }
    }
}
