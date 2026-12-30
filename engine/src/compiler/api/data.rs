mod literal;
use crate::compiler::lower::display::Format;
use crate::compiler::DecimalNumber;
use crate::compiler::{
    parsing::{parser::selection_date, TimeValue},
    Error,
};
use crate::runtime::{eval::heap::Seg, eval::request::RatioUnit, Span};
use crate::runtime::{
    eval::request::ReqVal, math::rationals::from_i64, Input, RequestError, Segment,
};
use crate::Rational;
use std::{borrow::Cow, cell::RefCell, collections::BTreeMap, sync::Arc};

/// The instance whose units an input was written in.
enum Owner {
    /// An instance below the row of the input: the number of segments of the input below that
    /// row, and the path of the instance below it.
    Below(usize, Vec<Segment>),
    Path(Vec<Segment>),
}

pub(super) struct SuppliedStyle {
    owner: Owner,
    pub style: Arc<Format>,
}
impl SuppliedStyle {
    /// Whether the owner of this style is the instance from which `input` is read.
    pub fn owned_by(&self, input: &[Segment]) -> bool {
        matches!(&self.owner, Owner::Below(steps, owner) if *steps == input.len() && owner.is_empty())
    }

    /// The owner from the instance that reads `input`: how many segments to go up, and the path
    /// from there. Without a number the path is from the root.
    pub fn owner_from(&self, input: &[Segment]) -> (Option<usize>, Vec<Segment>) {
        match &self.owner {
            Owner::Below(steps, owner) => {
                let kept = input.len().saturating_sub(*steps);
                let up = steps.saturating_sub(input.len());
                (Some(up), [&input[..kept], owner].concat())
            }
            Owner::Path(owner) => (None, owner.clone()),
        }
    }

    /// The path of the owner, for the style of `input` read from the instance at `path`.
    pub fn owner_path(&self, path: &[Segment], input: &[Segment]) -> Vec<Segment> {
        match &self.owner {
            Owner::Below(steps, owner) => {
                let mut full = [path, input].concat();
                full.truncate(full.len() - steps);
                full.extend_from_slice(owner);
                full
            }
            Owner::Path(owner) => owner.clone(),
        }
    }

    fn record_offset(style: Option<&Self>, input: &mut Input, index: usize) {
        if let Some(Format::Date(_, Some(zone)) | Format::Time(Some(zone))) =
            style.map(|s| s.style.as_ref())
        {
            input.offsets.insert(index, zone.offset_minutes);
        }
    }
}

/// The styles of the inputs, in a tree of their caller paths. The fields of a row share its path.
#[derive(Default)]
pub(super) struct InputStyles(Vec<StyleNode>);

#[derive(Default)]
struct StyleNode {
    style: Option<SuppliedStyle>,
    parts: BTreeMap<Segment, usize>,
}

impl InputStyles {
    pub const ROOT: usize = 0;

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The node of an instance path, when an input at or below it has a style.
    pub fn find(&self, path: &[Segment]) -> Option<usize> {
        self.follow(Self::ROOT, path)
    }

    /// The node of a path below `node`.
    pub fn follow(&self, node: usize, path: &[Segment]) -> Option<usize> {
        path.iter().try_fold(node, |node, part| {
            self.0.get(node)?.parts.get(part).copied()
        })
    }

    /// The style of an input read from the instance at `node`.
    pub fn get(&self, node: usize, input: &[Segment]) -> Option<&SuppliedStyle> {
        self.0.get(self.follow(node, input)?)?.style.as_ref()
    }

    /// The node below `node`, made when it is new.
    fn add(&mut self, node: usize, parts: impl IntoIterator<Item = Segment>) -> usize {
        if self.0.is_empty() {
            self.0.push(StyleNode::default());
        }
        parts.into_iter().fold(node, |node, part| {
            let next = self.0.len();
            let found = *self.0[node].parts.entry(part).or_insert(next);
            if found == next {
                self.0.push(StyleNode::default());
            }
            found
        })
    }

    fn insert(&mut self, node: usize, style: SuppliedStyle) {
        self.0[node].style = Some(style);
    }
}

/// A list whose rows extend its path (`ExecutionPlan::plain_row`).
struct RowList {
    /// The row that holds the list, or none in the root.
    row: Option<usize>,
    name: Cow<'static, str>,
    /// The caller path below that row.
    parts: Vec<Segment>,
    /// Its path in the input.
    path: usize,
    definition: usize,
}

struct RowAt {
    list: usize,
    position: usize,
    /// Its path in the input, from its first field on.
    path: Option<usize>,
    /// Its node in the styles, from its first style on.
    styles: Option<usize>,
}

/// The input that a name leads to below a row of `definition`.
struct FoundBelow {
    definition: usize,
    parts: Vec<Segment>,
    key: Vec<Seg>,
    /// The definition and label of the input.
    target: Option<(usize, usize)>,
}

/// The rows supplied so far. Each stores its own step only, so the size of a deep request
/// does not grow with the length of its paths.
#[derive(Default)]
struct SuppliedRows {
    lists: Vec<RowList>,
    rows: Vec<RowAt>,
    numbers: RefCell<PathNumbers>,
}

impl SuppliedRows {
    /// The path of a field as the caller would write it from the root.
    fn name(&self, row: Option<usize>, field: &str) -> String {
        let mut parts = vec![field.to_owned()];
        let mut at = row;
        while let Some(row) = at {
            let RowAt { list, position, .. } = self.rows[row];
            parts.push(position.to_string());
            parts.push(self.lists[list].name.to_string());
            at = self.lists[list].row;
        }
        parts.reverse();
        parts.join(".")
    }

    /// The input that a name leads to below a row.
    fn below(
        &self,
        plan: &super::Plan,
        row: usize,
        name: &str,
        instant: u64,
    ) -> Option<FoundBelow> {
        let parts = segments(name)?;
        let site = self.lists[self.rows[row].list].definition;
        let (key, end) = if let [Segment::Member(field)] = parts.as_slice() {
            (
                vec![Seg::Label(plan.execution.public_member(site, field)?)],
                site,
            )
        } else {
            let mut keys = plan.execution.resolve_below(Some(site), &parts, instant);
            (keys.next()?, keys.site)
        };
        let target = match key.last() {
            Some(&Seg::Label(label)) => Some((end, label)),
            _ => None,
        };
        Some(FoundBelow {
            definition: site,
            parts,
            key,
            target,
        })
    }

    fn path(&mut self, input: &mut Input, row: usize) -> usize {
        let RowAt { list, position, .. } = self.rows[row];
        let list = self.lists[list].path;
        let numbers = self.numbers.get_mut();
        *self.rows[row].path.get_or_insert_with(|| {
            let path = input.extend_path(list, vec![Seg::Position(position)]);
            numbers.rows.push(path);
            path
        })
    }

    fn styles(&mut self, styles: &mut InputStyles, row: usize) -> usize {
        let mut above = Vec::new();
        let mut at = Some(row);
        let mut node = InputStyles::ROOT;
        while let Some(row) = at {
            if let Some(known) = self.rows[row].styles {
                node = known;
                break;
            }
            above.push(row);
            at = self.lists[self.rows[row].list].row;
        }
        for row in above.into_iter().rev() {
            let RowAt { list, position, .. } = self.rows[row];
            let parts = self.lists[list].parts.iter().cloned();
            node = styles.add(node, parts.chain([Segment::Position(position)]));
            self.rows[row].styles = Some(node);
        }
        node
    }
}

/// Errors number the paths of a request as one path for each entry and one for the owner of each
/// written unit. The input itself has a path for each row, which its fields and units share.
#[derive(Default)]
pub(super) struct PathNumbers {
    /// The paths of the rows, in order.
    rows: Vec<usize>,
    /// For each unit that a row owns, the next path of the input.
    units: Vec<usize>,
}

impl PathNumbers {
    fn number(&self, path: usize) -> usize {
        path - self.rows.partition_point(|&row| row < path)
            + self.units.partition_point(|&next| next <= path)
    }

    pub fn error(&self, error: RequestError) -> Error {
        Error::Input(match error {
            RequestError::InvalidPath(path) => RequestError::InvalidPath(self.number(path)),
            RequestError::DuplicateKey(path) => RequestError::DuplicateKey(self.number(path)),
            other => other,
        })
    }
}

/// An input below a supplied row.
struct Below<'a> {
    /// The path of the row in the input.
    row: usize,
    definition: usize,
    /// The caller path of the input below the row.
    parts: &'a [Segment],
}

/// The instance that owns a unit: its path in the input and its key, from the root or below the
/// row of the receiver.
struct UnitOwner {
    below: bool,
    key: Vec<Seg>,
}

/// The input that receives a value.
struct Receiver<'a> {
    rows: &'a SuppliedRows,
    row: Option<usize>,
    name: &'a str,
    /// The definition and label of the input, when the path leads to one.
    target: Option<(usize, usize)>,
    /// The row, for an input below a row that `SuppliedRows` holds.
    below: Option<Below<'a>>,
}

impl Receiver<'_> {
    fn path(&self) -> String {
        self.rows.name(self.row, self.name)
    }

    fn invalid(&self, message: impl Into<String>) -> Error {
        Error::InvalidValue {
            path: self.path(),
            message: message.into(),
        }
    }
}

/// Input entries stay ordered until intake, including duplicate keys.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Data {
    entries: Vec<(Cow<'static, str>, InputValue)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum InputValue {
    Rows(Vec<Data>),
    List(Vec<InputValue>),
    Range(Box<(InputValue, InputValue)>),
    Fraction(i64, u64),
    /// An exact number, also accepted directly through `Into<InputValue>`.
    Number(Rational),
    /// Magnitude in the named measure unit.
    Amount(Rational, String),
    /// Magnitude in percent, permille or a declared ratio unit.
    Ratio(Rational, String),
    Percent(DecimalNumber),
    Permille(DecimalNumber),
    Date(String),
    Time(String),
    Integer(i64),
    Boolean(bool),
    Text(String),
    Decimal(DecimalNumber),
}

impl<T: Into<InputValue>, const N: usize> From<[T; N]> for InputValue {
    fn from(items: [T; N]) -> Self {
        Self::List(items.into_iter().map(Into::into).collect())
    }
}

impl<T: Into<InputValue>> From<std::ops::Range<T>> for InputValue {
    fn from(range: std::ops::Range<T>) -> Self {
        Self::Range(Box::new((range.start.into(), range.end.into())))
    }
}

impl super::Plan {
    /// Search only the receiving instance's open inputs. Plan references
    /// name row fields without positions, while requests identify each row.
    pub(super) fn input_suggestion(
        &self,
        parts: &[Segment],
        instant: u64,
        supplied: Option<&Input>,
        mut pending: impl Iterator<Item = String>,
    ) -> Option<String> {
        let (Segment::Member(name), owner) = parts.split_last()? else {
            return None;
        };
        let mut prefix = String::new();
        for part in owner {
            if let Segment::Member(field) | Segment::Application(field) = part {
                prefix.push_str(field);
                prefix.push('.');
            }
        }
        let candidates = self.formats.references.inputs.keys().filter_map(|path| {
            path.strip_prefix(&prefix)
                .filter(|field| !field.contains('.'))
        });
        let field = crate::compiler::lower::string_distance::closest_name(name, candidates)?;
        let mut path = owner.to_vec();
        path.push(Segment::Member(field.to_owned()));
        let key = self.execution.key_at(instant, &path)?;
        let suggestion = path_string(&path);
        if supplied.is_some_and(|supplied| {
            supplied.entries.iter().any(|&(i, _)| {
                let path = supplied.path_from_root(i);
                path.len() == key.len()
                    && key
                        .iter()
                        .zip(&path)
                        .all(|(&a, &b)| crate::runtime::eval::heap::same_seg(a, b))
            })
        }) || pending.any(|path| path.eq_ignore_ascii_case(&suggestion))
        {
            return None;
        }
        Some(suggestion)
    }

    fn supplied_style(
        &self,
        input: &Input,
        value: &ReqVal,
        spelling: Option<String>,
        receiver: &Receiver<'_>,
    ) -> Option<SuppliedStyle> {
        use crate::runtime::{
            eval::request::ratio_unit_size,
            math::rationals::{divide, Exact},
        };
        match value {
            ReqVal::Amount(_, factors) => {
                let name = spelling?;
                let [factor] = factors.as_slice() else {
                    unreachable!("BUG: a named input has exactly one unit")
                };
                // Only the row itself and paths below it stand for the owner without the root.
                let below = receiver.below.as_ref().and_then(|below| {
                    if factor.path == below.row {
                        Some((below, [].as_slice()))
                    } else {
                        (input.prefix(factor.path) == Some(below.row))
                            .then(|| (below, input.paths[factor.path].as_slice()))
                    }
                });
                let (start, key) = match below {
                    Some((below, key)) => (Some(below.definition), key),
                    None => (None, input.paths[factor.path].as_slice()),
                };
                let caller = self
                    .execution
                    .caller_path_below(start, key)
                    .expect("BUG: resolved input unit has a caller path");
                let definition = self
                    .execution
                    .site_below(start, key)
                    .expect("BUG: resolved input unit has an owner");
                let owner = match below {
                    Some((below, _)) => Owner::Below(below.parts.len(), caller),
                    None => Owner::Path(caller),
                };
                let bare = name.rsplit('.').next().expect("BUG: resolved unit name");
                let shared = &self.formats.shared_sizes;
                let definition = *shared.get(&definition).unwrap_or(&definition);
                let size = self
                    .formats
                    .unit_size(definition, factor.measure, bare)
                    .expect("BUG: resolved input unit has a size")
                    .into_owned();
                Some(SuppliedStyle {
                    owner,
                    style: Arc::new(Format::Amount {
                        declaration: None,
                        measure: factor.measure,
                        name,
                        receiver: Vec::new(),
                        size,
                        multiple: from_i64(1),
                    }),
                })
            }
            ReqVal::Ratio(_, unit) => {
                let name = match unit {
                    RatioUnit::Percent => "percent",
                    RatioUnit::Permille => "permille",
                };
                let Exact::Value(factor) = divide(&from_i64(1), &ratio_unit_size(*unit)) else {
                    unreachable!("BUG: a built-in ratio unit has an exact reciprocal")
                };
                Some(SuppliedStyle {
                    owner: Owner::Path(Vec::new()),
                    style: Arc::new(Format::Ratio(name.into(), factor)),
                })
            }
            _ => None,
        }
    }

    fn input_unit(
        &self,
        receiver: &Receiver<'_>,
        spelling: &str,
        instant: u64,
    ) -> Result<(UnitOwner, usize, usize), &'static str> {
        let plan = &self.execution;
        let mut owner = segments(spelling).ok_or("invalid unit path")?;
        let Some(Segment::Member(name)) = owner.pop() else {
            return Err("expected a unit name");
        };
        let in_measure = |site: usize, measure| {
            plan.sources().definitions[site]
                .sizes
                .iter()
                .find_map(|(&(id, label), decl)| {
                    (measure == id && decl.name == name).then_some((measure, label))
                })
        };
        let mut field = None;
        // A path in the spelling starts at the root, that of the receiver at its row.
        let mut start = None;
        if owner.is_empty() {
            if let Some(below) = &receiver.below {
                start = Some(below.definition);
                owner = below.parts.to_vec();
            } else {
                let path = receiver.path();
                let declaration = self
                    .formats
                    .book_declarations
                    .get(&(
                        plan.definition_at(instant).expect("BUG: covered request"),
                        path.clone(),
                    ))
                    .map_or(path.as_str(), String::as_str);
                owner = segments(declaration).expect("BUG: checked input path");
            }
            field = owner.pop();
            if matches!(field, Some(Segment::Position(_))) {
                field = owner.pop();
            }
        } else if let Some((Segment::Application(measure), instance)) = owner.split_last() {
            if let [prefix] = plan
                .resolve_keys(instance, instant)
                .collect::<Vec<_>>()
                .as_slice()
            {
                let site = plan.site_at(prefix).ok_or("invalid unit owner")?;
                if let Some(&m) = self.formats.measure_names.get(&(site, measure.clone())) {
                    let (measure, label) = in_measure(site, m).ok_or("unknown unit for measure")?;
                    let owner = UnitOwner {
                        below: false,
                        key: prefix.clone(),
                    };
                    return Ok((owner, measure, label));
                }
            }
        }
        let found = |key, (measure, label)| {
            let below = start.is_some();
            Ok((UnitOwner { below, key }, measure, label))
        };
        let mut keys = plan.resolve_below(start, &owner, instant);
        let (Some(prefix), None) = (keys.next(), keys.next()) else {
            return Err("unit requires one instance");
        };
        let site = plan
            .site_below(start, &prefix)
            .ok_or("invalid unit owner")?;
        // A bare spelling on typed input belongs first to its declared
        // measure, even when another table in the scope uses that spelling.
        if let Some(Segment::Member(member)) = &field {
            let definition = &plan.sources().definitions[site];
            if let Some((receiver, measure)) = definition
                .label(member)
                .and_then(|label| self.measure_receiver(site, label))
            {
                if let Some(key) = plan
                    .resolve_below(start, &[owner.as_slice(), receiver].concat(), instant)
                    .next()
                {
                    let unit = plan
                        .site_below(start, &key)
                        .and_then(|site| in_measure(site, measure));
                    if let Some(unit) = unit {
                        return found(key, unit);
                    }
                }
            }
        }
        if let Some(unit) = plan.unit_of(site, &name) {
            return found(prefix, unit);
        }
        if field.is_none() {
            return Err("unknown or ambiguous unit");
        }
        let mut resolved = None;
        let mut prior_size: Option<std::borrow::Cow<'_, crate::compiler::lower::display::Size>> =
            None;
        for alias in plan.sources().definitions[site].applications.values() {
            owner.push(Segment::Application(alias.clone()));
            for path in plan.resolve_below(start, &owner, instant) {
                let definition = plan.site_below(start, &path);
                if let Some((definition, (measure, label))) =
                    definition.and_then(|d| Some((d, plan.unit_of(d, &name)?)))
                {
                    let size = self.formats.unit_size(definition, measure, &name);
                    if let Some((_, (first, _))) = &resolved {
                        if *first == measure
                            && prior_size
                                .as_deref()
                                .zip(size.as_deref())
                                .is_some_and(|(a, b)| a.same_static_size(b))
                        {
                            continue;
                        }
                        return Err("ambiguous unit, qualify the instance");
                    }
                    prior_size = size;
                    resolved = Some((path, (measure, label)));
                }
            }
            owner.pop();
        }
        let (key, unit) = resolved.ok_or("unknown or ambiguous unit")?;
        found(key, unit)
    }
}

pub(super) fn check_clock_path(path: &str) -> Result<(), Error> {
    if path.eq_ignore_ascii_case("now") || path.eq_ignore_ascii_case("std.now") {
        return Err(Error::InvalidValue {
            path: path.into(),
            message: "supply evaluation_at to evaluate instead of passing now in data".into(),
        });
    }
    Ok(())
}

impl InputValue {
    fn scalar(
        &self,
        plan: &super::Plan,
        input: &mut Input,
        instant: u64,
        receiver: &Receiver<'_>,
    ) -> Result<(ReqVal, Option<SuppliedStyle>), Error> {
        let invalid = |message: &str| receiver.invalid(message);
        let mut spelling = None;
        let mut temporal = None;
        let parsed = match self {
            Self::Text(text) => plan.numeric_input(receiver, text)?,
            _ => None,
        };
        let value = match parsed.as_ref().unwrap_or(self) {
            Self::Amount(q, _) | Self::Number(q) | Self::Ratio(q, _)
                if !crate::math::rationals::fits(q) =>
            {
                return Err(invalid("number exceeds the exact limit"))
            }
            Self::Amount(q, unit) => {
                use crate::runtime::eval::request::ReqFactor;
                let (owner, measure, label) =
                    plan.input_unit(receiver, unit, instant).map_err(invalid)?;
                let id = match receiver.below.as_ref().filter(|_| owner.below) {
                    Some(below) if owner.key.is_empty() => {
                        let next = input.paths.len();
                        receiver.rows.numbers.borrow_mut().units.push(next);
                        below.row
                    }
                    Some(below) => input.extend_path(below.row, owner.key),
                    None => {
                        input.paths.push(owner.key);
                        input.paths.len() - 1
                    }
                };
                spelling = Some(unit.clone());
                let value = q.clone();
                ReqVal::Amount(
                    value,
                    vec![ReqFactor {
                        path: id,
                        measure,
                        unit: label,
                        exponent: 1,
                    }],
                )
            }
            Self::Fraction(n, d) => {
                ReqVal::Num(Rational::fraction(*n, *d).map_err(|e| invalid(&e.to_string()))?)
            }
            Self::Number(q) => ReqVal::Num(q.clone()),
            Self::Ratio(q, unit) => {
                let (site, _) = plan
                    .input_target(receiver)
                    .ok_or_else(|| invalid("expected a ratio field"))?;
                return plan.request_ratio(input, site, receiver, q, unit);
            }
            Self::Percent(q) => ReqVal::Ratio(q.rational(), RatioUnit::Percent),
            Self::Permille(q) => ReqVal::Ratio(q.rational(), RatioUnit::Permille),
            Self::Date(text) => {
                let date = selection_date(text).map_err(|_| invalid("invalid date"))?;
                // The error below names the path instead of this position.
                let at = Span {
                    file: String::new(),
                    start: 0,
                    end: text.len(),
                };
                let instant = crate::compiler::resolve::instant(&date, &at)
                    .map_err(|_| invalid("date outside the supported range"))?;
                temporal = Some(Format::Date(date.granularity, date.timezone));
                input.instant(instant)
            }
            Self::Time(text) => {
                let time = text.parse::<TimeValue>().map_err(|e| invalid(&e))?;
                let micros = time.utc_micros();
                temporal = Some(Format::Time(time.timezone));
                input.time(micros)
            }
            Self::Integer(i) => ReqVal::Num(from_i64(*i)),
            Self::Boolean(b) => ReqVal::Bool(*b),
            Self::Text(s) => ReqVal::Text(s.chars().map(u32::from).collect()),
            Self::Decimal(d) => ReqVal::Num(d.rational()),
            Self::Rows(_) | Self::List(_) | Self::Range(_) => {
                return Err(invalid("expected a scalar value"))
            }
        };
        let style = temporal
            .map(|style| SuppliedStyle {
                owner: Owner::Path(Vec::new()),
                style: Arc::new(style),
            })
            .or_else(|| plan.supplied_style(input, &value, spelling, receiver));
        Ok((value, style))
    }

    fn item(
        &self,
        plan: &super::Plan,
        input: &mut Input,
        instant: u64,
        receiver: &Receiver<'_>,
    ) -> Result<(ReqVal, Option<SuppliedStyle>), Error> {
        let Self::Range(pair) = self else {
            return self.scalar(plan, input, instant, receiver);
        };
        let (lo, hi) = pair.as_ref();
        let (lo, first) = lo.scalar(plan, input, instant, receiver)?;
        let (hi, last) = hi.scalar(plan, input, instant, receiver)?;
        let start = input.values.len();
        SuppliedStyle::record_offset(first.as_ref(), input, start);
        SuppliedStyle::record_offset(last.as_ref(), input, start + 1);
        input.values.extend([lo, hi]);
        Ok((ReqVal::Range(start, start + 1), None))
    }
}

impl From<Vec<Data>> for InputValue {
    fn from(rows: Vec<Data>) -> Self {
        Self::Rows(rows)
    }
}

impl From<Rational> for InputValue {
    fn from(value: Rational) -> Self {
        Self::Number(value)
    }
}
impl From<i64> for InputValue {
    fn from(value: i64) -> Self {
        Self::Integer(value)
    }
}
impl From<i32> for InputValue {
    fn from(value: i32) -> Self {
        Self::Integer(value.into())
    }
}
impl From<bool> for InputValue {
    fn from(value: bool) -> Self {
        Self::Boolean(value)
    }
}
impl From<String> for InputValue {
    fn from(value: String) -> Self {
        Self::Text(value)
    }
}
impl From<&str> for InputValue {
    fn from(value: &str) -> Self {
        Self::Text(value.into())
    }
}
impl From<rust_decimal::Decimal> for InputValue {
    fn from(value: rust_decimal::Decimal) -> Self {
        Self::Decimal(value.into())
    }
}
impl From<DecimalNumber> for InputValue {
    fn from(value: DecimalNumber) -> Self {
        Self::Decimal(value)
    }
}

// Intake may reject an arbitrarily deep host tree before visiting its
// children. Drain those containers explicitly, including on early errors.
impl Drop for Data {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        while let Some(value) = pending
            .pop()
            .or_else(|| self.entries.pop().map(|(_, value)| value))
        {
            match value {
                InputValue::Rows(rows) => {
                    for mut row in rows {
                        self.entries.append(&mut row.entries);
                    }
                }
                InputValue::List(mut items) => pending.append(&mut items),
                InputValue::Range(pair) => {
                    let (lo, hi) = *pair;
                    pending.extend([lo, hi]);
                }
                _ => {}
            }
        }
    }
}

// Literal keys in data! live for the entire program. Keep them borrowed
// until a nested row needs an expanded path.
impl Extend<(&'static str, InputValue)> for Data {
    fn extend<T: IntoIterator<Item = (&'static str, InputValue)>>(&mut self, entries: T) {
        for (path, value) in entries {
            self.push(Cow::Borrowed(path), value);
        }
    }
}

impl Data {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, path: impl Into<String>, value: impl Into<InputValue>) {
        self.push(Cow::Owned(path.into()), value.into());
    }

    /// The entries in the order in which they were given.
    pub fn iter(&self) -> impl Iterator<Item = (&str, &InputValue)> {
        self.entries.iter().map(|(path, value)| (&**path, value))
    }

    fn push(&mut self, path: Cow<'static, str>, value: InputValue) {
        self.entries.push((path, value));
    }

    pub(super) fn into_input(
        mut self,
        plan: &super::Plan,
        instant: u64,
        public: usize,
        clock: (u64, Format),
    ) -> Result<(Input, InputStyles, PathNumbers), Error> {
        let mut styles = InputStyles::default();
        let mut input = Input::default();
        let mut rows = SuppliedRows::default();
        // Keep ownership in Data until conversion succeeds. On an error
        // its iterative destructor also handles the rejected value.
        self.entries.reverse();
        // The row that holds each of the last entries, when its name is only the field of that
        // row. The entries before them come from the root.
        let mut holders: Vec<Option<usize>> = Vec::new();
        while let Some(((name, value), pending)) = self.entries.split_last_mut() {
            let mut row = holders.last().copied().flatten();
            let below = row
                .and_then(|row| rows.below(plan, row, name, instant))
                .map(|below| (rows.path(&mut input, row.expect("BUG: a held name")), below));
            if below.is_none() && row.is_some() {
                // Other names take the general route from the root, with its errors.
                *name = rows.name(row, name).into();
                row = None;
            }
            if row.is_none() {
                check_clock_path(name)?;
            }
            // The root declaration already indexes its public labels. Only
            // qualified paths and spelling changes need path translation.
            let mut held = None;
            let (path, parts, target) = if let Some((row, found)) = below {
                held = Some((row, found.definition));
                (found.key, Some(found.parts), found.target)
            } else if let Some(&label) = plan.labels[&public]
                .get(name.as_ref())
                .filter(|_| public == 0)
            {
                (vec![Seg::Label(label)], None, Some((0, label)))
            } else {
                let parts = segments(name).ok_or_else(|| Error::UnknownInput {
                    path: name.to_string(),
                    suggestion: None,
                })?;
                let key = plan.execution.key_at(instant, &parts).ok_or_else(|| {
                    // The last holder is that of the entry itself.
                    let held = holders.iter().rev().skip(1).copied();
                    let pending = pending
                        .iter()
                        .rev()
                        .zip(held.chain(std::iter::repeat(None)))
                        .map(|((name, _), row)| rows.name(row, name));
                    Error::UnknownInput {
                        path: name.to_string(),
                        suggestion: plan.input_suggestion(&parts, instant, Some(&input), pending),
                    }
                })?;
                let target = match key.split_last() {
                    Some((&Seg::Label(label), prefix)) => {
                        plan.execution.site_at(prefix).map(|site| (site, label))
                    }
                    _ => None,
                };
                (key, Some(parts), target)
            };
            let receiver = Receiver {
                rows: &rows,
                row,
                name,
                target,
                below: held.map(|(row, definition)| Below {
                    row,
                    definition,
                    parts: parts.as_deref().expect("BUG: a held input has a path"),
                }),
            };
            let (value, style) = match value {
                InputValue::Rows(rows) => (ReqVal::Rows(rows.len()), None),
                InputValue::List(items) => {
                    let mut indices = Vec::with_capacity(items.len());
                    for item in items {
                        let (value, style) = item.item(plan, &mut input, instant, &receiver)?;
                        let index = input.values.len();
                        SuppliedStyle::record_offset(style.as_ref(), &mut input, index);
                        indices.push(input.values.len());
                        input.values.push(value);
                    }
                    (ReqVal::List(indices), None)
                }
                other => other.item(plan, &mut input, instant, &receiver)?,
            };
            let list = matches!(value, ReqVal::Rows(_))
                .then(|| {
                    // Another key of the list could be the one that has a field.
                    let start = held.map(|(_, definition)| definition);
                    let single = parts.as_ref().is_none_or(|parts| {
                        let mut keys = plan.execution.resolve_below(start, parts, instant);
                        keys.nth(1).is_none()
                    });
                    plan.execution
                        .plain_row(start, &path, target.filter(|_| single)?)
                })
                .flatten();
            // The caller path below the row, or from the root.
            let parts = || parts.unwrap_or_else(|| vec![Segment::Member(name.to_string())]);
            let at = match held {
                Some((row, _)) => input.extend_path(row, path),
                None => {
                    input.paths.push(path);
                    input.paths.len() - 1
                }
            };
            if let Some(style) = style {
                let index = input.values.len();
                SuppliedStyle::record_offset(Some(&style), &mut input, index);
                let above = row.map_or(InputStyles::ROOT, |row| rows.styles(&mut styles, row));
                let node = styles.add(above, parts());
                styles.insert(node, style);
                input.supply_at(at, value);
                self.entries.pop();
                holders.pop();
                continue;
            }
            input.supply_at(at, value);
            let parts = list.is_some().then(parts);
            holders.pop();
            let Some((name, InputValue::Rows(mut supplied))) = self.entries.pop() else {
                continue;
            };
            if let Some(storage) =
                target.and_then(|(site, label)| plan.spec_at_site(site).variants.get(&label))
            {
                for (i, record) in supplied.iter_mut().enumerate() {
                    let failure = || Error::InvalidValue {
                        path: format!("{}.{}.spec", rows.name(row, &name), i + 1),
                        message: format!(
                            "expected one of the declared imports: {}",
                            storage
                                .declaration
                                .data
                                .iter()
                                .skip(1)
                                .map(|d| d.reference.name.as_str())
                                .collect::<Vec<_>>()
                                .join(", ")
                        ),
                    };
                    let Some(InputValue::Text(tag)) = record
                        .entries
                        .iter()
                        .find(|(k, _)| k == "spec")
                        .map(|(_, v)| v)
                    else {
                        return Err(failure());
                    };
                    let alias = &storage
                        .declaration
                        .data
                        .iter()
                        .skip(1)
                        .find(|import| import.reference.name == *tag)
                        .ok_or_else(failure)?
                        .reference
                        .name;
                    for (field, _) in &mut record.entries {
                        if field != "spec" {
                            *field = format!("{alias}.{field}").into();
                        }
                    }
                }
            }
            let before = self.entries.len() - holders.len();
            if let (Some(definition), Some(parts)) = (list, parts) {
                let list = rows.lists.len();
                rows.lists.push(RowList {
                    row,
                    name,
                    parts,
                    path: at,
                    definition,
                });
                for (index, mut supplied) in supplied.into_iter().enumerate().rev() {
                    let row = rows.rows.len();
                    rows.rows.push(RowAt {
                        list,
                        position: index + 1,
                        path: None,
                        styles: None,
                    });
                    self.entries.extend(supplied.entries.drain(..).rev());
                    holders.resize(self.entries.len() - before, Some(row));
                }
            } else {
                let name = rows.name(row, &name);
                for (index, mut supplied) in supplied.into_iter().enumerate().rev() {
                    for (field, item) in supplied.entries.drain(..).rev() {
                        self.entries
                            .push((format!("{name}.{}.{field}", index + 1).into(), item));
                    }
                }
                holders.resize(self.entries.len() - before, None);
            }
        }
        if plan.execution.public_member(public, "now").is_some() {
            let path = vec![Segment::Member("now".into())];
            let key = plan
                .execution
                .key_at(instant, &path)
                .expect("BUG: clock input must be addressable");
            let style = SuppliedStyle {
                owner: Owner::Path(Vec::new()),
                style: Arc::new(clock.1),
            };
            let index = input.values.len();
            SuppliedStyle::record_offset(Some(&style), &mut input, index);
            let node = styles.add(InputStyles::ROOT, path);
            styles.insert(node, style);
            input.supply_instant(key, clock.0);
        }
        Ok((input, styles, rows.numbers.into_inner()))
    }
}

/// Build ordered input data from named entries, for example `data! { "income": 75000 }`.
#[macro_export]
macro_rules! data {
    () => { $crate::Data::new() };
    (@entry $data:ident, $path:literal : [$({$($fields:tt)*}),* $(,)?] $(, $($rest:tt)*)?) => {
        $data.extend([($path, vec![$($crate::data!{$($fields)*}),*].into())]);
        $crate::data!(@entry $data, $($($rest)*)?);
    };
    (@entry $data:ident, $path:literal : $value:expr $(, $($rest:tt)*)?) => {
        $data.extend([($path, ($value).into())]);
        $crate::data!(@entry $data, $($($rest)*)?);
    };
    (@entry $data:ident,) => {};
    ($($entries:tt)+) => {{
        let mut data = $crate::Data::new();
        $crate::data!(@entry data, $($entries)+);
        data
    }};
}

pub(crate) use crate::runtime::{path_string, segments};

#[cfg(test)]
mod tests {

    /// Every level adds one step for the list, one for the row and one for each field.
    #[test]
    fn a_deep_request_stores_each_path_step_once() {
        let depth = 1_000;
        let mut engine = crate::Engine::new();
        engine
            .load(
                "spec part
data money: measure -> unit eur: 1
data components: part list
data cost: money",
            )
            .unwrap();
        let plan = engine.plan("part").unwrap();
        let mut part = crate::data! {"cost": "1 eur"};
        for _ in 0..depth {
            part = crate::data! {"cost": "1 eur", "components": vec![part]};
        }
        let (instant, public) = plan.selection("2026").unwrap();
        let clock = crate::Effective::from("2026").resolve().unwrap();
        let (input, styles, _) = part.into_input(&plan, instant, public, clock).unwrap();
        // The root cost names its owner by the empty path from the root.
        assert_eq!(
            input.paths.iter().map(Vec::len).sum::<usize>(),
            3 * depth + 1
        );
        assert_eq!(input.entries.len(), 2 * depth + 1);
        // The root, and for each level its list, its row and its cost, and the root cost.
        assert_eq!(styles.0.len(), 3 * depth + 2);
    }

    /// Generated inputs, written rows and values, and two versions keep the paths of a deep
    /// request shared: every level adds the same number of steps.
    #[test]
    fn delivery_stores_each_path_step_of_a_deep_request_once() {
        let body = "data components: part list
data cost: number
rule total: cost + (components -> sum components.total)
";
        let written = "uses tool
uses drill: tool -> with price: 2
data tools: tool list -> add drill, drill
data rates: number list -> add 1, 2
";
        for source in [
            format!("spec part\ndata made: date\n{body}rule made_on: made"),
            format!("spec tool\ndata price: number\nspec part\n{written}{body}"),
            format!("spec part\n{body}spec part 2026-07-01\ndata extra: number\n{body}"),
        ] {
            let mut engine = crate::Engine::new();
            engine.load(&source).unwrap();
            let plan = engine.plan("part").unwrap();
            for at in ["2026-01", "2026-08"] {
                let (instant, public) = plan.selection(at).unwrap();
                let [first, second, third] = [100, 200, 300].map(|depth| {
                    let mut part = crate::data! {"cost": 1};
                    for _ in 0..depth {
                        part = crate::data! {"cost": 1, "components": vec![part]};
                    }
                    let clock = crate::Effective::from(at).resolve().unwrap();
                    let (input, ..) = part.into_input(&plan, instant, public, clock).unwrap();
                    plan.execution.delivered_size(instant, input)
                });
                // The caller paths gain a list, a row and a cost at each level.
                assert_eq!(second.1 - first.1, 300);
                assert_eq!(third.1 - second.1, 300);
                assert_eq!(second.0 - first.0, 300);
                assert_eq!(third.0 - second.0, 300);
            }
        }
    }

    /// A unit of another spec, a position of a written list and a field of a used spec are each
    /// found from the row that holds them, so their paths do not hold the path of that row.
    #[test]
    fn inputs_below_a_deep_row_share_its_path() {
        let source = "spec cash
data money: measure
  -> unit eur: 1
spec tool
data price: number
spec part
uses tool
uses cash
uses drill: tool
data tools: tool list -> add drill, drill
data rates: number list -> add 1, 2
data cost: cash.money
data components: part list
rule total: cost + (components -> sum components.total)
rule tooling: tools -> sum tools.price";
        let mut engine = crate::Engine::new();
        engine.load(source).unwrap();
        let plan = engine.plan("part").unwrap();
        let (instant, public) = plan.selection("2026").unwrap();
        let [first, second, third] = [100, 200, 300].map(|depth| {
            let mut part = crate::data! {"cost": "1 eur"};
            for _ in 0..depth {
                part = crate::data! {
                    "cost": "1 eur", "rates.2": 5, "tools.2.price": 3, "drill.price": 4,
                    "components": vec![part]
                };
            }
            let clock = crate::Effective::from("2026").resolve().unwrap();
            let (input, ..) = part.into_input(&plan, instant, public, clock).unwrap();
            let given = input.paths.iter().map(Vec::len).sum::<usize>();
            (given, plan.execution.delivered_size(instant, input))
        });
        assert_eq!(second.0 - first.0, third.0 - second.0);
        assert_eq!(second.1 .0 - first.1 .0, third.1 .0 - second.1 .0);
        assert_eq!(second.1 .1 - first.1 .1, third.1 .1 - second.1 .1);
        // A list, a row and a cost, the instance of the unit, and one, three and two steps for
        // the position, the field of the written row and the field of the used spec.
        assert_eq!(second.0 - first.0, 1_000);
    }
}
