mod literal;
use crate::compiler::lower::display::Format;
use crate::compiler::DecimalNumber;
use crate::compiler::{
    parsing::{parser::selection_date, TimeValue},
    Error,
};
use crate::runtime::{eval::heap::Seg, eval::request::RatioUnit, Span};
use crate::runtime::{eval::request::ReqVal, math::rationals::from_i64, Input, Segment};
use crate::Rational;
use std::{borrow::Cow, collections::BTreeMap, sync::Arc};

pub(super) struct SuppliedStyle {
    pub owner: Vec<Segment>,
    pub style: Arc<Format>,
}
impl SuppliedStyle {
    fn record_offset(style: Option<&Self>, input: &mut Input, index: usize) {
        if let Some(Format::Date(_, Some(zone)) | Format::Time(Some(zone))) =
            style.map(|s| s.style.as_ref())
        {
            input.offsets.insert(index, zone.offset_minutes);
        }
    }
}
pub(super) type InputStyles = BTreeMap<Vec<Segment>, SuppliedStyle>;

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
    fn input_suggestion(
        &self,
        parts: &[Segment],
        instant: u64,
        supplied: &Input,
        pending: &[(Cow<'static, str>, InputValue)],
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
        if supplied.entries.iter().any(|&(i, _)| {
            supplied.paths[i].len() == key.len()
                && key
                    .iter()
                    .zip(&supplied.paths[i])
                    .all(|(&a, &b)| crate::runtime::eval::heap::same_seg(a, b))
        }) || pending
            .iter()
            .any(|(path, _)| path.eq_ignore_ascii_case(&suggestion))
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
                let prefix = &input.paths[factor.path];
                let owner = self
                    .execution
                    .caller_path(prefix)
                    .expect("BUG: resolved input unit has a caller path");
                let definition = self
                    .execution
                    .site_at(prefix)
                    .expect("BUG: resolved input unit has an owner");
                let bare = name.rsplit('.').next().expect("BUG: resolved unit name");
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
                    owner: Vec::new(),
                    style: Arc::new(Format::Ratio(name.into(), factor)),
                })
            }
            _ => None,
        }
    }

    fn input_unit(
        &self,
        path: &str,
        spelling: &str,
        instant: u64,
    ) -> Result<(Vec<crate::runtime::eval::heap::Seg>, usize, usize), &'static str> {
        let plan = &self.execution;
        let mut owner = segments(spelling).ok_or("invalid unit path")?;
        let Some(Segment::Member(name)) = owner.pop() else {
            return Err("expected a unit name");
        };
        let in_measure = |prefix: &[crate::runtime::eval::heap::Seg], measure| {
            let site = plan.site_at(prefix)?;
            plan.sources().definitions[site]
                .sizes
                .iter()
                .find_map(|(&(id, label), decl)| {
                    (measure == id && decl.name == name).then(|| (prefix.to_vec(), measure, label))
                })
        };
        let mut field = None;
        if owner.is_empty() {
            let declaration = self
                .formats
                .repository_declarations
                .get(&(
                    plan.definition_at(instant).expect("BUG: covered request"),
                    path.to_owned(),
                ))
                .map_or(path, String::as_str);
            owner = segments(declaration).expect("BUG: checked input path");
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
                    return in_measure(prefix, m).ok_or("unknown unit for measure");
                }
            }
        }
        let paths = plan.resolve_keys(&owner, instant).collect::<Vec<_>>();
        let [prefix] = paths.as_slice() else {
            return Err("unit requires one instance");
        };
        let site = plan.site_at(prefix).ok_or("invalid unit owner")?;
        // A bare spelling on typed input belongs first to its declared
        // measure, even when another table in the scope uses that spelling.
        if let Some(Segment::Member(member)) = &field {
            let definition = &plan.sources().definitions[site];
            if let Some((receiver, measure)) = definition
                .label(member)
                .and_then(|label| self.measure_receiver(site, label))
            {
                if let Some(key) = plan
                    .resolve_keys(&[owner.as_slice(), receiver].concat(), instant)
                    .next()
                {
                    if let Some(unit) = in_measure(&key, measure) {
                        return Ok(unit);
                    }
                }
            }
        }
        if let Some((measure, label)) = plan.unit_at(prefix, &name) {
            return Ok((prefix.clone(), measure, label));
        }
        if field.is_none() {
            return Err("unknown or ambiguous unit");
        }
        let mut resolved = None;
        let mut prior_size: Option<std::borrow::Cow<'_, crate::compiler::lower::display::Size>> =
            None;
        for alias in plan.sources().definitions[site].applications.values() {
            owner.push(Segment::Application(alias.clone()));
            for path in plan.resolve_keys(&owner, instant) {
                if let Some((measure, label)) = plan.unit_at(&path, &name) {
                    let definition = plan
                        .site_at(&path)
                        .expect("BUG: a resolved unit belongs to a definition");
                    let size = self.formats.unit_size(definition, measure, &name);
                    if let Some((_, first, _)) = &resolved {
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
                    resolved = Some((path, measure, label));
                }
            }
            owner.pop();
        }
        resolved.ok_or("unknown or ambiguous unit")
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
        path: &str,
        key: &[Seg],
    ) -> Result<(ReqVal, Option<SuppliedStyle>), Error> {
        let invalid = |message: &str| Error::InvalidValue {
            path: path.into(),
            message: message.into(),
        };
        let mut spelling = None;
        let mut temporal = None;
        let parsed = match self {
            Self::Text(text) => plan.numeric_input(key, path, text)?,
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
                let (prefix, measure, label) =
                    plan.input_unit(path, unit, instant).map_err(invalid)?;
                spelling = Some(unit.clone());
                let value = q.clone();
                let id = input.paths.len();
                input.paths.push(prefix);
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
                    .input_target(key)
                    .ok_or_else(|| invalid("expected a ratio field"))?;
                return plan.request_ratio(input, site, path, q, unit);
            }
            Self::Percent(q) => ReqVal::Ratio(q.rational(), RatioUnit::Percent),
            Self::Permille(q) => ReqVal::Ratio(q.rational(), RatioUnit::Permille),
            Self::Date(text) => {
                let date = selection_date(text).map_err(|_| invalid("invalid date"))?;
                let at = Span {
                    file: path.into(),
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
                owner: Vec::new(),
                style: Arc::new(style),
            })
            .or_else(|| plan.supplied_style(input, &value, spelling));
        Ok((value, style))
    }

    fn item(
        &self,
        plan: &super::Plan,
        input: &mut Input,
        instant: u64,
        path: &str,
        key: &[Seg],
    ) -> Result<(ReqVal, Option<SuppliedStyle>), Error> {
        let Self::Range(pair) = self else {
            return self.scalar(plan, input, instant, path, key);
        };
        let (lo, hi) = pair.as_ref();
        let (lo, first) = lo.scalar(plan, input, instant, path, key)?;
        let (hi, last) = hi.scalar(plan, input, instant, path, key)?;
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
    ) -> Result<(Input, InputStyles), Error> {
        let mut styles = InputStyles::new();
        let mut input = Input::default();
        // Keep ownership in Data until conversion succeeds. On an error
        // its iterative destructor also handles the rejected value.
        self.entries.reverse();
        while let Some(((name, value), pending)) = self.entries.split_last_mut() {
            check_clock_path(name)?;
            // The root declaration already indexes its public labels. Only
            // qualified paths and spelling changes need path translation.
            let (path, parts) = if let Some(&label) = plan.labels[&public]
                .get(name.as_ref())
                .filter(|_| public == 0)
            {
                (vec![crate::runtime::eval::heap::Seg::Label(label)], None)
            } else {
                let parts = segments(name).ok_or_else(|| Error::InvalidPath(name.to_string()))?;
                let key = plan.execution.key_at(instant, &parts).ok_or_else(|| {
                    match plan.input_suggestion(&parts, instant, &input, pending) {
                        Some(suggestion) => Error::UnknownMember {
                            path: name.to_string(),
                            suggestion,
                        },
                        None => Error::InvalidPath(name.to_string()),
                    }
                })?;
                (key, Some(parts))
            };
            let (value, style) = match value {
                InputValue::Rows(rows) => (ReqVal::Rows(rows.len()), None),
                InputValue::List(items) => {
                    let mut indices = Vec::with_capacity(items.len());
                    for item in items {
                        let (value, style) = item.item(plan, &mut input, instant, name, &path)?;
                        let index = input.values.len();
                        SuppliedStyle::record_offset(style.as_ref(), &mut input, index);
                        indices.push(input.values.len());
                        input.values.push(value);
                    }
                    (ReqVal::List(indices), None)
                }
                other => other.item(plan, &mut input, instant, name, &path)?,
            };
            if let Some(style) = style {
                let key = parts
                    .unwrap_or_else(|| vec![Segment::Member(std::mem::take(name).into_owned())]);
                let index = input.values.len();
                SuppliedStyle::record_offset(Some(&style), &mut input, index);
                styles.insert(key, style);
            }
            input.supply(path, value);
            if let Some((name, InputValue::Rows(rows))) = self.entries.pop() {
                for (index, mut row) in rows.into_iter().enumerate().rev() {
                    for (field, item) in row.entries.drain(..).rev() {
                        self.entries
                            .push((format!("{name}.{}.{field}", index + 1).into(), item));
                    }
                }
            }
        }
        if plan.execution.public_member(public, "now").is_some() {
            let path = vec![Segment::Member("now".into())];
            let key = plan
                .execution
                .key_at(instant, &path)
                .expect("BUG: clock input must be addressable");
            let style = SuppliedStyle {
                owner: Vec::new(),
                style: Arc::new(clock.1),
            };
            let index = input.values.len();
            SuppliedStyle::record_offset(Some(&style), &mut input, index);
            styles.insert(path, style);
            input.supply_instant(key, clock.0);
        }
        Ok((input, styles))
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
