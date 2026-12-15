mod literal;
use crate::lower::display::Format;
use crate::{
    parsing::{parser::selection_date, TimeValue},
    Error,
};
use lemma_core::{
    eval::request::RatioUnit,
    math::{naturals::from_u64, rationals::ratio},
    Span,
};
use lemma_core::{eval::request::ReqVal, math::rationals::from_i64, Input, Segment};
use rust_decimal::Decimal;
use std::{collections::BTreeMap, sync::Arc};

pub(super) struct SuppliedStyle {
    pub owner: Vec<Segment>,
    pub style: Arc<Format>,
}
pub(super) type InputStyles = BTreeMap<Vec<Segment>, SuppliedStyle>;

/// Input entries stay ordered until intake, including duplicate keys.
#[derive(Default)]
pub struct Data {
    entries: Vec<(String, InputValue)>,
    pub(super) items: usize,
}

pub enum InputValue {
    Rows(Vec<Data>),
    List(Vec<InputValue>),
    Range(Box<(InputValue, InputValue)>),
    Fraction(i64, u64),
    Amount(Decimal, String),
    Percent(Decimal),
    Permille(Decimal),
    Date(String),
    Time(String),
    Integer(i64),
    Boolean(bool),
    Text(String),
    Decimal(rust_decimal::Decimal),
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
        supplied: &Input,
        pending: &[(String, InputValue)],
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
        let field = crate::lower::string_distance::closest_name(name, candidates)?;
        let mut path = owner.to_vec();
        path.push(Segment::Member(field.to_owned()));
        let key = self.execution.key(&path)?;
        let suggestion = path_string(&path);
        if supplied.entries.iter().any(|&(i, _)| {
            supplied.paths[i].len() == key.len()
                && lemma_core::eval::query::canon::starts_with(&key, &supplied.paths[i])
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
        use lemma_core::{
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
    ) -> Result<(Vec<lemma_core::eval::heap::Seg>, usize, usize), &'static str> {
        let plan = &self.execution;
        let mut owner = segments(spelling).ok_or("invalid unit path")?;
        let Some(Segment::Member(name)) = owner.pop() else {
            return Err("expected a unit name");
        };
        let in_measure = |prefix: &[lemma_core::eval::heap::Seg], measure| {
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
                .get(path)
                .map_or(path, String::as_str);
            owner = segments(declaration).expect("BUG: checked input path");
            field = owner.pop();
        } else if let Some((Segment::Application(measure), instance)) = owner.split_last() {
            if let [prefix] = plan.keys(instance).as_slice() {
                let site = plan.site_at(prefix).ok_or("invalid unit owner")?;
                if let Some(&m) = self.formats.measure_names.get(&(site, measure.clone())) {
                    return in_measure(prefix, m).ok_or("unknown unit for measure");
                }
            }
        }
        let paths = plan.keys(&owner);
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
                if let Some(key) = plan.key(&[owner.as_slice(), receiver].concat()) {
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
        let mut prior_size: Option<std::borrow::Cow<'_, crate::lower::display::Size>> = None;
        for alias in plan.sources().definitions[site].applications.values() {
            owner.push(Segment::Application(alias.clone()));
            for path in plan.keys(&owner) {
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

impl InputValue {
    fn scalar(
        &self,
        plan: &super::Plan,
        input: &mut Input,
        path: &str,
    ) -> Result<(ReqVal, Option<SuppliedStyle>), Error> {
        let invalid = |message: &str| Error::InvalidValue {
            path: path.into(),
            message: message.into(),
        };
        let mut spelling = None;
        let mut temporal = None;
        let value = match self {
            Self::Amount(q, unit) => {
                use lemma_core::eval::request::ReqFactor;
                let (prefix, measure, label) = plan.input_unit(path, unit).map_err(invalid)?;
                spelling = Some(unit.clone());
                let value = crate::lower::decimal(q.mantissa(), q.scale());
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
            Self::Fraction(_, 0) => {
                return Err(invalid("a fraction requires a nonzero denominator"))
            }
            Self::Fraction(n, d) => {
                ReqVal::Num(ratio(*n < 0, from_u64(n.unsigned_abs()), from_u64(*d)))
            }
            Self::Percent(q) => ReqVal::Ratio(
                crate::lower::decimal(q.mantissa(), q.scale()),
                RatioUnit::Percent,
            ),
            Self::Permille(q) => ReqVal::Ratio(
                crate::lower::decimal(q.mantissa(), q.scale()),
                RatioUnit::Permille,
            ),
            Self::Date(text) => {
                let date = selection_date(text).map_err(|_| invalid("invalid date"))?;
                let at = Span {
                    file: path.into(),
                    start: 0,
                    end: text.len(),
                };
                let instant = crate::resolve::instant(&date, &at)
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
            Self::Decimal(d) => ReqVal::Num(crate::lower::decimal(d.mantissa(), d.scale())),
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
        path: &str,
    ) -> Result<(ReqVal, Option<SuppliedStyle>), Error> {
        let Self::Range(pair) = self else {
            return self.scalar(plan, input, path);
        };
        let (lo, hi) = pair.as_ref();
        let (lo, _) = lo.scalar(plan, input, path)?;
        let (hi, _) = hi.scalar(plan, input, path)?;
        let start = input.values.len();
        input.values.extend([lo, hi]);
        Ok((ReqVal::Range(start, start + 1), None))
    }
}

impl From<Vec<Data>> for InputValue {
    fn from(rows: Vec<Data>) -> Self {
        Self::Rows(rows)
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

impl Data {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, path: impl Into<String>, value: impl Into<InputValue>) {
        let value = value.into();
        // The owned tree contains each supplied element exactly once.
        self.items += match &value {
            InputValue::Rows(rows) => rows.len() + rows.iter().map(|row| row.items).sum::<usize>(),
            InputValue::List(items) => items.len(),
            _ => 0,
        };
        self.entries.push((path.into(), value));
    }

    pub(super) fn into_input(
        mut self,
        plan: &super::Plan,
    ) -> Result<(Input, InputStyles, usize), Error> {
        let mut styles = InputStyles::new();
        let mut weight = self.items;
        let mut input = Input::default();
        // Keep ownership in Data until conversion succeeds. On an error
        // its iterative destructor also handles the rejected value.
        self.entries.reverse();
        while let Some(((name, value), pending)) = self.entries.split_last_mut() {
            // The root declaration already indexes its public labels. Only
            // qualified paths and spelling changes need path translation.
            let (path, parts) = if let Some(&label) = plan.labels.get(name.as_str()) {
                (vec![lemma_core::eval::heap::Seg::Label(label)], None)
            } else {
                let parts = segments(name).ok_or_else(|| Error::InvalidPath(name.clone()))?;
                let key = plan.execution.key(&parts).ok_or_else(|| {
                    match plan.input_suggestion(&parts, &input, pending) {
                        Some(suggestion) => Error::UnknownMember {
                            path: name.clone(),
                            suggestion,
                        },
                        None => Error::InvalidPath(name.clone()),
                    }
                })?;
                (key, Some(parts))
            };
            let (value, style) = match value {
                InputValue::Rows(rows) => (ReqVal::Rows(rows.len()), None),
                InputValue::List(items) => {
                    let mut indices = Vec::with_capacity(items.len());
                    for item in items {
                        let (value, _) = item.item(plan, &mut input, name)?;
                        indices.push(input.values.len());
                        input.values.push(value);
                    }
                    (ReqVal::List(indices), None)
                }
                InputValue::Text(text) => {
                    plan.request_text(&mut input, &path, name, std::mem::take(text))?
                }
                other => other.item(plan, &mut input, name)?,
            };
            let items = match &value {
                ReqVal::Rows(n) => *n,
                ReqVal::List(items) => items.len(),
                _ => 0,
            };
            if let Some(parts) = parts.as_deref().filter(|_| items != 0) {
                // A shared key may be delivered to several selected versions.
                let extra = plan
                    .execution
                    .keys(parts)
                    .len()
                    .checked_sub(1)
                    .expect("BUG: a resolved input has a destination");
                weight = extra
                    .checked_mul(items)
                    .and_then(|n| weight.checked_add(n))
                    .ok_or(Error::Input(lemma_core::RequestError::TooLarge))?;
            }
            if let Some(style) = style {
                let key = parts.unwrap_or_else(|| vec![Segment::Member(std::mem::take(name))]);
                styles.insert(key, style);
            }
            input.supply(path, value);
            if let Some((name, InputValue::Rows(rows))) = self.entries.pop() {
                for (index, mut row) in rows.into_iter().enumerate().rev() {
                    for (field, item) in row.entries.drain(..).rev() {
                        self.entries
                            .push((format!("{name}.{}.{field}", index + 1), item));
                    }
                }
            }
        }
        Ok((input, styles, weight))
    }
}

#[macro_export]
macro_rules! data {
    () => { $crate::Data::new() };
    (@entry $data:ident, $path:literal : [$({$($fields:tt)*}),* $(,)?] $(, $($rest:tt)*)?) => {
        $data.insert($path, vec![$($crate::data!{$($fields)*}),*]);
        $crate::data!(@entry $data, $($($rest)*)?);
    };
    (@entry $data:ident, $path:literal : $value:expr $(, $($rest:tt)*)?) => {
        $data.insert($path, $value);
        $crate::data!(@entry $data, $($($rest)*)?);
    };
    (@entry $data:ident,) => {};
    ($($entries:tt)+) => {{
        let mut data = $crate::Data::new();
        $crate::data!(@entry data, $($entries)+);
        data
    }};
}

pub(super) fn segments(path: &str) -> Option<Vec<Segment>> {
    let mut parts = Vec::new();
    let mut names = path.split('.').peekable();
    while let Some(name) = names.next() {
        if name.is_empty()
            || name.starts_with('#')
            || name.contains(['[', ']'])
            || name.bytes().all(|c| c.is_ascii_digit())
        {
            return None;
        }
        let name = name.to_ascii_lowercase();
        if let Some(digits) = names.next_if(|s| s.bytes().all(|c| c.is_ascii_digit())) {
            let position = digits.parse::<std::num::NonZeroUsize>().ok()?;
            parts.push(Segment::Member(name));
            parts.push(Segment::Position(position.get()));
        } else if names.peek().is_some() {
            parts.push(Segment::Application(name));
        } else {
            parts.push(Segment::Member(name));
        }
    }
    Some(parts)
}

pub(crate) fn path_string(path: &[Segment]) -> String {
    use std::fmt::Write;
    let mut result = String::new();
    for part in path {
        match part {
            Segment::Member(name) | Segment::Application(name) => {
                if !result.is_empty() {
                    result.push('.');
                }
                result.push_str(name);
            }
            Segment::Position(i) => {
                write!(result, ".{i}").expect("BUG: writing to a string cannot fail")
            }
        }
    }
    result
}
