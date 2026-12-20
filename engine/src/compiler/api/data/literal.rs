//! Scalar convenience inputs use the same literal grammar as a declaration.
//! A text field always receives the original bytes, including whitespace.
use super::{Error, Format, Input, InputValue, RatioUnit, ReqVal, SuppliedStyle};
use crate::compiler::{
    api::Plan,
    parsing::{parser::input_literal, ParsedValue, PrimitiveKind},
};
use crate::runtime::{
    eval::heap::Seg,
    math::rationals::{divide, from_i64, multiply, Exact},
};
use std::sync::Arc;

impl Plan {
    pub(super) fn request_text(
        &self,
        input: &mut Input,
        instant: u64,
        key: &[Seg],
        path: &str,
        text: String,
    ) -> Result<(ReqVal, Option<SuppliedStyle>), Error> {
        let target = key.split_last().and_then(|(last, prefix)| {
            let Seg::Label(label) = last else { return None };
            let site = if prefix.is_empty() {
                0
            } else {
                self.execution.site_at(prefix)?
            };
            self.formats
                .input_kinds
                .get(&(site, *label))
                .map(|kind| (site, kind))
        });
        let Some((site, kind)) = target else {
            return InputValue::Text(text).item(self, input, instant, path);
        };
        let invalid = |message: String| Error::InvalidValue {
            path: path.to_owned(),
            message,
        };
        let raw = text.trim();
        if raw.is_empty() {
            return Err(invalid(format!("{kind} cannot be empty")));
        }
        let malformed = || invalid(format!("invalid {kind} literal"));
        if raw
            .split_once('%')
            .is_some_and(|(magnitude, _)| magnitude.ends_with(char::is_whitespace))
        {
            return Err(malformed());
        }
        let (value, unit) = match input_literal(raw).map_err(|_| malformed())? {
            ParsedValue::NumberWithUnit(value, unit) => (value, unit),
            ParsedValue::Number(_) => return Err(invalid(format!("{kind} requires a unit"))),
            _ => return Err(malformed()),
        };
        if *kind == PrimitiveKind::Measure {
            if matches!(unit.as_str(), "percent" | "permille") {
                return Err(invalid("expected a measure unit".into()));
            }
            return InputValue::Amount(value, unit).item(self, input, instant, path);
        }
        match unit.as_str() {
            "percent" => return InputValue::Percent(value).item(self, input, instant, path),
            "permille" => return InputValue::Permille(value).item(self, input, instant, path),
            _ => {}
        }
        let (qualifier, name) = unit
            .rsplit_once('.')
            .map_or((None, unit.as_str()), |(owner, name)| (Some(owner), name));
        let mut factors = self
            .formats
            .ratio_units
            .get(&site)
            .into_iter()
            .flatten()
            .filter(|(owner, label, _)| label == name && qualifier.is_none_or(|q| q == owner))
            .map(|(_, _, factor)| factor);
        let factor = factors
            .next()
            .ok_or_else(|| invalid(format!("unknown ratio unit '{unit}'")))?;
        if factors.next().is_some() {
            return Err(invalid(format!("ambiguous ratio unit '{unit}'")));
        }
        // Core accepts percent and permille. Convert named units exactly
        // and retain their factor for answer-local presentation.
        let magnitude = value.rational();
        let Exact::Value(canonical) = divide(&magnitude, factor) else {
            return Err(invalid("ratio exceeds the exact limit".into()));
        };
        let Exact::Value(percent) = multiply(&canonical, &from_i64(100)) else {
            return Err(invalid("ratio exceeds the exact limit".into()));
        };
        Ok((
            ReqVal::Ratio(percent, RatioUnit::Percent),
            Some(SuppliedStyle {
                owner: Vec::new(),
                style: Arc::new(Format::Ratio(unit, factor.clone())),
            }),
        ))
    }
}
