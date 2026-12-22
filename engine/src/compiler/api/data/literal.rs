//! Exact numeric request strings reuse the declaration parser for unit spelling.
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
    pub(super) fn input_target(&self, key: &[Seg]) -> Option<(usize, PrimitiveKind)> {
        let (Seg::Label(label), prefix) = key.split_last()? else {
            return None;
        };
        let site = if prefix.is_empty() {
            0
        } else {
            self.execution.site_at(prefix)?
        };
        self.formats
            .input_kinds
            .get(&(site, *label))
            .map(|kind| (site, *kind))
    }

    pub(super) fn numeric_input(
        &self,
        key: &[Seg],
        path: &str,
        text: &str,
    ) -> Result<Option<InputValue>, Error> {
        let Some((_, kind)) = self.input_target(key) else {
            return Ok(None);
        };
        let invalid = |message: String| Error::InvalidValue {
            path: path.to_owned(),
            message,
        };
        let raw = text.trim();
        if kind == PrimitiveKind::Number {
            return match raw.parse::<crate::Rational>() {
                Ok(q) => Ok(Some(InputValue::Number(q))),
                Err(crate::RationalError::Malformed) if !raw.contains('/') => Ok(None),
                Err(e) => Err(invalid(e.to_string())),
            };
        }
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
        // For a fraction the denominator carries the unit. The ordinary
        // literal parser checks that unit and consumes the entire suffix.
        let fraction = raw.split_once('/');
        let literal = fraction.map_or(raw, |(_, den)| den);
        let (value, unit) = match input_literal(literal).map_err(|_| malformed())? {
            ParsedValue::NumberWithUnit(value, unit) => (value, unit),
            ParsedValue::Number(_) => return Err(invalid(format!("{kind} requires a unit"))),
            _ => return Err(malformed()),
        };
        let value = if fraction.is_some() {
            let magnitude = if raw.ends_with('%') {
                raw.trim_end_matches('%')
            } else {
                let (number, suffix) = raw
                    .split_at_checked(raw.len().saturating_sub(unit.len()))
                    .ok_or_else(malformed)?;
                if !suffix.eq_ignore_ascii_case(&unit) {
                    return Err(malformed());
                }
                number.trim_end()
            };
            magnitude
                .parse::<crate::Rational>()
                .map_err(|e| invalid(e.to_string()))?
        } else {
            value.into()
        };
        if kind == PrimitiveKind::Measure {
            if matches!(unit.as_str(), "percent" | "permille") {
                return Err(invalid("expected a measure unit".into()));
            }
            return Ok(Some(InputValue::Amount(value, unit)));
        }
        Ok(Some(InputValue::Ratio(value, unit)))
    }
    pub(super) fn request_ratio(
        &self,
        input: &Input,
        site: usize,
        path: &str,
        magnitude: &crate::Rational,
        unit: &str,
    ) -> Result<(ReqVal, Option<SuppliedStyle>), Error> {
        let invalid = |message: String| Error::InvalidValue {
            path: path.into(),
            message,
        };
        let unit = unit.to_ascii_lowercase();
        let builtin = match unit.as_str() {
            "percent" | "%" => Some(RatioUnit::Percent),
            "permille" | "%%" => Some(RatioUnit::Permille),
            _ => None,
        };
        if let Some(scale) = builtin {
            let value = ReqVal::Ratio(magnitude.clone(), scale);
            let style = self.supplied_style(input, &value, None);
            return Ok((value, style));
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
        let Exact::Value(canonical) = divide(magnitude, factor) else {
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
