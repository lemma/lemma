//! Input guidance and the units available on a planned member.
use super::Plan;
use crate::{
    lower::display::Format,
    parsing::{ParsedValue, PrimitiveKind},
};

impl Plan {
    /// Resolve a static chain of uses aliases to its declaring spec.
    /// A runtime selection has no unique declaration before evaluation.
    pub fn identity_at(&self, alias: &str) -> Option<&lemma_core::Identity> {
        let mut path = super::data::segments(alias)?;
        let last = path.last_mut()?;
        if let lemma_core::Segment::Member(name) = last {
            *last = lemma_core::Segment::Application(std::mem::take(name));
        }
        let keys = self.execution.keys(&path);
        let [key] = keys.as_slice() else { return None };
        let d = self.execution.site_at(key)?;
        Some(&self.execution.sources().definitions[d].identity)
    }

    /// A suggested value is guidance only. It never supplies the input.
    pub fn suggestion(&self, input: &str) -> Option<&ParsedValue> {
        let label = self.labels.get(&input.to_ascii_lowercase())?;
        self.formats.suggestions.get(&(0, *label))
    }

    /// Data expose units declared by their type and its ancestors. A computed
    /// value can use all units of its resolved family in the owning instance.
    pub fn units(&self, member: &str) -> Option<Vec<&str>> {
        let label = *self.labels.get(&member.to_ascii_lowercase())?;
        let mut names = match self.primitive(member)? {
            PrimitiveKind::Ratio | PrimitiveKind::RatioRange => vec!["percent", "permille"],
            PrimitiveKind::Measure | PrimitiveKind::MeasureRange => Vec::new(),
            _ => return None,
        };
        if label < self.declaration.declaration.data.len() {
            if let Some(units) = self.formats.declared_units.get(&(0, label)) {
                for name in units {
                    if !names.contains(&name.as_str()) {
                        names.push(name);
                    }
                }
                return Some(names);
            }
        } else if !names.is_empty() {
            for (_, name, _) in self.formats.ratio_units.get(&0).into_iter().flatten() {
                if !names.contains(&name.as_str()) {
                    names.push(name);
                }
            }
        }
        if !names.is_empty() {
            return Some(names);
        }
        let table = self.measure_table(label)?;
        Some(
            self.formats
                .units
                .get(&table)?
                .keys()
                .map(String::as_str)
                .collect(),
        )
    }

    fn measure_table(&self, label: usize) -> Option<(usize, usize)> {
        let (receiver, measure) = self.measure_receiver(0, label)?;
        let owner = self.execution.site_at(&self.execution.key(receiver)?)?;
        Some((owner, measure))
    }

    pub(super) fn measure_receiver(
        &self,
        site: usize,
        label: usize,
    ) -> Option<(&[lemma_core::Segment], usize)> {
        let style = self.formats.styles.get(&(site, label))?.as_ref();
        let style = match style {
            Format::Range(Some(left), _) => left.as_ref(),
            s => s,
        };
        let Format::Amount {
            measure, receiver, ..
        } = style
        else {
            return None;
        };
        Some((receiver, *measure))
    }

    /// Decimal magnitude of a literal bound or suggestion in a static unit.
    /// Without a target unit this returns the canonical magnitude. Dynamic
    /// scales require an actual request and have no plan-time magnitude.
    pub fn constraint_magnitude(
        &self,
        member: &str,
        value: &ParsedValue,
        target: Option<&str>,
    ) -> Option<String> {
        use lemma_core::math::rationals::{divide, multiply, parts, Exact};
        let ParsedValue::NumberWithUnit(number, unit) = value else {
            return None;
        };
        let literal = crate::lower::decimal(number.mantissa(), number.scale());
        let unit = unit.rsplit('.').next()?;
        let amount = match self.primitive(member)? {
            PrimitiveKind::Ratio | PrimitiveKind::RatioRange => {
                let Exact::Value(canonical) =
                    divide(&literal, &self.formats.ratio_factor(0, unit)?)
                else {
                    return None;
                };
                if let Some(target) = target {
                    let Exact::Value(amount) =
                        multiply(&canonical, &self.formats.ratio_factor(0, target)?)
                    else {
                        return None;
                    };
                    amount
                } else {
                    canonical
                }
            }
            PrimitiveKind::Measure | PrimitiveKind::MeasureRange => {
                let label = *self.labels.get(&member.to_ascii_lowercase())?;
                let (owner, measure) = self.measure_table(label)?;
                let size = |name| self.formats.unit_size(owner, measure, name)?.constant();
                let Exact::Value(canonical) = multiply(&literal, &size(unit)?) else {
                    return None;
                };
                if let Some(target) = target {
                    let Exact::Value(amount) = divide(&canonical, &size(target)?) else {
                        return None;
                    };
                    amount
                } else {
                    canonical
                }
            }
            _ => return None,
        };
        let value = parts(&amount);
        Some(super::decimal::render(
            value.is_negative(),
            value.numerator(),
            value.denominator(),
        ))
    }
}

impl serde::Serialize for super::Spec {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        #[derive(serde::Serialize)]
        struct Declaration<'a> {
            name: &'a str,
            source: &'a str,
            location: lemma_core::Span,
        }
        let spec = &self.declaration;
        let declaration = |name, location: &crate::parsing::Source| Declaration {
            name,
            source: self
                .source
                .get(location.span.start..location.span.end)
                .expect("BUG: declaration lies within its source"),
            location: crate::resolve::span(location),
        };
        let mut output = serializer.serialize_struct("Spec", 10)?;
        output.serialize_field("repository", &self.repository)?;
        output.serialize_field("dependency", &self.dependency)?;
        output.serialize_field("name", &spec.name)?;
        output.serialize_field(
            "effective_from",
            &spec.effective_from.as_ref().map(ToString::to_string),
        )?;
        output.serialize_field("global", &spec.global)?;
        output.serialize_field("location", &self.location)?;
        output.serialize_field("commentary", &spec.commentary)?;
        output.serialize_field(
            "metadata",
            &spec
                .meta_fields
                .iter()
                .map(|m| declaration(&m.key, &m.source_location))
                .collect::<Vec<_>>(),
        )?;
        output.serialize_field(
            "data",
            &spec
                .data
                .iter()
                .map(|d| declaration(&d.reference.name, &d.source_location))
                .collect::<Vec<_>>(),
        )?;
        output.serialize_field(
            "rules",
            &spec
                .rules
                .iter()
                .map(|r| declaration(&r.name, &r.source_location))
                .collect::<Vec<_>>(),
        )?;
        output.end()
    }
}
