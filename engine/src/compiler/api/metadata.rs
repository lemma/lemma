//! Input guidance and the units available on a planned member.
use super::{Error, Plan};
use crate::compiler::{
    lower::display::Format,
    parsing::{ParsedValue, PrimitiveKind},
};

/// Shape of one writable input in a selected plan.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InputKind {
    Scalar(PrimitiveKind),
    List(PrimitiveKind),
    Rows,
}

impl Plan {
    pub(super) fn input_member(&self, instant: u64, input: &str) -> Option<(usize, usize)> {
        self.member_at(instant, &super::data::segments(input)?)
    }

    fn member_at(
        &self,
        instant: u64,
        segments: &[crate::runtime::Segment],
    ) -> Option<(usize, usize)> {
        let path = self.execution.key_at(instant, segments)?;
        let (crate::runtime::eval::heap::Seg::Label(label), prefix) = path.split_last()? else {
            return None;
        };
        Some((self.execution.site_at(prefix)?, *label))
    }

    /// Resolve a caller path, including one-based positions in nested row lists.
    pub fn input_kind<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        path: &str,
    ) -> Result<InputKind, Error> {
        let (instant, public) = self.selection(effective_at)?;

        super::data::check_clock_path(path)?;
        let path = path.to_ascii_lowercase();
        let invalid = || Error::InvalidPath(path.clone());
        let segments = super::data::segments(&path).ok_or_else(invalid)?;
        let mut key = self.member_at(instant, &segments).ok_or_else(invalid)?;
        let numbered = &self.formats.references.numbered;
        if !numbered.is_empty() {
            if let Some(position) = segments
                .iter()
                .position(|s| matches!(s, crate::runtime::Segment::Position(_)))
            {
                if self
                    .member_at(instant, &segments[..position])
                    .is_some_and(|list| numbered.contains_key(&list))
                    && !self.execution.written_input(instant, &segments)
                {
                    return Err(invalid());
                }
            }
        }
        // The root may supply an input which a recursive list binds on
        // its children. The definition and label alone cannot distinguish them.
        if matches!(
            segments.as_slice(),
            [.., crate::runtime::Segment::Position(_), _]
        ) && !self.execution.written_input(instant, &segments)
        {
            return Err(invalid());
        }
        let cell = self.execution.cell_list(key);
        if let Some(list) = cell {
            key.1 = list;
        }
        // Repository inputs live at a generated root label outside the authored fields.
        if !self.formats.references.writable.contains(&key)
            && !self
                .formats
                .repository_declarations
                .contains_key(&(public, path.clone()))
        {
            return Err(Error::InvalidValue {
                path,
                message: "member is sealed and cannot be supplied".into(),
            });
        }
        if self.formats.rows.contains_key(&key) {
            return Ok(InputKind::Rows);
        }
        let ty = self.formats.member_types.get(&key).ok_or_else(invalid)?;
        let kind = ty.kind.ok_or_else(invalid)?;
        Ok(if ty.list && cell.is_none() {
            InputKind::List(kind)
        } else {
            InputKind::Scalar(kind)
        })
    }

    /// Resolve a static chain of uses aliases to its declaring spec.
    /// A runtime selection has no unique declaration before evaluation.
    pub fn identity_at<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        alias: &str,
    ) -> Option<&crate::runtime::Identity> {
        let (instant, _) = self.selection(effective_at).ok()?;

        let mut path = super::data::segments(alias)?;
        let last = path.last_mut()?;
        if let crate::runtime::Segment::Member(name) = last {
            *last = crate::runtime::Segment::Application(std::mem::take(name));
        }
        let keys = self
            .execution
            .resolve_keys(&path, instant)
            .collect::<Vec<_>>();
        let [key] = keys.as_slice() else { return None };
        let d = self.execution.site_at(key)?;
        Some(&self.execution.sources().definitions[d].identity)
    }

    /// A suggested value is guidance only. It never supplies the input.
    pub fn suggestion<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        input: &str,
    ) -> Option<&ParsedValue> {
        let (_, public) = self.selection(effective_at).ok()?;

        let label = self.labels[&public].get(&input.to_ascii_lowercase())?;
        self.formats.suggestions.get(&(public, *label))
    }

    /// Data expose units declared by their type and its ancestors. A computed
    /// value can use all units of its resolved family in the owning instance.
    pub fn units<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        member: &str,
    ) -> Option<Vec<&str>> {
        let (instant, public) = self.selection(effective_at).ok()?;

        let label = *self.labels[&public].get(&member.to_ascii_lowercase())?;
        let mut names = match self.primitive_at(public, member)? {
            PrimitiveKind::Ratio | PrimitiveKind::RatioRange => vec!["percent", "permille"],
            PrimitiveKind::Measure | PrimitiveKind::MeasureRange => Vec::new(),
            _ => return None,
        };
        if label < self.spec_at_site(public).declaration.data.len() {
            if let Some(units) = self.formats.declared_units.get(&(public, label)) {
                for name in units {
                    if !names.contains(&name.as_str()) {
                        names.push(name);
                    }
                }
                return Some(names);
            }
        } else if !names.is_empty() {
            for (_, name, _) in self.formats.ratio_units.get(&public).into_iter().flatten() {
                if !names.contains(&name.as_str()) {
                    names.push(name);
                }
            }
        }
        if !names.is_empty() {
            return Some(names);
        }
        if let Some(table) = self
            .measure_table(instant, public, label)
            .and_then(|key| self.formats.units.get(&key))
        {
            return Some(table.keys().map(String::as_str).collect());
        }
        // A rule can return a computed instance, such as the holder of
        // the first row. Its path is available only on the answer, but
        // the resolved display unit is already known to the plan.
        let Format::Amount { name, .. } = self.formats.styles.get(&(public, label))?.as_ref()
        else {
            return None;
        };
        Some(vec![name
            .rsplit('.')
            .next()
            .expect("BUG: resolved unit name")])
    }

    fn measure_table(&self, instant: u64, public: usize, label: usize) -> Option<(usize, usize)> {
        let (receiver, measure) = self.measure_receiver(public, label)?;
        let owner = self
            .execution
            .site_at(&self.execution.key_at(instant, receiver)?)?;
        Some((owner, measure))
    }

    pub(super) fn measure_receiver(
        &self,
        site: usize,
        label: usize,
    ) -> Option<(&[crate::runtime::Segment], usize)> {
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
    pub fn constraint_magnitude<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        member: &str,
        value: &ParsedValue,
        target: Option<&str>,
    ) -> Option<String> {
        let (instant, public) = self.selection(effective_at).ok()?;

        use crate::runtime::math::rationals::{divide, multiply, parts, Exact};
        let ParsedValue::NumberWithUnit(number, unit) = value else {
            return None;
        };
        let literal = number.rational();
        let unit = unit.rsplit('.').next()?;
        let amount = match self.primitive_at(public, member)? {
            PrimitiveKind::Ratio | PrimitiveKind::RatioRange => {
                let Exact::Value(canonical) =
                    divide(&literal, &self.formats.ratio_factor(public, unit)?)
                else {
                    return None;
                };
                if let Some(target) = target {
                    let Exact::Value(amount) =
                        multiply(&canonical, &self.formats.ratio_factor(public, target)?)
                    else {
                        return None;
                    };
                    amount
                } else {
                    canonical
                }
            }
            PrimitiveKind::Measure | PrimitiveKind::MeasureRange => {
                let label = *self.labels[&public].get(&member.to_ascii_lowercase())?;
                let (owner, measure) = self.measure_table(instant, public, label)?;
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
            location: crate::runtime::Span,
        }
        let spec = &self.declaration;
        let declaration = |name, location: &crate::compiler::parsing::Source| Declaration {
            name,
            source: self
                .source
                .get(location.span.start..location.span.end)
                .expect("BUG: declaration lies within its source"),
            location: crate::compiler::resolve::span(location),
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
