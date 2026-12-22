use super::{on_demand, segments, Outcome, Target, Value};
use crate::compiler::{parsing::ParsedValue, Plan};
use crate::runtime::{eval::heap::Seg, Segment};
use std::collections::BTreeSet;

/// A suggested input spelling. Booleans can be supplied directly.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, serde::Serialize)]
#[serde(untagged)]
pub enum Choice {
    Boolean(bool),
    Literal(String),
}

impl From<&ParsedValue> for Choice {
    fn from(value: &ParsedValue) -> Self {
        match value {
            ParsedValue::Boolean(v) => Self::Boolean(v.into()),
            other => Self::Literal(other.to_string()),
        }
    }
}

impl crate::compiler::lower::display::Choices {
    fn static_literals(&self) -> Option<&[ParsedValue]> {
        (!self.selected && self.rules.is_empty()).then_some(&self.literals)
    }
}

impl Plan {
    /// The complete set of literal choices, when independent of the request.
    pub fn options<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        input: &str,
    ) -> Option<Vec<Choice>> {
        let (instant, _) = self.selection(effective_at).ok()?;

        self.literal_choices(self.input_member(instant, input)?)
    }

    /// Exact option literals for a writable scalar with a single static caller path.
    /// An empty slice means there is no option constraint. Unknown, bound, row,
    /// request-selected and rule-constrained inputs return `None`. Use
    /// [`Outcome::options`] for choices that depend on the evaluation.
    pub fn static_options<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        input: &str,
    ) -> Option<&[ParsedValue]> {
        let effective_at = effective_at.into();
        let (instant, _) = self.selection(effective_at).ok()?;

        if !matches!(
            self.input_kind(effective_at, input),
            Ok(crate::InputKind::Scalar(_))
        ) {
            return None;
        }
        let path = segments(input)?;
        if path.iter().any(|part| matches!(part, Segment::Position(_))) {
            return None;
        }
        let keys = self
            .execution
            .resolve_keys(&path, instant)
            .collect::<Vec<_>>();
        let [key] = keys.as_slice() else { return None };
        let (Seg::Label(label), prefix) = key.split_last()? else {
            return None;
        };
        let key = (self.execution.site_at(prefix)?, *label);
        match self.formats.choices.get(&key) {
            None => Some(&[]),
            Some(choices) => choices.static_literals(),
        }
    }

    pub(in crate::compiler::api) fn literal_choices(
        &self,
        key: (usize, usize),
    ) -> Option<Vec<Choice>> {
        let choices = self.formats.choices.get(&key)?.static_literals()?;
        Some(choices.iter().map(Choice::from).collect())
    }
}

impl Outcome {
    /// Choices for a needed input, including list rules evaluated in this answer.
    /// An unresolved list element prevents presenting an incomplete menu.
    pub fn options(&self, input: &str) -> Option<Vec<Choice>> {
        if !self.needed().contains(input) {
            return None;
        }
        let mut path = segments(input)?;
        let key = self.0.state.borrow().key(&path)?;
        let (Seg::Label(label), prefix) = key.split_last()? else {
            return None;
        };
        let plan = &self.0.formats.execution;
        let site = plan.site_at(prefix)?;
        let choices = self.0.formats.choices.get(&(site, *label))?;
        if choices.selected {
            return None;
        }
        let mut values: Vec<_> = choices.literals.iter().map(Choice::from).collect();
        let mut seen: BTreeSet<_> = values.iter().cloned().collect();
        path.pop();
        for &(owner, rule) in &choices.rules {
            if owner != site {
                return None;
            }
            let name = &plan.sources().definitions[owner].members[&rule].name;
            path.push(Segment::Member(name.clone()));
            let list = on_demand(self.0.state.borrow_mut().outcome_at(&path))?;
            let Value::List { len } = super::decode_result(&self.0.state, list)? else {
                return None;
            };
            for position in 1..=len {
                path.push(Segment::Position(position));
                let item = on_demand(self.0.state.borrow_mut().outcome_at(&path))?;
                let item = Outcome::new(
                    self.0.state.clone(),
                    Target::Nested(path.clone()),
                    self.0.formats.clone(),
                    item,
                );
                let choice = match item.value()? {
                    Value::Boolean(v) => Choice::Boolean(v),
                    Value::Text(s) => Choice::Literal(s),
                    _ => Choice::Literal(item.format()?.to_owned()),
                };
                if seen.insert(choice.clone()) {
                    values.push(choice);
                }
                path.pop();
            }
            path.pop();
        }
        Some(values)
    }
}
