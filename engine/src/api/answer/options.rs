use super::{segments, Outcome, Target, Value};
use crate::{parsing::ParsedValue, Plan};
use lemma_core::{eval::heap::Seg, Segment};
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

impl Plan {
    /// The complete set of literal choices, when independent of the request.
    pub fn options(&self, input: &str) -> Option<Vec<Choice>> {
        let path = self.execution.key(&segments(input)?)?;
        let (Seg::Label(label), prefix) = path.split_last()? else {
            return None;
        };
        let site = self.execution.site_at(prefix)?;
        let choices = self.formats.choices.get(&(site, *label))?;
        if choices.selected || !choices.rules.is_empty() {
            return None;
        }
        Some(choices.literals.iter().map(Choice::from).collect())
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
            let list = self.0.state.borrow_mut().outcome_at(&path)?;
            let Value::List { len } = super::decode_result(&self.0.state, list)? else {
                return None;
            };
            for position in 1..=len {
                path.push(Segment::Position(position));
                let item = self.0.state.borrow_mut().outcome_at(&path)?;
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
