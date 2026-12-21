//! Each written value remains the fallback for its own input. Supplying
//! the entire list bypasses those cells through the ordinary list given.
use super::{Elem, Form, Graph, Scope};
use crate::runtime::plan::types::clone_elem;

impl Graph {
    pub(super) fn value_cells(&mut self, scopes: &[Scope]) {
        let lists = self
            .roots
            .iter()
            .filter_map(|(&key, &id)| {
                if !matches!(self.nodes[id].form, Form::Rows(_))
                    || self.bindings.contains_key(&key)
                    || self.row_supplied.contains_key(&key)
                {
                    return None;
                }
                let items = self.nodes[id].parts[0];
                match &self.nodes[items].form {
                    Form::Items(Elem::Inst(_) | Elem::Row(_)) => None,
                    Form::Items(elem) if !self.nodes[items].parts.is_empty() => {
                        Some((key, items, clone_elem(elem)))
                    }
                    _ => None,
                }
            })
            .collect::<Vec<_>>();
        for ((d, list), items, elem) in lists {
            for i in 0..self.nodes[items].parts.len() {
                let fallback = self.nodes[items].parts[i];
                let at = self.nodes[fallback].at.clone();
                let label = self.change_label(scopes, &[d]);
                let key = (d, label);
                if self.times.contains(&(d, list)) {
                    self.times.insert(key);
                }
                if self.durations.contains(&(d, list)) {
                    self.durations.insert(key);
                }
                let cell = self.push(
                    &at,
                    Form::Given(key, Some(clone_elem(&elem))),
                    vec![fallback],
                );
                self.member(d, label, format!("#cell{list}_{}", i + 1), cell);
                let read = self.push(&at, Form::Name(key), vec![]);
                self.nodes[items].parts[i] = read;
            }
        }
    }
}
