//! Each written value remains the fallback for its own input. Supplying
//! the entire list bypasses those cells through the ordinary list given.
use super::{Elem, Form, Graph, MemberId, Scope};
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
    // A row that writes a field binds the port of that field in the row
    // definition, and the field falls back to the port. Data supplied for the
    // field of that row comes first. One port serves every row.
    pub(super) fn row_cells(&mut self, scopes: &[Scope]) {
        for (application, index, argument) in std::mem::take(&mut self.row_defaults) {
            let (field, value) = self.arguments[argument];
            let port = self.default_port(scopes, field);
            let node = &mut self.nodes[application];
            let Form::Application(row, _, labels) = &mut node.form else {
                unreachable!("BUG: a written row is an application")
            };
            assert_eq!(
                (*row, labels[index], node.parts[index]),
                (field.0, field.1, value),
                "BUG: written row and argument table must agree"
            );
            labels[index] = port;
            self.arguments[argument].0 = (*row, port);
        }
    }

    // The port of a field: the member that holds the value rows write for it.
    // It takes over the fallback of the field, and the field falls back to it.
    fn default_port(&mut self, scopes: &[Scope], field: MemberId) -> usize {
        if let Some(&port) = self.default_ports.get(&field) {
            return port;
        }
        let root = self.roots[&field];
        let Form::Given(_, ref ty) = self.nodes[root].form else {
            panic!("BUG: a field that a data row writes is an input")
        };
        let ty = ty.as_ref().map(clone_elem);
        let own = std::mem::take(&mut self.nodes[root].parts);
        let at = self.nodes[root].at.clone();
        let port = self.change_label(scopes, &[field.0]);
        let key = (field.0, port);
        if self.times.contains(&field) {
            self.times.insert(key);
        }
        if self.durations.contains(&field) {
            self.durations.insert(key);
        }
        let value = self.push(&at, Form::Given(key, ty), own);
        self.member(field.0, port, format!("#written{}", field.1), value);
        let read = self.push(&at, Form::Name(key), vec![]);
        self.nodes[root].parts.push(read);
        self.default_ports.insert(field, port);
        port
    }
}
