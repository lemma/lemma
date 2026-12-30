//! A written row can read the list's cardinality or a different bound field.
//! An application ranks all its arguments below the application, even those
//! that the consumer never demands. Split such reads before ranking.
use super::{Elem, Form, Graph, Scope};
use crate::verified::plan::types::clone_elem;
use std::collections::{BTreeMap, BTreeSet};

impl Graph {
    // When an argument reads a constant unit of the receiving definition,
    // use an unconfigured application for that unit only. Its size, including
    // every factor in a compound, has no dependency on instance data.
    pub(super) fn static_receivers(&mut self, scopes: &[Scope], groups: &[usize]) -> bool {
        let mut receivers = BTreeMap::new();
        for (i, &group) in groups.iter().enumerate() {
            let Form::NamedUnit(unit) = self.nodes[i].form else {
                continue;
            };
            let input = self.nodes[i].parts[0];
            if group == usize::MAX || group != groups[input] {
                continue;
            }
            let (Form::Name(alias) | Form::Projection(alias)) = self.nodes[input].form else {
                continue;
            };
            let mut base = input;
            while matches!(self.nodes[base].form, Form::Projection(_)) {
                base = self.nodes[base].parts[0];
            }
            let Form::Name((caller, _)) = self.nodes[base].form else {
                continue;
            };
            let configured = self.roots[&alias];
            let Form::Application(owner, _, _) = self.nodes[configured].form else {
                continue;
            };
            if matches!(self.display_size(unit), super::display::Size::Instance(..)) {
                continue;
            }
            let receiver = *receivers.entry((caller, alias)).or_insert_with(|| {
                let names = self.row_names.entry(caller).or_default();
                let app = 2 * scopes[caller].labels.len() + names.len();
                names.insert(app, format!("#units{app}"));
                let at = self.nodes[input].at.clone();
                // Every application gives a list argument its rows.
                let (labels, args) = self
                    .list_arguments(configured)
                    .into_iter()
                    .map(|(label, elem)| (label, self.push(&at, Form::Items(elem), vec![])))
                    .unzip();
                let id = self.push(&at, Form::Application(owner, app, labels), args);
                let field = self.change_label(scopes, &[caller]);
                self.member(caller, field, format!("#units{app}"), id);
                self.push(&at, Form::Name((caller, field)), vec![])
            });
            self.nodes[i].parts[0] = receiver;
        }
        !receivers.is_empty()
    }

    /// The list ports that an application binds, with the type of their items.
    fn list_arguments(&self, application: usize) -> Vec<(usize, Elem)> {
        let Form::Application(owner, _, ref labels) = self.nodes[application].form else {
            unreachable!("BUG: arguments belong to an application")
        };
        let mut lists = Vec::new();
        for (&label, &arg) in labels.iter().zip(&self.nodes[application].parts) {
            if !matches!(
                self.nodes[self.roots[&(owner, label)]].form,
                Form::Argument(_)
            ) {
                continue;
            }
            let mut seen = BTreeSet::new();
            let mut id = arg;
            while seen.insert(id) {
                id = match &self.nodes[id].form {
                    Form::Items(Elem::Row(d)) => {
                        lists.push((label, Elem::Inst(vec![*d])));
                        break;
                    }
                    Form::Items(elem) => {
                        lists.push((label, clone_elem(elem)));
                        break;
                    }
                    Form::Name(m) | Form::Projection(m) => self.roots[m],
                    Form::Argument(m) => self.bindings[m],
                    Form::Rows(_)
                    | Form::Choose
                    | Form::Append
                    | Form::Filter
                    | Form::Sort(_)
                    | Form::Top => self.nodes[id].parts[0],
                    _ => break,
                };
            }
        }
        lists
    }

    // A lookup followed by a scalar projection reads the keys and the selected
    // field. Keep the complete written rows for every other consumer. When the
    // caller replaces the list, both views must use the same supplied rows.
    pub(super) fn split_lookups(&mut self, scopes: &[Scope], groups: &[usize]) -> bool {
        let mut views = BTreeMap::new();
        for id in 0..groups.len() {
            let Form::Projection(target) = self.nodes[id].form else {
                continue;
            };
            let group = groups[id];
            if group == usize::MAX || groups[self.roots[&target]] == group {
                continue;
            }
            let lookup = self.nodes[id].parts[0];
            if !matches!(self.nodes[lookup].form, Form::Lookup) || groups[lookup] != group {
                continue;
            }
            let Form::Name(table) = self.nodes[self.nodes[lookup].parts[0]].form else {
                continue;
            };
            if !matches!(
                self.nodes[self.roots[&target]].form,
                Form::Given(_, Some(_))
            ) {
                continue;
            }
            let index = self.roots[&table];
            let Form::Index(row, ref fields) = self.nodes[index].form else {
                continue;
            };
            let Form::Name(checked) = self.nodes[self.nodes[index].parts[0]].form else {
                continue;
            };
            let Some(&label) = self.about.get(&checked) else {
                continue;
            };
            let d = checked.0;
            let source = (d, label);
            let input = self.roots[&source];
            if groups[input] != group
                || !matches!(self.nodes[input].form, Form::Rows(_))
                || scopes[d].mapped_list(label)
                || self.bindings.contains_key(&source)
                || self.arguments.iter().any(|(m, _)| *m == source)
            {
                continue;
            }
            if row != target.0
                || fields
                    .iter()
                    .any(|&field| groups[self.roots[&(row, field)]] == group)
            {
                continue;
            }
            let items = self.nodes[input].parts[0];
            if !self.nodes[items].parts.iter().all(|&app| {
                let Form::Application(owner, _, labels) = &self.nodes[app].form else {
                    return false;
                };
                let writes = |field| {
                    labels.contains(&field)
                        || self
                            .default_ports
                            .get(&(row, field))
                            .is_some_and(|port| labels.contains(port))
                };
                *owner == row && writes(target.1) && fields.iter().copied().all(writes)
            }) {
                continue;
            }
            let fields = fields.clone();
            let view = if let Some(&view) = views.get(&source) {
                view
            } else {
                let apps = self.nodes[items].parts.clone();
                let mut rows = Vec::new();
                for app in apps {
                    let Form::Application(_, site, ref labels) = self.nodes[app].form else {
                        unreachable!("BUG: a written row must be an application")
                    };
                    let (keep, args) = labels
                        .iter()
                        .copied()
                        .zip(self.nodes[app].parts.iter().copied())
                        .filter(|&(_, arg)| groups[arg] != group)
                        .unzip();
                    let at = self.nodes[app].at.clone();
                    let names = self
                        .row_names
                        .get_mut(&d)
                        .expect("BUG: written row has a path");
                    let fresh = 2 * scopes[d].labels.len() + names.len();
                    names.insert(fresh, format!("#key{}", names[&site]));
                    rows.push(self.push(&at, Form::Application(row, fresh, keep), args));
                }
                let at = self.nodes[input].at.clone();
                let reduced = self.push(&at, Form::Items(Elem::Inst(vec![row])), rows);
                self.nodes[input].parts[0] = reduced;
                let marker = self.supplied_label(scopes, &at, source);
                let supplied = self.push(&at, Form::Name((d, marker)), vec![]);
                let raw = self.push(&at, Form::Name(source), vec![]);
                let complete = self.push(&at, Form::Choose, vec![items, supplied, raw]);
                let full_label = self.change_label(scopes, &[d]);
                self.member(d, full_label, format!("#complete{label}"), complete);
                let complete = self.push(&at, Form::Name((d, full_label)), vec![]);
                let full = self.check_unique(&at, &fields, row, complete);
                let narrow = self.check_unique(&at, &fields, row, raw);
                let narrow = if let Some(&guard) = self.keyed_sizes.get(&source) {
                    // Both views have the same number of rows. Keep the public
                    // guard and reuse its tests before the reduced key scan.
                    self.nodes[guard].parts[0] = full;
                    let mut parts = self.nodes[guard].parts.clone();
                    parts[0] = narrow;
                    let size = self.push(&at, Form::Choose, parts);
                    let port = self.change_label(scopes, &[d]);
                    self.member(d, port, format!("#size{label}"), size);
                    self.push(&at, Form::Name((d, port)), vec![])
                } else {
                    self.roots.insert(checked, full);
                    narrow
                };
                let view = self.push(&at, Form::Index(row, fields), vec![narrow]);
                views.insert(source, view);
                view
            };
            let mut args = self.nodes[lookup].parts.clone();
            args[0] = view;
            let at = self.nodes[lookup].at.clone();
            let selected = self.push(&at, Form::Lookup, args);
            self.nodes[id].parts[0] = selected;
        }
        !views.is_empty()
    }

    pub(super) fn specialize_rows(&mut self, scopes: &[Scope], groups: &[usize]) -> bool {
        let owners: BTreeSet<_> = self.copied_lists.keys().map(|m| m.0).collect();
        let applications: BTreeSet<_> = self.roots.values().filter_map(|&id| {
            matches!(self.nodes[id].form,Form::Application(owner,_,_) if owners.contains(&owner))
                .then_some(groups[id])
        }).collect();
        let mut changed = self.local_row_sources(groups, &owners);
        let mut closed = BTreeSet::new();
        for i in 0..groups.len() {
            if groups[i] == usize::MAX || !matches!(self.nodes[i].form, Form::Sum) {
                continue;
            }
            let [list, body] = self.nodes[i].parts[..] else {
                continue;
            };
            let member = match self.nodes[list].form {
                Form::Name(m) => m,
                Form::Projection(m) if matches!(self.nodes[body].form, Form::Number(_)) => {
                    let receiver = self.nodes[list].parts[0];
                    let Form::Name(alias) = self.nodes[receiver].form else {
                        continue;
                    };
                    if !matches!(self.nodes[self.roots[&alias]].form,Form::Application(owner,_,_) if owner==m.0)
                    {
                        continue;
                    }
                    m
                }
                _ => continue,
            };
            let Some(&items) = self.copied_lists.get(&member) else {
                continue;
            };
            if groups[i] == groups[items] && self.scalar_sum(i, items, body) {
                closed.insert(i);
                changed = true;
            }
        }
        let mut projections = BTreeMap::new();
        for i in 0..groups.len() {
            let Form::Projection(member) = self.nodes[i].form else {
                continue;
            };
            let receiver = self.nodes[i].parts[0];
            if groups[i] == usize::MAX
                || groups[i] != groups[receiver]
                || !applications.contains(&groups[i])
            {
                continue;
            }
            let Form::Name(alias) = self.nodes[receiver].form else {
                continue;
            };
            let app = self.roots[&alias];
            let Form::Application(owner, _, ref labels) = self.nodes[app].form else {
                continue;
            };
            if owner != member.0 {
                continue;
            }
            if let Some(&field) = projections.get(&(alias, member)) {
                self.nodes[i].form = Form::Name((alias.0, field));
                self.nodes[i].parts.clear();
                continue;
            }
            let root = self.roots[&member];
            let bindings = labels
                .iter()
                .copied()
                .zip(self.nodes[app].parts.iter().copied())
                .collect();
            let last = self.nodes.len();
            if let Some(value) = self.scalar_read(root, alias.0, &bindings, &closed) {
                let field = self.change_label(scopes, &[alias.0]);
                projections.insert((alias, member), field);
                self.member(alias.0, field, format!("#read{field}"), value);
                self.nodes[i].form = Form::Name((alias.0, field));
                self.nodes[i].parts.clear();
                changed = true;
            } else {
                self.nodes.truncate(last);
            }
        }
        changed
    }

    // A caller rule which only names a field of the receiving instance
    // can supply that same checked field locally, including an open input.
    fn local_row_sources(&mut self, groups: &[usize], owners: &BTreeSet<usize>) -> bool {
        let mut changes = Vec::new();
        for (&alias, &app) in &self.roots {
            let Form::Application(owner, _, ref labels) = self.nodes[app].form else {
                continue;
            };
            if !owners.contains(&owner) {
                continue;
            }
            for (index, (&field, &arg)) in
                labels.iter().zip(&self.nodes[app].parts).enumerate().rev()
            {
                if groups[app] == usize::MAX || groups[app] != groups[arg] {
                    continue;
                }
                let port = (owner, field);
                let Some(&read) = self.roots.get(&port) else {
                    continue;
                };
                if !matches!(self.nodes[read].form,Form::Argument(m) if m==port) {
                    continue;
                }
                let Form::Name(m) = self.nodes[arg].form else {
                    continue;
                };
                let source = &self.nodes[self.roots[&m]];
                let Form::Projection(target) = source.form else {
                    continue;
                };
                if target.0 == owner
                    && matches!(self.nodes[source.parts[0]].form, Form::Name(a) if a==alias)
                {
                    changes.push((app, index, port, read, target));
                }
            }
        }
        let changed = !changes.is_empty();
        for (app, index, port, read, target) in changes {
            let Form::Application(_, _, labels) = &mut self.nodes[app].form else {
                unreachable!("BUG: port has a receiving application")
            };
            labels.remove(index);
            self.nodes[app].parts.remove(index);
            self.bindings.remove(&port);
            self.nodes[read].form = Form::Name(target);
        }
        changed
    }

    // Reuse the aggregate with its original ordering and its original values.
    // A checked field, an omitted argument or a keyed list requires the original row.
    fn scalar_sum(&mut self, id: usize, items: usize, body: usize) -> bool {
        let mut values = Vec::new();
        match self.nodes[body].form {
            Form::Number(_) => values.resize(self.nodes[items].parts.len(), body),
            Form::Projection((row, field)) => {
                let receiver = self.nodes[body].parts[0];
                if !matches!(self.nodes[receiver].form, Form::Binder(operand, 0) if operand == self.nodes[id].parts[0])
                {
                    return false;
                }
                let root = self.roots[&(row, field)];
                if !matches!(self.nodes[root].form, Form::Given(_, Some(Elem::Number))) {
                    return false;
                }
                for &app in &self.nodes[items].parts {
                    let Form::Application(d, _, ref labels) = self.nodes[app].form else {
                        return false;
                    };
                    if row != d {
                        return false;
                    }
                    let Some(index) = labels.iter().position(|&l| l == field) else {
                        return false;
                    };
                    let arg = self.nodes[app].parts[index];
                    if !matches!(self.nodes[arg].form, Form::Number(_)) {
                        return false;
                    }
                    values.push(arg);
                }
            }
            _ => return false,
        }
        let at = self.nodes[id].at.clone();
        let numbers = self.push(&at, Form::Items(Elem::Number), values);
        let value = self.push(&at, Form::Binder(numbers, 0), vec![]);
        self.nodes[id].parts = vec![numbers, value];
        true
    }

    // Substitute sealed numeric inputs into scalar expressions. Never lift
    // an open input, a constraint or an instance-relative operation.
    fn scalar_read(
        &mut self,
        root: usize,
        caller: usize,
        bindings: &BTreeMap<usize, usize>,
        closed: &BTreeSet<usize>,
    ) -> Option<usize> {
        let mut done = BTreeMap::new();
        let mut seen = BTreeSet::new();
        let mut stack = vec![(root, false)];
        while let Some((id, exit)) = stack.pop() {
            if done.contains_key(&id) {
                continue;
            }
            if !exit && !seen.insert(id) {
                return None;
            }
            let o = &self.nodes[id];
            let form = match o.form {
                Form::Number(_) | Form::Boolean(_) => {
                    done.insert(id, id);
                    continue;
                }
                Form::Name(member) => {
                    let input = self.roots[&member];
                    if exit {
                        done.insert(id, done[&input]);
                    } else {
                        stack.extend([(id, true), (input, false)]);
                    }
                    continue;
                }
                Form::Given(
                    (_, label),
                    Some(Elem::Number | Elem::Boolean | Elem::Measure(super::Meas::Ratio)),
                ) => {
                    done.insert(id, *bindings.get(&label)?);
                    continue;
                }
                Form::Sum if closed.contains(&id) => {
                    done.insert(id, id);
                    continue;
                }
                Form::Choose => Form::Choose,
                Form::Compare(_, op) => Form::Compare(caller, op),
                Form::Additive(_, op) => Form::Additive(caller, op),
                Form::Primitive(op) => Form::Primitive(op),
                _ => return None,
            };
            if !exit {
                stack.push((id, true));
                stack.extend(o.parts.iter().map(|&x| (x, false)));
            } else {
                let parts = o.parts.iter().map(|x| done[x]).collect();
                let new = self.push(&o.at.clone(), form, parts);
                done.insert(id, new);
            }
        }
        Some(done[&root])
    }
}
