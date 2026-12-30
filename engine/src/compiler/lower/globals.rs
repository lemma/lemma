//! Book inputs have one request key. Every consumer gets a lazy argument.
use super::{error, DataValue, Error, Form, Graph, Scope, Span};
use crate::runtime::plan::types::clone_elem;
use crate::DiagnosticKind as Code;
use std::collections::BTreeMap;

impl Graph {
    // A unit in a written default can read the receiving instance's own data, and a written
    // row is an instance of the global.
    // Forward presence separately so Core evaluates that default in its owner.
    pub(super) fn prepare_book_defaults(&mut self, scopes: &[Scope]) {
        for (d, s) in scopes.iter().enumerate().skip(1) {
            if d == s.request_root || s.global_alias.is_none() || s.open_fields.is_some() {
                continue;
            }
            for (l, data) in s.spec.data.iter().enumerate() {
                if !matches!(data.value, DataValue::Definition { .. })
                    || self.bindings.contains_key(&(d, l))
                    || matches!(
                        self.local_amounts.get(&(d, l)),
                        Some(super::units::LocalAmount::Fixed(_))
                    )
                {
                    continue;
                }
                let mut pending = self.nodes[self.roots[&(d, l)]].parts.clone();
                while let Some(i) = pending.pop() {
                    if matches!(
                        self.nodes[i].form,
                        Form::NamedUnit(..)
                            | Form::Compound(..)
                            | Form::Name(..)
                            | Form::Projection(..)
                    ) {
                        let at = crate::compiler::resolve::span(&data.source_location);
                        let k = self.change_label(scopes, &[d]);
                        let root = self.push(&at, Form::Argument((d, k)), vec![]);
                        self.member(d, k, format!("#provided{k}"), root);
                        let marker = self.push(&at, Form::Name((d, k)), vec![]);
                        self.row_supplied.insert((d, l), marker);
                        self.book_defaults.insert((d, l), k);
                        break;
                    }
                    pending.extend(&self.nodes[i].parts);
                }
            }
        }
    }

    fn inherit_input(&mut self, scopes: &[Scope], d: usize, label: usize) {
        for (&list, &row) in &scopes[d].rows {
            if row == d {
                self.row_wiring
                    .entry((d, list))
                    .or_default()
                    .push((label, label));
            }
        }
    }

    /// The definition of the rows that a request writes in a list.
    pub(super) fn request_row(&self, scopes: &[Scope], key @ (d, list): super::MemberId) -> usize {
        let root = &self.nodes[self.roots[&key]];
        if let (Form::Rows(_), Some(&fallback)) = (&root.form, root.parts.first()) {
            if let Form::Items(super::Elem::Inst(rows)) = &self.nodes[fallback].form {
                if let &[row] = rows.as_slice() {
                    return row;
                }
            }
        }
        scopes[d].rows[&list]
    }

    /// The rows that a request writes in a row stand in its storage, which
    /// has no input ports of its own. Pass the input of a calculated scope
    /// down the matching storage, and return its label there.
    fn storage_input(
        &mut self,
        scopes: &[Scope],
        apps: &[Vec<usize>],
        key: super::MemberId,
        at: &Span,
    ) -> Result<usize, Error> {
        let mut route = Vec::new();
        let mut next = key;
        let mut value = loop {
            if let Some(&label) = self.storage_inputs.get(&next) {
                let storage = scopes[next.0].storage.expect("BUG: mirrored storage");
                break self.push(at, Form::Name((storage, label)), vec![]);
            }
            route.push(next);
            let (d, _) = next;
            let storage = scopes[d].storage.expect("BUG: an input has row storage");
            let arg = self.bindings[&next];
            if scopes[storage].parent == scopes[d].parent {
                break arg;
            }
            next = match self.nodes[arg].form {
                Form::Name(key) if scopes[key.0].storage == scopes[storage].parent => key,
                _ => {
                    return Err(error(
                        Code::InvalidBookInput,
                        at,
                        "book inputs require a configured row application",
                    ))
                }
            };
        };
        for key in route.into_iter().rev() {
            let storage = scopes[key.0].storage.expect("BUG: mirrored storage");
            let label = self.change_label(scopes, &[storage]);
            let root = self.push(at, Form::Argument((storage, label)), vec![]);
            self.member(storage, label, format!("#input{label}"), root);
            if let Some(parent) = scopes[storage].parent {
                for &list in scopes[parent].rows.keys() {
                    if self.request_row(scopes, (parent, list)) == storage {
                        let source = self.row_source(scopes, parent, value);
                        self.row_wiring
                            .entry((parent, list))
                            .or_default()
                            .push((label, source));
                    }
                }
            }
            for &app in &apps[storage] {
                let node = &mut self.nodes[app];
                let Form::Application(_, _, labels) = &mut node.form else {
                    unreachable!("BUG: expected a resolved application")
                };
                labels.push(label);
                node.parts.push(value);
            }
            self.bindings.insert((storage, label), value);
            self.storage_inputs.insert(key, label);
            value = self.push(at, Form::Name((storage, label)), vec![]);
        }
        Ok(self.storage_inputs[&key])
    }

    fn attach_input(
        &mut self,
        scopes: &[Scope],
        all_apps: &[Vec<usize>],
        d: usize,
        label: usize,
        arg: usize,
        at: &Span,
    ) -> Result<(), Error> {
        let apps = &all_apps[d];
        self.bindings.insert((d, label), arg);
        let mut rows = false;
        if scopes[d].rows.values().any(|&row| row == d) {
            self.inherit_input(scopes, d, label);
            if let Some(parent) = scopes[d].parent {
                for (&list, &row) in &scopes[parent].rows {
                    if row != d
                        || !matches!(self.nodes[self.roots[&(parent, list)]].form, Form::Rows(_))
                    {
                        continue;
                    }
                    let source = self.row_source(scopes, parent, arg);
                    self.row_wiring
                        .entry((parent, list))
                        .or_default()
                        .push((label, source));
                    rows = true;
                }
            }
            let parent = match (scopes[d].parent, &self.nodes[arg].form) {
                (Some(parent), &Form::Name(key)) if key.0 == parent => Some(key),
                _ => None,
            };
            for key in [Some((d, label)), parent].into_iter().flatten() {
                let Some(storage) = scopes[key.0].storage else {
                    continue;
                };
                for &list in scopes[storage].rows.keys() {
                    if self.request_row(scopes, (storage, list)) == d {
                        let source = self.storage_input(scopes, all_apps, key, at)?;
                        self.row_wiring
                            .entry((storage, list))
                            .or_default()
                            .push((label, source));
                        rows = true;
                    }
                }
            }
        }
        if apps.is_empty() && !rows {
            return Err(error(
                Code::InvalidBookInput,
                at,
                "book inputs require a configured row application",
            ));
        }
        for &app in apps {
            let node = &mut self.nodes[app];
            let Form::Application(_, _, labels) = &mut node.form else {
                unreachable!("BUG: expected a resolved application")
            };
            if labels.contains(&label) {
                return Err(error(
                    Code::DuplicateBinding,
                    at,
                    "duplicate binding for book input",
                ));
            }
            labels.push(label);
            node.parts.push(arg);
        }
        Ok(())
    }

    fn book_source(
        &mut self,
        scopes: &[Scope],
        (d, l): super::MemberId,
        at: &Span,
    ) -> Result<(usize, Option<usize>), Error> {
        let s = &scopes[d];
        let root = s.request_root;
        let book = &scopes[s.parent.unwrap_or(0)].book;
        let marker = self.book_defaults.get(&(d, l)).copied();
        let label = self.change_label(scopes, &[root]);
        let field = &s.spec.data[l].reference.name;
        let mut name = if book == &scopes[root].book {
            String::new()
        } else {
            format!("{}.", book.as_deref().unwrap_or("local"))
        };
        name.push_str(
            s.global_alias
                .expect("BUG: shared inputs require a global alias"),
        );
        if let Some(date) = s.effective {
            name.push_str(&format!("@{date}"))
        }
        name.push('.');
        name.push_str(field);
        let mut owners = vec![root];
        for segment in name.split('.').take(name.matches('.').count()) {
            let mut next = Vec::new();
            for owner in owners {
                let scope = &scopes[owner];
                if let Some(label) = scope.labels.get(segment) {
                    next.extend(scope.children.get(label).copied());
                    next.extend(
                        scope
                            .alternatives
                            .get(label)
                            .into_iter()
                            .flatten()
                            .map(|&(_, i)| i),
                    );
                }
            }
            owners = next;
        }
        if owners.iter().any(|&i| {
            scopes[i].global_alias.is_none() && scopes[i].labels.contains_key(field.as_str())
        }) || self
            .extra
            .get(&root)
            .is_some_and(|e| e.values().any(|n| n == &name))
        {
            return Err(error(
                Code::AmbiguousInput,
                at,
                format!("ambiguous book input {name}"),
            ));
        }
        let original = &self.nodes[self.roots[&(d, l)]];
        let mut parts = original.parts.clone();
        let form = match &original.form {
            Form::Given(_, None) if marker.is_some() => {
                self.bindings.insert((root, label), parts[0]);
                Form::Argument((root, label))
            }
            Form::Given(_, ty) => Form::Given((root, label), ty.as_ref().map(clone_elem)),
            Form::Rows(_) => Form::Rows((root, label)),
            _ => {
                return Err(error(
                    Code::InvalidBookInput,
                    at,
                    "Expected an external data declaration.",
                ))
            }
        };
        if marker.is_some() {
            if matches!(form, Form::Rows(_)) {
                let Form::Items(ty) = &self.nodes[parts[0]].form else {
                    return Err(error(
                        Code::InvalidBookInput,
                        at,
                        "Expected a list of input values.",
                    ));
                };
                parts = vec![self.push(at, Form::Items(clone_elem(ty)), vec![])];
            } else {
                parts.clear()
            }
        }
        // Written rows shared by the book have one qualified site each.
        if marker.is_none() && s.rows.contains_key(&l) {
            let list = parts[0];
            for index in 0..self.nodes[list].parts.len() {
                let item = self.nodes[list].parts[index];
                if let Form::Application(_, site, _) = &mut self.nodes[item].form {
                    let names = self.row_names.entry(root).or_default();
                    *site = 2 * scopes[root].labels.len() + names.len();
                    names.insert(*site, format!("{name}.{}", index + 1));
                }
            }
        }
        let value = self.push(at, form, parts);
        if self.times.contains(&(d, l)) {
            self.times.insert((root, label));
        }
        if self.durations.contains(&(d, l)) {
            self.durations.insert((root, label));
        }
        self.book_declarations.insert((root, name.clone()), (d, l));
        self.member(root, label, name, value);
        if s.rows.contains_key(&l) {
            self.book_rows.insert((root, label), (d, l));
        }
        self.inherit_input(scopes, root, label);
        let read = self.push(at, Form::Name((root, label)), vec![]);
        let present = marker.map(|_| {
            let supplied = self.supplied_label(scopes, at, (root, label));
            self.inherit_input(scopes, root, supplied);
            self.push(at, Form::Name((root, supplied)), vec![])
        });

        Ok((read, present))
    }

    // A clock is ordinary date data at the request root. Every use below
    // it receives a lazy argument, including uses across books.
    pub(super) fn clock(&mut self, scopes: &[Scope], d: usize, at: &Span) -> usize {
        let label = if let Some(&label) = self.clocks.get(&d) {
            label
        } else {
            let label = self.change_label(scopes, &[d]);
            let (name, form) = if d == scopes[d].request_root {
                self.measures.duration.get_or_insert_with(|| at.clone());
                self.inherit_input(scopes, d, label);
                (
                    "now",
                    Form::Given((d, label), Some(super::dates::duration())),
                )
            } else {
                ("#clock", Form::Argument((d, label)))
            };
            let root = self.push(at, form, vec![]);
            self.member(d, label, name.into(), root);
            self.clocks.insert(d, label);
            label
        };
        self.push(at, Form::Name((d, label)), vec![])
    }

    pub(super) fn share_inputs(&mut self, scopes: &[Scope]) -> Result<(), Error> {
        if self.clocks.is_empty() && !scopes.iter().skip(1).any(|s| s.global_alias.is_some()) {
            return Ok(());
        }
        let mut apps = vec![vec![]; scopes.len()];
        for (i, node) in self.nodes.iter().enumerate() {
            if let Form::Application(d, ..) = node.form {
                apps[d].push(i)
            }
        }
        let mut pending = self.clocks.keys().copied().collect::<Vec<_>>();
        while let Some(d) = pending.pop() {
            if d == scopes[d].request_root {
                continue;
            }
            let parent = scopes[d].parent.unwrap_or(0);
            if !self.clocks.contains_key(&parent) {
                pending.push(parent);
            }
            let arg = self.clock(scopes, parent, &scopes[d].at);
            self.attach_input(scopes, &apps, d, self.clocks[&d], arg, &scopes[d].at)?;
        }
        let mut sources = BTreeMap::new();
        let mut forwarded = BTreeMap::new();
        for (d, s) in scopes.iter().enumerate().skip(1) {
            if d == s.request_root || s.global_alias.is_none() || s.open_fields.is_some() {
                continue;
            }
            let owner = s.parent.unwrap_or(0);
            let book = &scopes[owner].book;
            for (l, data) in s.spec.data.iter().enumerate() {
                if !matches!(data.value, DataValue::Definition { .. })
                    || self.bindings.contains_key(&(d, l))
                    || matches!(
                        self.local_amounts.get(&(d, l)),
                        Some(super::units::LocalAmount::Fixed(_))
                    )
                {
                    continue;
                }
                let at = crate::compiler::resolve::span(&data.source_location);
                let mut ancestors = Vec::new();
                let mut caller = owner;
                let mut inherited = None;
                while caller != s.request_root && scopes[caller].book == *book {
                    ancestors.push(caller);
                    let parent = scopes[caller].parent.unwrap_or(0);
                    if scopes[parent].book != *book {
                        for (&(_, target, field), &arg) in self
                            .book_bindings
                            .range((caller, 0, 0)..=(caller, usize::MAX, usize::MAX))
                        {
                            let other = &scopes[target];
                            if other.global_alias == s.global_alias
                                && other.spec.name == s.spec.name
                                && other.book == s.book
                                && other.effective == s.effective
                                && field == l
                            {
                                inherited = Some(arg);
                            }
                        }
                        caller = parent;
                        break;
                    }
                    caller = parent;
                }
                let marker = self.book_defaults.get(&(d, l)).copied();
                // Consumers receive the root list by argument. Keeping local
                // copies would introduce open applications inside list operators.
                let local = self.roots[&(d, l)];
                let shared = marker.is_none() && s.rows.contains_key(&l);
                if shared {
                    let list = self.nodes[local].parts[0];
                    for &item in &self.nodes[list].parts {
                        if let Form::Application(_, site, _) = self.nodes[item].form {
                            self.row_names
                                .get_mut(&d)
                                .expect("BUG: written row sites")
                                .remove(&site);
                        }
                    }
                }
                let (arg, present) = if let Some(arg) = inherited {
                    (
                        arg,
                        marker.map(|_| self.push(&at, Form::Boolean(true), vec![])),
                    )
                } else {
                    while caller != s.request_root {
                        ancestors.push(caller);
                        caller = scopes[caller].parent.unwrap_or(0);
                    }
                    let id = (s.request_root, book, s.global_alias, s.effective, l);
                    if let Some(&read) = sources.get(&id) {
                        read
                    } else {
                        let (read, present) = self.book_source(scopes, (d, l), &at)?;
                        sources.insert(id, (read, present));
                        (read, present)
                    }
                };
                if shared {
                    let list = self.nodes[local].parts[0];
                    let Form::Items(ty) = &self.nodes[list].form else {
                        unreachable!("BUG: a row input has a list fallback")
                    };
                    let empty = self.push(&at, Form::Items(clone_elem(ty)), vec![]);
                    self.nodes[local].parts[0] = empty;
                }
                for (field, mut arg) in std::iter::once((l, arg)).chain(marker.zip(present)) {
                    for &parent in ancestors.iter().rev() {
                        if let Some(&read) = forwarded.get(&(parent, arg)) {
                            arg = read;
                            continue;
                        }
                        let port = self.change_label(scopes, &[parent]);
                        self.attach_input(scopes, &apps, parent, port, arg, &at)?;
                        let root = self.push(&at, Form::Argument((parent, port)), vec![]);
                        self.member(parent, port, format!("#input{port}"), root);
                        let read = self.push(&at, Form::Name((parent, port)), vec![]);
                        forwarded.insert((parent, arg), read);
                        arg = read;
                    }
                    if let Some(&(source, bound)) = self.book_overrides.get(&(d, l)) {
                        let value = if field == l {
                            source
                        } else {
                            self.push(&at, Form::Boolean(true), vec![])
                        };
                        arg = self.push(&at, Form::Choose, vec![arg, bound, value]);
                    }
                    self.attach_input(scopes, &apps, d, field, arg, &at)?;
                }
            }
        }
        Ok(())
    }
}
