//! Repository inputs have one request key. Every consumer gets a lazy argument.
use super::{error, DataValue, Error, Form, Graph, Scope, Span};
use crate::runtime::plan::types::clone_elem;
use std::collections::BTreeMap;

impl Graph {
    // A unit in a written default can read the receiving instance's own data.
    // Forward presence separately so Core evaluates that default in its owner.
    pub(super) fn prepare_repository_defaults(&mut self, scopes: &[Scope]) {
        for (d, s) in scopes.iter().enumerate().skip(1) {
            if d == s.request_root || !s.spec.global || s.open_fields.is_some() {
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
                        self.repository_defaults.insert((d, l), k);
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

    fn attach_input(
        &mut self,
        scopes: &[Scope],
        apps: &[usize],
        d: usize,
        label: usize,
        arg: usize,
        at: &Span,
    ) -> Result<(), Error> {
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
        }
        if apps.is_empty() && !rows {
            return Err(error(
                at,
                "repository inputs require a configured row application",
            ));
        }
        for &app in apps {
            let node = &mut self.nodes[app];
            let Form::Application(_, _, labels) = &mut node.form else {
                unreachable!("BUG: expected a resolved application")
            };
            if labels.contains(&label) {
                return Err(error(at, "duplicate binding for repository input"));
            }
            labels.push(label);
            node.parts.push(arg);
        }
        self.bindings.insert((d, label), arg);
        Ok(())
    }

    fn repository_source(
        &mut self,
        scopes: &[Scope],
        (d, l): super::MemberId,
        at: &Span,
    ) -> Result<(usize, Option<usize>), Error> {
        let s = &scopes[d];
        let root = s.request_root;
        let repo = &scopes[s.parent.unwrap_or(0)].repo;
        let marker = self.repository_defaults.get(&(d, l)).copied();
        let label = self.change_label(scopes, &[root]);
        let field = &s.spec.data[l].reference.name;
        let mut name = if repo == &scopes[root].repo {
            String::new()
        } else {
            format!("{}.", repo.as_deref().unwrap_or("local"))
        };
        name.push_str(&s.spec.name);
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
            !std::ptr::eq(scopes[i].spec, s.spec) && scopes[i].labels.contains_key(field.as_str())
        }) || self
            .extra
            .get(&root)
            .is_some_and(|e| e.values().any(|n| n == &name))
        {
            return Err(error(at, format!("ambiguous repository input {name}")));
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
            _ => return Err(error(at, "expected an external data declaration")),
        };
        if marker.is_some() {
            if matches!(form, Form::Rows(_)) {
                let Form::Items(ty) = &self.nodes[parts[0]].form else {
                    return Err(error(at, "expected a list of input values"));
                };
                parts = vec![self.push(at, Form::Items(clone_elem(ty)), vec![])];
            } else {
                parts.clear()
            }
        }
        let value = self.push(at, form, parts);
        if self.times.contains(&(d, l)) {
            self.times.insert((root, label));
        }
        if self.durations.contains(&(d, l)) {
            self.durations.insert((root, label));
        }
        self.repository_declarations
            .insert((root, name.clone()), (d, l));
        self.member(root, label, name, value);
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
    // it receives a lazy argument, including uses across repositories.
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
        if self.clocks.is_empty() && !scopes.iter().skip(1).any(|s| s.spec.global) {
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
            self.attach_input(scopes, &apps[d], d, self.clocks[&d], arg, &scopes[d].at)?;
        }
        let mut sources = BTreeMap::new();
        let mut forwarded = BTreeMap::new();
        for (d, s) in scopes.iter().enumerate().skip(1) {
            if d == s.request_root || !s.spec.global || s.open_fields.is_some() {
                continue;
            }
            let owner = s.parent.unwrap_or(0);
            let repo = &scopes[owner].repo;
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
                while caller != s.request_root && scopes[caller].repo == *repo {
                    ancestors.push(caller);
                    let parent = scopes[caller].parent.unwrap_or(0);
                    if scopes[parent].repo != *repo {
                        for (&(_, target, field), &arg) in self
                            .repository_bindings
                            .range((caller, 0, 0)..=(caller, usize::MAX, usize::MAX))
                        {
                            let other = &scopes[target];
                            if other.spec.name == s.spec.name
                                && other.repo == s.repo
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
                let marker = self.repository_defaults.get(&(d, l)).copied();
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
                    let id = (s.request_root, repo, &s.repo, &s.spec.name, s.effective, l);
                    if let Some(&read) = sources.get(&id) {
                        read
                    } else {
                        let (read, present) = self.repository_source(scopes, (d, l), &at)?;
                        sources.insert(id, (read, present));
                        (read, present)
                    }
                };
                for (field, mut arg) in std::iter::once((l, arg)).chain(marker.zip(present)) {
                    for &parent in ancestors.iter().rev() {
                        if let Some(&read) = forwarded.get(&(parent, arg)) {
                            arg = read;
                            continue;
                        }
                        let port = self.change_label(scopes, &[parent]);
                        self.attach_input(scopes, &apps[parent], parent, port, arg, &at)?;
                        let root = self.push(&at, Form::Argument((parent, port)), vec![]);
                        self.member(parent, port, format!("#input{port}"), root);
                        let read = self.push(&at, Form::Name((parent, port)), vec![]);
                        forwarded.insert((parent, arg), read);
                        arg = read;
                    }
                    if let Some(&(source, bound)) = self.repository_overrides.get(&(d, l)) {
                        let value = if field == l {
                            source
                        } else {
                            self.push(&at, Form::Boolean(true), vec![])
                        };
                        arg = self.push(&at, Form::Choose, vec![arg, bound, value]);
                    }
                    self.attach_input(scopes, &apps[d], d, field, arg, &at)?;
                }
            }
        }
        Ok(())
    }
}
