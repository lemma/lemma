//! Numeric segments in a uses binding identify authored applications.
//! A nested list's definition is shared by all its parent rows. Forward
//! both the value and its presence through the selected parent only.
use super::{error, DataValue, Elem, Error, Form, Graph, MemberId, Reference, Scope, Span};
use crate::DiagnosticKind as Code;
use std::collections::{BTreeMap, BTreeSet};

type RowWrites = BTreeMap<usize, Vec<(usize, usize, Span)>>;
#[derive(Default)]
pub(super) struct Writes {
    fixed: BTreeSet<MemberId>,
    rows: BTreeMap<MemberId, RowWrites>,
    routes: BTreeMap<(usize, String), (MemberId, MemberId)>,
}
impl Writes {
    pub(super) fn fixed(&self, list: MemberId) -> bool {
        self.fixed.contains(&list)
    }
}

impl Graph {
    fn write_pair(
        &mut self,
        site: MemberId,
        index: usize,
        row: usize,
        ports: (usize, usize),
        source: (usize, usize),
        at: &Span,
    ) {
        self.bindings.entry((row, ports.0)).or_insert(source.0);
        let writes = self
            .numbered
            .rows
            .entry(site)
            .or_default()
            .entry(index)
            .or_default();
        writes.extend([
            (ports.0, source.0, at.clone()),
            (ports.1, source.1, at.clone()),
        ]);
    }

    pub(super) fn bind_position(
        &mut self,
        scopes: &[Scope],
        application: MemberId,
        mut owner: usize,
        path: &Reference,
        mut arg: usize,
        at: &Span,
    ) -> Result<MemberId, Error> {
        let mut parts = path.segments.iter();
        let mut active = None;
        let mut incoming = Some(application);
        let mut routes = Vec::new();
        while let Some(segment) = parts.next() {
            let scope = &scopes[owner];
            let &field = scope.labels.get(segment.as_str()).ok_or_else(|| {
                error(
                    Code::UnknownProperty {
                        spec: scope.spec.name.clone(),
                        property: segment.clone(),
                    },
                    at,
                    format!("Unknown property '{segment}'."),
                )
            })?;
            if let Some(site) = incoming {
                if let Some(flag) = active {
                    active = Some(self.port(scope, owner, site, flag, at));
                }
                if !matches!(
                    self.nodes[arg].form,
                    Form::Number(_) | Form::Text(_) | Form::Boolean(_)
                ) {
                    arg = self.port(scope, owner, site, arg, at);
                }
            }
            let site = (owner, field);
            let Some(&definition) = scope.rows.get(&field) else {
                incoming = Some(site);
                owner = *scope.children.get(&field).ok_or_else(|| {
                    error(
                        Code::InvalidImport,
                        at,
                        format!("Expected an imported instance at '{segment}'."),
                    )
                })?;
                continue;
            };
            if self.bindings.contains_key(&site) || self.copied_lists.contains_key(&site) {
                return Err(error(
                    Code::DuplicateBinding,
                    at,
                    format!("{segment} is already filled"),
                ));
            }
            let count = scope.fallback.get(&field).map_or(0, Vec::len);
            let index = parts
                .next()
                .and_then(|s| s.parse::<usize>().ok())
                .and_then(|n| n.checked_sub(1))
                .filter(|&i| i < count)
                .ok_or_else(|| {
                    error(
                        Code::InvalidRow,
                        at,
                        format!("{segment} has {count} spec-written row(s)"),
                    )
                })?;
            if active.is_none() {
                self.numbered.fixed.insert(site);
            }
            let row = scopes[definition].storage.unwrap_or(definition);
            let remaining = Reference {
                segments: parts.as_slice().to_vec(),
                name: path.name.clone(),
            };
            let nested = remaining
                .segments
                .iter()
                .any(|s| s.bytes().all(|b| b.is_ascii_digit()));
            if nested {
                let route = (row, remaining.to_string());
                let present = active.unwrap_or_else(|| self.push(at, Form::Boolean(true), vec![]));
                if let Some(&(ports, target)) = self.numbered.routes.get(&route) {
                    self.write_pair(site, index, row, ports, (arg, present), at);
                    for (route, ports) in routes {
                        self.numbered.routes.insert(route, (ports, target));
                    }
                    return Ok(target);
                }
                let value = self.change_label(scopes, &[row]);
                let input = self.push(at, Form::Argument((row, value)), vec![]);
                self.member(row, value, format!("#override{value}"), input);
                let flag = self.change_label(scopes, &[row]);
                let no = self.push(at, Form::Boolean(false), vec![]);
                let marker = self.push(at, Form::Given((row, flag), Some(Elem::Boolean)), vec![no]);
                self.member(row, flag, format!("#bound{flag}/{remaining}"), marker);
                routes.push((route, (value, flag)));
                self.write_pair(site, index, row, (value, flag), (arg, present), at);
                arg = self.push(at, Form::Name((row, value)), vec![]);
                active = Some(self.push(at, Form::Name((row, flag)), vec![]));
                owner = row;
                // The next argument is already in this row's scope.
                incoming = None;
                continue;
            }
            let mut target = row;
            for step in &remaining.segments {
                target = *scopes[target]
                    .labels
                    .get(step.as_str())
                    .and_then(|l| scopes[target].children.get(l))
                    .ok_or_else(|| {
                        error(
                            Code::InvalidImport,
                            at,
                            format!("Expected a row import at '{step}'."),
                        )
                    })?;
            }
            let &label = scopes[target]
                .labels
                .get(path.name.as_str())
                .filter(|&&l| {
                    matches!(
                        scopes[target].spec.data.get(l).map(|d| &d.value),
                        Some(DataValue::Definition { .. })
                    )
                })
                .ok_or_else(|| {
                    error(
                        Code::UnknownRowField,
                        at,
                        format!("Unknown row field '{}'.", path.name),
                    )
                })?;
            if scopes[target]
                .open_fields
                .as_ref()
                .is_some_and(|open| !open.contains(&label))
            {
                return Err(error(
                    Code::DuplicateBinding,
                    at,
                    format!("{path} is already filled"),
                ));
            }
            if remaining.segments.is_empty() && active.is_none() {
                self.numbered
                    .rows
                    .entry(site)
                    .or_default()
                    .entry(index)
                    .or_default()
                    .push((label, arg, at.clone()));
            } else {
                let ports = self.row_assignment(scopes, row, &remaining, at)?;
                if active.is_none() {
                    let (seal, yes) = self.seal_row_path(scopes, row, &remaining, at);
                    self.numbered
                        .rows
                        .entry(site)
                        .or_default()
                        .entry(index)
                        .or_default()
                        .push((seal, yes, at.clone()));
                }
                let present = active.unwrap_or_else(|| self.push(at, Form::Boolean(true), vec![]));
                self.write_pair(site, index, row, ports, (arg, present), at);
            }
            for (route, ports) in routes {
                self.numbered.routes.insert(route, (ports, (target, label)));
            }
            return Ok((target, label));
        }
        Err(error(
            Code::InvalidRow,
            at,
            format!("Expected a list declared in '{path}'."),
        ))
    }

    pub(super) fn add_writes(
        &mut self,
        scopes: &[Scope],
        list: MemberId,
        index: usize,
        row: usize,
        (labels, args): (&mut Vec<usize>, &mut Vec<usize>),
        defaults: &mut Vec<(usize, usize)>,
    ) -> Result<(), Error> {
        if let Some(writes) = self
            .numbered
            .rows
            .get_mut(&list)
            .and_then(|rows| rows.remove(&index))
        {
            for (field, arg, at) in writes {
                if let Some(i) = labels.iter().position(|&label| label == field) {
                    let Some(written) = defaults.iter().position(|&(position, _)| position == i)
                    else {
                        return Err(error(
                            Code::DuplicateBinding,
                            &at,
                            "row field is already filled",
                        ));
                    };
                    let (_, argument) = defaults.swap_remove(written);
                    args[i] = arg;
                    self.arguments[argument] = ((row, field), arg);
                } else {
                    labels.push(field);
                    args.push(arg);
                    self.arguments.push(((row, field), arg));
                }
                // The instance the row is copied from gives way to the write.
                if self.row_inherited.contains_key(&(row, field)) {
                    let marker = self.supplied_label(scopes, &at, (row, field));
                    let yes = self.push(&at, Form::Boolean(true), vec![]);
                    self.arguments.push(((row, marker), yes));
                    labels.push(marker);
                    args.push(yes);
                }
            }
        }
        Ok(())
    }
}
