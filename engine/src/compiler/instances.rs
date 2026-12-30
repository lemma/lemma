//! The specs whose instances a list or an instance can hold. A list has no spec
//! of its own: each row has one, and a member is read by name in each of them.

use super::parsing::arena::{ExprId, ExprTable};
use super::parsing::{ExpressionKind, ListAddRows, ListCommand, ParentType, Reference};
use super::resolve::Scope;
use super::{Error, Span};
use crate::DiagnosticKind as Code;
use std::collections::BTreeMap;

#[derive(Clone, Default)]
pub(super) struct Instances {
    pub list: bool,
    /// Whether the rows have a key, by the declaration of the list or by `-> key`.
    pub keyed: bool,
    /// Every definition that occurs, in source order. A definition with versions
    /// stands for all of them.
    pub rows: Vec<usize>,
}

impl Instances {
    pub fn extend(&mut self, rows: &[usize]) -> bool {
        let before = self.rows.len();
        for &row in rows {
            if !self.rows.contains(&row) {
                self.rows.push(row);
            }
        }
        self.rows.len() != before
    }
}

/// A path that reads a row around the expression, with the rows it reads.
pub(super) struct Field {
    pub rows: Vec<usize>,
    pub path: Reference,
}

/// What the names in an expression mean where it is written.
pub(super) trait Names {
    /// The row field that a path reads, or `None` when it starts in the spec itself.
    fn field(&self, path: &Reference) -> Result<Option<Field>, Error>;
    /// A rule on a path, whose own instances may not be known yet.
    fn read(&mut self, _rule: (usize, usize)) {}
}

fn versions<'s>(scopes: &'s [Scope], row: usize) -> impl Iterator<Item = usize> + 's {
    let versions = &scopes[row].catalog_versions;
    versions
        .is_empty()
        .then_some(row)
        .into_iter()
        .chain(versions.iter().map(|&(_, version)| version))
}

/// The definitions to read a member from, in order. Definitions of one spec have the same
/// members, so the first of them stands for the others.
pub(super) fn definitions(scopes: &[Scope], rows: &[usize]) -> Vec<usize> {
    if !mixed(scopes, rows) {
        return versions(scopes, rows[0]).collect();
    }
    let mut definitions = Vec::new();
    for version in rows.iter().flat_map(|&row| versions(scopes, row)) {
        if !definitions.contains(&version) {
            definitions.push(version);
        }
    }
    definitions.sort_unstable();
    definitions
}

/// Whether rows of more than one spec, or of several versions of a spec, occur.
/// A definition that follows the versions of its spec is one row definition.
pub(super) fn mixed(scopes: &[Scope], rows: &[usize]) -> bool {
    let first = rows[0];
    rows[1..].iter().any(|&row| {
        !versions(scopes, first)
            .map(|v| std::ptr::from_ref(scopes[v].spec))
            .eq(versions(scopes, row).map(|v| std::ptr::from_ref(scopes[v].spec)))
    })
}

/// The names of the specs, for a diagnostic.
pub(super) fn names(scopes: &[Scope], rows: &[usize]) -> String {
    let mut names = Vec::new();
    for row in rows.iter().flat_map(|&row| versions(scopes, row)) {
        let name = scopes[row].identity();
        if !names.contains(&name) {
            names.push(name);
        }
    }
    let last = names.pop().expect("BUG: rows have a spec");
    if names.is_empty() {
        last
    } else {
        format!("{} and {last}", names.join(", "))
    }
}

/// The definitions of a local use whose instance is copied as a row.
pub(super) fn copied_use(scope: &Scope, path: &Reference) -> Option<(usize, Vec<usize>)> {
    let &alias = scope
        .labels
        .get(path.name.as_str())
        .filter(|label| path.segments.is_empty() && !scope.rows.contains_key(label))?;
    if let Some(&child) = scope.children.get(&alias) {
        return Some((alias, vec![child]));
    }
    let versions = scope
        .alternatives
        .get(&alias)
        .filter(|_| scope.inherited(alias))?;
    Some((alias, versions.iter().map(|&(_, v)| v).collect()))
}

/// The row definition that receives a copy of a named instance.
pub(super) fn receiving_row<'r>(
    scopes: &[Scope],
    rows: impl IntoIterator<Item = &'r usize>,
    sources: &[usize],
) -> Option<usize> {
    rows.into_iter().copied().find(|&row| {
        versions(scopes, row).all(|version| {
            sources
                .iter()
                .any(|&source| std::ptr::eq(scopes[source].spec, scopes[version].spec))
        })
    })
}

/// The instances that a path from any of the owners gives.
pub(super) fn member(
    scopes: &[Scope],
    user: usize,
    owners: &[usize],
    path: &Reference,
    at: &Span,
    names: &mut impl Names,
) -> Result<Option<Instances>, Error> {
    let mut owners = definitions(scopes, owners);
    for (position, name) in path.segments.iter().chain([&path.name]).enumerate() {
        let last = position == path.segments.len();
        let mut found: Option<Instances> = None;
        for &owner in &owners {
            let scope = &scopes[owner];
            let label = scope.labels.get(name.as_str());
            if label.is_none() && owners.len() > 1 {
                return Err(scope.missing(&scopes[user], name, at));
            }
            if let Some(&label) = label.filter(|&&label| label >= scope.spec.data.len()) {
                names.read((owner, label));
            }
            let next = label.and_then(|label| {
                let instance = |rows| Instances {
                    rows,
                    ..Instances::default()
                };
                let list = |rows| Instances {
                    list: true,
                    keyed: scope.keyed_rows.contains(label),
                    rows,
                };
                // The template of a list can have the label of the list itself.
                if let Some(rows) = scope.variant_rows.get(label) {
                    Some(list(rows.clone()))
                } else if let Some(&row) = scope.rows.get(label) {
                    Some(list(vec![row]))
                } else if let Some(versions) = scope.alternatives.get(label) {
                    Some(instance(versions.iter().map(|&(_, v)| v).collect()))
                } else if let Some(&child) = scope.children.get(label) {
                    Some(instance(vec![child]))
                } else if let Some(rows) = scope.row_results.get(label) {
                    Some(instance(rows.clone()))
                } else {
                    scope.catalogs.get(label).cloned().map(list)
                }
            });
            let Some(next) = next.filter(|next| last || !next.list) else {
                if last {
                    return Ok(None);
                }
                return Err(super::error(
                    Code::InvalidImport,
                    at,
                    format!("expected an imported instance at {name}"),
                ));
            };
            match &mut found {
                None => found = Some(next),
                Some(found) if found.list == next.list => {
                    found.keyed &= next.keyed;
                    found.extend(&next.rows);
                }
                Some(_) => return Ok(None),
            }
        }
        let found = found.expect("BUG: a path starts at a definition");
        if last {
            return Ok(Some(found));
        }
        owners = definitions(scopes, &found.rows);
    }
    unreachable!("BUG: a path has a final name")
}

/// The lists and instances in one expression of a rule.
pub(super) struct Expressions<'a, 's> {
    pub scopes: &'a [Scope<'s>],
    pub d: usize,
    pub rule: usize,
    pub table: &'a ExprTable<ExpressionKind>,
    pub known: BTreeMap<ExprId, Option<Instances>>,
}

impl Expressions<'_, '_> {
    /// The instances of an expression.
    pub fn at(
        &mut self,
        root: ExprId,
        at: &Span,
        names: &mut impl Names,
    ) -> Result<Option<Instances>, Error> {
        let mut stack = vec![root];
        let mut order = Vec::new();
        while let Some(id) = stack.pop() {
            if self.known.contains_key(&id) {
                continue;
            }
            order.push(id);
            match self.table.kind(id) {
                ExpressionKind::Member { base, .. } => stack.push(*base),
                ExpressionKind::ListCommand { list, command } => match command {
                    ListCommand::Add {
                        rows: ListAddRows::Values(values),
                    } => {
                        stack.push(*list);
                        stack.extend(values);
                    }
                    ListCommand::Add { .. }
                    | ListCommand::First
                    | ListCommand::Last
                    | ListCommand::Find { .. }
                    | ListCommand::Where { .. }
                    | ListCommand::Sort { .. }
                    | ListCommand::Top { .. }
                    | ListCommand::Key { .. } => stack.push(*list),
                    _ => (),
                },
                _ => (),
            }
        }
        // An expression follows its operands in the table.
        order.sort_unstable();
        for id in order {
            let found = self.expression(id, at, names)?;
            self.known.insert(id, found);
        }
        Ok(self.known[&root].clone())
    }

    fn expression(
        &self,
        id: ExprId,
        at: &Span,
        names: &mut impl Names,
    ) -> Result<Option<Instances>, Error> {
        let scopes = self.scopes;
        let scope = &scopes[self.d];
        let empty = || Instances {
            list: true,
            ..Instances::default()
        };
        match self.table.kind(id) {
            ExpressionKind::Reference(path) => match names.field(path)? {
                Some(Field { rows, path }) => member(scopes, self.d, &rows, &path, at, names),
                None => member(scopes, self.d, &[self.d], path, at, names),
            },
            ExpressionKind::List => Ok(Some(empty())),
            ExpressionKind::ListType { element } => Ok(typed_list(element)
                .and_then(|name| scope.typed_rows.get(&(self.rule, name)))
                .map(|&row| Instances {
                    rows: vec![row],
                    ..empty()
                })),
            ExpressionKind::Member { base, path } => {
                match self.known[base].as_ref().filter(|base| !base.list) {
                    Some(base) => member(scopes, self.d, &base.rows, path, at, names),
                    None => Ok(None),
                }
            }
            ExpressionKind::ListCommand { list, command } => {
                let Some(mut found) = self.known.get(list).cloned().flatten().filter(|l| l.list)
                else {
                    return Ok(None);
                };
                let mut keyed = found.keyed;
                match command {
                    ListCommand::First | ListCommand::Last | ListCommand::Find { .. } => {
                        found.list = false;
                        found.keyed = false;
                    }
                    ListCommand::Key { .. } => {
                        found.keyed = true;
                        keyed = true;
                    }
                    ListCommand::Add {
                        rows: ListAddRows::Values(values),
                    } => {
                        for value in values {
                            if let ExpressionKind::Reference(path) = self.table.kind(*value) {
                                if let Some((_, sources)) = copied_use(scope, path).filter(|_| {
                                    // An ambiguous name is reported with the value.
                                    matches!(names.field(path), Ok(None))
                                }) {
                                    found.extend(&[self.row(&found.rows, &sources)]);
                                    continue;
                                }
                            }
                            if let Some(added) = &self.known[value] {
                                keyed |= added.keyed;
                                found.extend(&added.rows);
                            }
                        }
                    }
                    ListCommand::Add { .. }
                    | ListCommand::Where { .. }
                    | ListCommand::Sort { .. }
                    | ListCommand::Top { .. } => (),
                    _ => return Ok(None),
                }
                if keyed && !found.rows.is_empty() && mixed(scopes, &found.rows) {
                    return Err(mixed_key(scopes, &found.rows, at));
                }
                Ok(Some(found))
            }
            _ => Ok(None),
        }
    }

    /// The row definition for a named instance that is added to rows of `list`.
    pub fn row(&self, list: &[usize], sources: &[usize]) -> usize {
        let named = self.scopes[self.d].named_rows.get(&self.rule);
        receiving_row(
            self.scopes,
            list.iter().chain(named.into_iter().flatten()),
            sources,
        )
        .expect("BUG: a rule has a row definition for every instance it names")
    }
}

/// The spec that a list type names (`tariff list`).
pub(super) fn typed_list(element: &ParentType) -> Option<&str> {
    let ParentType::List { inner } = element else {
        return None;
    };
    match inner.as_ref() {
        ParentType::Custom { name } => Some(name.as_str()),
        _ => None,
    }
}

/// An error for a key on rows that do not have the same fields.
pub(super) fn mixed_key(scopes: &[Scope], rows: &[usize], at: &Span) -> Error {
    super::error(
        Code::InvalidListKey,
        at,
        format!(
            "a list with a key holds instances of one spec. This list holds instances of {}",
            names(scopes, rows)
        ),
    )
}
