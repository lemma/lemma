use super::Plan;

impl Plan {
    /// Local rules that transitively reference this input, in name order.
    /// This describes the plan. A particular evaluation can read fewer inputs.
    pub fn needed_by<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        input: &str,
    ) -> Option<Vec<&str>> {
        let (instant, public) = self.selection(effective_at).ok()?;
        let input = input.to_ascii_lowercase();
        let refs = &self.formats.references;
        let mut pending = refs.inputs.get(&input)?.clone();
        if self.input_member(instant, &input).is_none() {
            // Dependency paths omit row positions. Follow the selected schema
            // through imports and row templates without inventing a row index.
            let (prefix, field) = input.rsplit_once('.')?;
            let mut site = public;
            for name in prefix.split('.') {
                let key = (site, self.execution.public_member(site, name)?);
                site = self
                    .execution
                    .inherited_definition(key, instant)
                    .or_else(|| self.formats.children.get(&key).copied())
                    .or_else(|| self.formats.rows.get(&key).copied())?;
            }
            self.execution.public_member(site, field)?;
        }
        let users = refs.users.get_or_init(|| {
            let mut users = vec![Vec::new(); refs.edges.len()];
            for (id, inputs) in refs.edges.iter().enumerate() {
                for &source in inputs {
                    users[source].push(id);
                }
            }
            users
        });
        let mut seen = vec![false; users.len()];
        while let Some(id) = pending.pop() {
            if !std::mem::replace(&mut seen[id], true) {
                pending.extend_from_slice(&users[id]);
            }
        }
        Some(
            refs.rules[&public]
                .iter()
                .filter_map(|(name, &id)| seen[id].then_some(name.as_str()))
                .collect(),
        )
    }

    /// Direct local rule dependencies, following bindings across spec boundaries.
    pub fn depends_on<'date>(
        &self,
        effective_at: impl Into<crate::Effective<'date>>,
        rule: &str,
    ) -> Option<Vec<&str>> {
        let (_, public) = self.selection(effective_at).ok()?;

        let mut dependencies = self.direct_dependencies(public);
        dependencies.of(rule)
    }

    pub(super) fn direct_dependencies(&self, public: usize) -> DirectDependencies<'_> {
        let refs = &self.formats.references;
        let mut names = std::collections::BTreeMap::<usize, Vec<&str>>::new();
        for (name, &id) in &refs.rules[&public] {
            names.entry(id).or_default().push(name);
        }
        DirectDependencies {
            plan: self,
            public,
            names,
            seen: vec![false; refs.edges.len()],
            visited: Vec::new(),
        }
    }
}

/// Reuse the reverse rule index and traversal space when describing a whole plan.
pub(super) struct DirectDependencies<'a> {
    plan: &'a Plan,
    public: usize,
    names: std::collections::BTreeMap<usize, Vec<&'a str>>,
    seen: Vec<bool>,
    visited: Vec<usize>,
}

impl<'a> DirectDependencies<'a> {
    pub(super) fn of(&mut self, rule: &str) -> Option<Vec<&'a str>> {
        let refs = &self.plan.formats.references;
        let root = *refs.rules[&self.public].get(&rule.to_ascii_lowercase())?;
        let mut pending = refs.edges[root].clone();
        let mut dependencies = Vec::new();
        while let Some(id) = pending.pop() {
            if std::mem::replace(&mut self.seen[id], true) {
                continue;
            }
            self.visited.push(id);
            if let Some(names) = self.names.get(&id) {
                if id != root {
                    dependencies.extend_from_slice(names)
                }
            } else {
                pending.extend_from_slice(&refs.edges[id]);
            }
        }
        for id in self.visited.drain(..) {
            self.seen[id] = false
        }
        dependencies.sort_unstable();
        Some(dependencies)
    }
}
