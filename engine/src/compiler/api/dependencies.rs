use super::Plan;

impl Plan {
    /// Local rules that transitively reference this input, in name order.
    /// This describes the plan. A particular evaluation can read fewer inputs.
    pub fn needed_by(&self, input: &str) -> Option<Vec<&str>> {
        let refs = &self.formats.references;
        let mut pending = refs.inputs.get(&input.to_ascii_lowercase())?.clone();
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
            refs.rules
                .iter()
                .filter_map(|(name, &id)| seen[id].then_some(name.as_str()))
                .collect(),
        )
    }

    /// Direct local rule dependencies, following bindings across spec boundaries.
    pub fn depends_on(&self, rule: &str) -> Option<Vec<&str>> {
        let mut dependencies = self.direct_dependencies();
        dependencies.of(rule)
    }

    pub(super) fn direct_dependencies(&self) -> DirectDependencies<'_> {
        let refs = &self.formats.references;
        let mut names = std::collections::BTreeMap::<usize, Vec<&str>>::new();
        for (name, &id) in &refs.rules {
            names.entry(id).or_default().push(name);
        }
        DirectDependencies {
            plan: self,
            names,
            seen: vec![false; refs.edges.len()],
            visited: Vec::new(),
        }
    }
}

/// Reuse the reverse rule index and traversal space when describing a whole plan.
pub(super) struct DirectDependencies<'a> {
    plan: &'a Plan,
    names: std::collections::BTreeMap<usize, Vec<&'a str>>,
    seen: Vec<bool>,
    visited: Vec<usize>,
}

impl<'a> DirectDependencies<'a> {
    pub(super) fn of(&mut self, rule: &str) -> Option<Vec<&'a str>> {
        let refs = &self.plan.formats.references;
        let root = *refs.rules.get(&rule.to_ascii_lowercase())?;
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
