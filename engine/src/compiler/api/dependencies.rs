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
        let pending = refs.inputs.get(&input)?.clone();
        let mut own = !self
            .formats
            .repository_declarations
            .contains_key(&(public, input.clone()));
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
                    .or_else(|| {
                        own = false;
                        self.formats.rows.get(&key).copied()
                    })?;
            }
            self.execution.public_member(site, field)?;
        }
        let mut consumers = self.consumers(public);
        Some(if own {
            consumers.of_own(pending)
        } else {
            consumers.of(pending)
        })
    }

    /// Find the local rules that read inputs, over the reversed dependencies.
    pub(super) fn consumers(&self, public: usize) -> Consumers<'_> {
        let refs = &self.formats.references;
        let users = refs.users.get_or_init(|| {
            let mut users = vec![Vec::new(); refs.edges.len()];
            for (id, inputs) in refs.edges.iter().enumerate() {
                for &source in inputs {
                    users[source].push(id);
                }
            }
            users
        });
        Consumers {
            users,
            references: refs,
            names: self.rule_names(public),
            seen: vec![false; users.len()],
        }
    }

    fn rule_names(&self, public: usize) -> RuleNames<'_> {
        let mut names = RuleNames::new();
        for (name, &id) in &self.formats.references.rules[&public] {
            names.entry(id).or_default().push(name);
        }
        names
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
        DirectDependencies {
            plan: self,
            public,
            names: self.rule_names(public),
            seen: vec![false; refs.edges.len()],
            visited: Vec::new(),
        }
    }
}

/// The local rules of a spec by their nodes.
type RuleNames<'a> = std::collections::BTreeMap<usize, Vec<&'a str>>;

/// Reuse the traversal space when naming the rules that need each input of a plan.
pub(super) struct Consumers<'a> {
    users: &'a [Vec<usize>],
    references: &'a crate::compiler::lower::evidence::References,
    names: RuleNames<'a>,
    seen: Vec<bool>,
}

impl<'a> Consumers<'a> {
    /// The local rules that transitively reference one of these nodes, in name order.
    pub(super) fn of(&mut self, nodes: Vec<usize>) -> Vec<&'a str> {
        let mut rules = self.reach(nodes, None);
        rules.sort_unstable();
        rules
    }

    /// The same for inputs of the spec itself. Rows of the spec's own type
    /// have the same declarations and read their own values.
    pub(super) fn of_own(&mut self, nodes: Vec<usize>) -> Vec<&'a str> {
        let mut passed = Vec::new();
        let mut rules = self.reach(nodes, Some(&mut passed));
        rules.extend(self.reach(passed, None));
        rules.sort_unstable();
        rules.dedup();
        rules
    }

    /// With `passed`, leave out reads through such rows, and collect the members
    /// of the rows that take a value from the spec itself.
    fn reach(
        &mut self,
        mut pending: Vec<usize>,
        mut passed: Option<&mut Vec<usize>>,
    ) -> Vec<&'a str> {
        let mut visited = Vec::new();
        let mut rules = Vec::new();
        while let Some(id) = pending.pop() {
            if std::mem::replace(&mut self.seen[id], true) {
                continue;
            }
            visited.push(id);
            rules.extend(self.names.get(&id).into_iter().flatten());
            for &user in &self.users[id] {
                match &mut passed {
                    Some(rows) if self.references.row_values.contains(&(user, id)) => {
                        rows.push(user);
                    }
                    Some(_) if self.references.row_reads.contains(&(user, id)) => {}
                    _ => pending.push(user),
                }
            }
        }
        for id in visited {
            self.seen[id] = false
        }
        rules
    }
}

/// Reuse the reverse rule index and traversal space when describing a whole plan.
pub(super) struct DirectDependencies<'a> {
    plan: &'a Plan,
    public: usize,
    names: RuleNames<'a>,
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
