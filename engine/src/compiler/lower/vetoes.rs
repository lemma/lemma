//! A rule that is always a veto has no type of its own. Every place that reads it
//! gives it the type that place needs: the type of a sibling branch or operand.
use super::{error, Error, Form, Graph, MemberId, Op};
use crate::DiagnosticKind as Code;
use crate::Rational;
use std::collections::{BTreeMap, BTreeSet};

/// The type a veto takes where it is read.
#[derive(Clone, Copy)]
enum Witness {
    /// The type of this node, which is not read.
    Node(usize),
    Date,
}

/// The nodes of a choice that can be its result.
fn results(parts: &[usize]) -> impl Iterator<Item = usize> + '_ {
    std::iter::once(parts[0]).chain(parts[1..].chunks_exact(2).map(|branch| branch[1]))
}

impl Graph {
    pub(super) fn type_vetoes(&mut self) -> Result<(), Error> {
        if self.polymorphic.is_empty() {
            return Ok(());
        }
        let vetoes = self.always_vetoes();
        let mut typed = self.type_branches(&vetoes);
        self.type_operands(&vetoes, &mut typed);
        self.check_vetoes(&vetoes, &typed)
    }

    /// The node with the type of a member. None for a veto that nothing gives a type.
    pub(super) fn typed_root(&self, member: MemberId) -> Option<usize> {
        if self.polymorphic.contains_key(&member) {
            self.veto_types.get(&member).copied()
        } else {
            Some(self.roots[&member])
        }
    }

    fn reads_veto(&self, id: usize) -> bool {
        match &self.nodes[id].form {
            Form::Name(member) | Form::Projection(member) => self.polymorphic.contains_key(member),
            Form::Across(definitions, label) => definitions
                .iter()
                .all(|&d| self.polymorphic.contains_key(&(d, *label))),
            _ => false,
        }
    }

    /// Which nodes are a veto whatever the data is. Adds the members that only
    /// pass such a veto on to `polymorphic`.
    fn always_vetoes(&mut self) -> Vec<bool> {
        let mut readers = BTreeMap::<MemberId, Vec<usize>>::new();
        let mut choices = vec![Vec::new(); self.nodes.len()];
        let mut open = vec![0; self.nodes.len()];
        let mut members = BTreeMap::<usize, Vec<MemberId>>::new();
        for (&member, &root) in &self.roots {
            members.entry(root).or_default().push(member);
        }
        let mut found = Vec::new();
        for (id, node) in self.nodes.iter().enumerate() {
            match &node.form {
                Form::Violation(..) | Form::BooleanViolation(_) | Form::DateViolation => {
                    found.push(id)
                }
                Form::Name(member) | Form::Projection(member) => {
                    open[id] = 1;
                    readers.entry(*member).or_default().push(id);
                }
                Form::Across(definitions, label) => {
                    open[id] = definitions.len();
                    for &d in definitions {
                        readers.entry((d, *label)).or_default().push(id);
                    }
                }
                Form::Choose => {
                    for part in results(&node.parts) {
                        open[id] += 1;
                        choices[part].push(id);
                    }
                }
                _ => {}
            }
        }
        let mut vetoes = vec![false; self.nodes.len()];
        while let Some(id) = found.pop() {
            vetoes[id] = true;
            let mut reached = std::mem::take(&mut choices[id]);
            for member in members.remove(&id).unwrap_or_default() {
                self.polymorphic
                    .entry(member)
                    .or_insert_with(|| self.nodes[id].at.clone());
                reached.extend(readers.remove(&member).unwrap_or_default());
            }
            for reader in reached {
                open[reader] -= 1;
                if open[reader] == 0 {
                    found.push(reader);
                }
            }
        }
        vetoes
    }

    /// Give the vetoes among the results of a choice the type of its first
    /// result that has one.
    fn type_branches(&mut self, vetoes: &[bool]) -> BTreeSet<usize> {
        let mut typed = BTreeSet::new();
        for id in 0..vetoes.len() {
            if vetoes[id] || !matches!(self.nodes[id].form, Form::Choose) {
                continue;
            }
            let witness = results(&self.nodes[id].parts)
                .find(|&part| !vetoes[part])
                .expect("BUG: a choice that is not always a veto has another result");
            let mut pending = vec![id];
            while let Some(choice) = pending.pop() {
                let parts: Vec<_> = results(&self.nodes[choice].parts)
                    .filter(|&part| vetoes[part])
                    .collect();
                for part in parts {
                    match self.nodes[part].form {
                        Form::BooleanViolation(goal) => {
                            self.nodes[part].form = Form::Violation(goal, witness);
                        }
                        Form::Violation(goal, raw) if vetoes[raw] => {
                            self.nodes[part].form = Form::Violation(goal, witness);
                        }
                        Form::Choose if typed.insert(part) => pending.push(part),
                        Form::Name(_) | Form::Projection(_) | Form::Across(..) => {
                            self.type_veto(part, Witness::Node(witness), &mut typed);
                        }
                        _ => {}
                    }
                }
            }
        }
        typed
    }

    /// Give a veto that is an operand the type of the other operand.
    fn type_operands(&mut self, vetoes: &[bool], typed: &mut BTreeSet<usize>) {
        let mut number = None;
        for id in 0..vetoes.len() {
            let node = &self.nodes[id];
            // Calendar predicates require dates. The comparisons generated for
            // past and future compare against the calculation clock.
            let dates = match node.form {
                Form::Calendar(..) => true,
                Form::Primitive(Op::Ge | Op::Le | Op::Gt | Op::Lt) => node.parts.iter().any(|&p| {
                    matches!(self.nodes[p].form, Form::Name((owner, label))
                        if self.clocks.get(&owner) == Some(&label))
                }),
                _ => false,
            };
            if !dates
                && !matches!(
                    node.form,
                    Form::Compare(..) | Form::Additive(..) | Form::Primitive(Op::Mul | Op::Div)
                )
            {
                continue;
            }
            let parts = node.parts.clone();
            // A product or quotient with a number keeps the type of the other operand.
            let scales = matches!(node.form, Form::Primitive(Op::Mul | Op::Div));
            let divides = matches!(node.form, Form::Primitive(Op::Div));
            let other = parts.iter().copied().find(|&part| !vetoes[part]);
            for (index, part) in parts.into_iter().enumerate() {
                if !self.reads_veto(part) {
                    continue;
                }
                let other = other.filter(|_| !scales || divides && index == 0);
                let witness = match (dates, other) {
                    (true, _) => Witness::Date,
                    (false, Some(other)) => Witness::Node(other),
                    (false, None) => Witness::Node(match number {
                        Some(number) => number,
                        None => {
                            let at = self.nodes[id].at.clone();
                            let zero = Rational::fraction(0, 1).expect("BUG: 0 is a number");
                            *number.insert(self.push(&at, Form::Number(zero), vec![]))
                        }
                    }),
                };
                self.type_veto(part, witness, typed);
            }
        }
    }

    /// Make the read `id` a choice of the type of `witness` whose condition is
    /// the read. The condition is a veto, so the choice is that veto.
    fn type_veto(&mut self, id: usize, witness: Witness, typed: &mut BTreeSet<usize>) {
        let at = self.nodes[id].at.clone();
        let form = match witness {
            Witness::Node(node) => Form::Violation(crate::runtime::goal::VETO, node),
            Witness::Date => Form::DateViolation,
        };
        let result = self.push(&at, form, vec![]);
        let read = self.nodes.len();
        let choice = super::Occurrence {
            at,
            form: Form::Choose,
            parts: vec![result, read, result],
        };
        let read = std::mem::replace(&mut self.nodes[id], choice);
        if let Form::Name(member) | Form::Projection(member) = read.form {
            self.veto_types.entry(member).or_insert(result);
        }
        self.nodes.push(read);
        typed.insert(id);
    }

    /// Every read of a veto must stand where its type is known or not needed.
    fn check_vetoes(&mut self, vetoes: &[bool], typed: &BTreeSet<usize>) -> Result<(), Error> {
        let mut settled: BTreeSet<usize> = self
            .polymorphic
            .keys()
            .filter_map(|member| self.roots.get(member).copied())
            .collect();
        let mut conditions = Vec::<usize>::new();
        for (id, node) in self.nodes.iter().enumerate() {
            match node.form {
                // Conditions and the operands of `not`, `and` and `or` are boolean.
                Form::IsVeto => settled.extend(&node.parts),
                Form::Junction(_) | Form::Primitive(Op::Not) => conditions.extend(&node.parts),
                Form::Filter | Form::Any | Form::All | Form::Find => {
                    conditions.extend(&node.parts[1..])
                }
                Form::Choose => {
                    // The condition of a typed read is that read.
                    let guards = node.parts[1..].iter().step_by(2);
                    if typed.contains(&id) {
                        settled.extend(guards);
                    } else {
                        conditions.extend(guards);
                    }
                    if vetoes.get(id) == Some(&true) && !typed.contains(&id) {
                        settled.extend(results(&node.parts));
                    }
                }
                _ => {}
            }
        }
        for id in conditions {
            if let Form::Name(member) | Form::Projection(member) = self.nodes[id].form {
                if self.polymorphic.contains_key(&member) {
                    self.veto_types.entry(member).or_insert(self.roots[&member]);
                }
            }
            settled.insert(id);
        }
        for (id, node) in self.nodes.iter().enumerate() {
            if settled.contains(&id) {
                continue;
            }
            let at = match &node.form {
                Form::Name(member) | Form::Projection(member) => self.polymorphic.get(member),
                Form::Across(definitions, label) => definitions
                    .iter()
                    .find_map(|&d| self.polymorphic.get(&(d, *label))),
                _ => None,
            };
            if let Some(at) = at {
                return Err(error(
                    Code::UnresolvedDataType,
                    at,
                    "A rule needs a branch that returns a value to determine its data type.",
                ));
            }
        }
        Ok(())
    }
}
