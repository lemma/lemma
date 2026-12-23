//! Each step appears once. Edges address earlier steps in the same trace.
use super::{format, on_demand, path_string, Explanation, Outcome, Target, Violation};
use crate::runtime::{ir::program::Node, ir::syntax::Op, Temporal};
use serde::{ser::SerializeStruct, Serialize, Serializer};
use std::{cell::OnceCell, collections::BTreeMap, ops::Deref};

/// The ordered evaluation trace of one result, shared by all presentations.
#[derive(Serialize)]
pub struct ExplanationGraph {
    /// Indices of key fields actually read for each one-based row path.
    pub row_keys: BTreeMap<String, Vec<usize>>,
    body: String,
    steps: Vec<Explanation>,
}

// Grouped guards and numeric search branches share the enclosing rule's
// source span. Present the authored tests and selected body, keeping the
// complete machine trace available through Explanation::reads.
pub(super) fn choice_reads(steps: &[Explanation], root: &Explanation) -> Vec<usize> {
    let mut reads = root.reads.clone();
    while let Some(&id) = reads.last() {
        let step = &steps[id];
        if !step.synthetic || step.op != "choose" || step.origins != root.origins {
            break;
        }
        reads.pop();
        reads.extend(step.reads.iter().copied().filter(|&child| {
            let guard = &steps[child];
            !(guard.synthetic && guard.op == "lt" && guard.origins == root.origins)
        }));
    }
    reads
}

impl ExplanationGraph {
    pub fn body(&self) -> &str {
        &self.body
    }
    pub fn steps(&self) -> &[Explanation] {
        &self.steps
    }
    /// Ready list elements can have a value without an evaluating expression.
    pub fn root(&self) -> Option<&Explanation> {
        self.steps.last()
    }
}

impl Deref for ExplanationGraph {
    type Target = [Explanation];
    fn deref(&self) -> &Self::Target {
        self.steps()
    }
}

impl<'a> IntoIterator for &'a ExplanationGraph {
    type Item = &'a Explanation;
    type IntoIter = std::slice::Iter<'a, Explanation>;
    fn into_iter(self) -> Self::IntoIter {
        self.steps.iter()
    }
}

// Generated declarations have a reserved suffix, or no authored member at all.
fn authored_name(label: &str) -> Option<&str> {
    let name = label.split_once('#').map_or(label, |(prefix, _)| prefix);
    (!name.is_empty()).then_some(name)
}

impl Outcome {
    pub(super) fn build_explanation(&self) -> ExplanationGraph {
        let mut answer = self.0.state.borrow_mut();
        let trace = match &self.0.target {
            Target::Root(label) => on_demand(answer.trace(*label)),
            Target::Nested(path) => on_demand(answer.trace_at(path)),
        }
        .expect("BUG: missing explanation target");
        let formats = &self.0.formats;
        let mut indices = BTreeMap::new();
        let mut steps: Vec<Explanation> = Vec::with_capacity(trace.len());
        let mut declarations = Vec::with_capacity(trace.len());
        for t in trace {
            let place = t.step.place;
            let index = steps.len();
            indices.insert((place.frame, place.expr), index);
            let owner = t.owner.map(|l| (t.definition, l));
            let declared = owner.filter(|_| t.member_root);
            let public =
                declared.map(|(d, l)| (d, formats.subjects.get(&(d, l)).copied().unwrap_or(l)));

            let declaration = t.origins[0].declaration;
            let member = declared.and_then(|_| authored_name(declaration).map(str::to_owned));
            let reads: Vec<usize> = t
                .step
                .reads
                .iter()
                .map(|p| indices[&(p.frame, p.expr)])
                .collect();
            let op = operation(t.node);
            let calendar = formats.execution.sources().calendar_caller(&t.instance);
            let (prefix, identity) = calendar
                .map_or((t.instance.len(), t.identity), |(prefix, identity, _)| {
                    (prefix, identity)
                });
            let instance = path_string(&t.instance[..prefix]);
            let internal = calendar.is_some()
                || instance.starts_with('#')
                || (declared.is_some() && member.is_none());
            let source = owner.and_then(|(d, l)| {
                t.origins
                    .iter()
                    .find_map(|o| formats.formulas.expression(d, l, o.span, &instance))
            });
            let synthetic = declared.is_some() && declaration.contains('#')
                || (source.is_none() && member.is_none());
            let formula = public.and_then(|(d, l)| {
                if matches!(t.node, Node::Choose(..)) && formats.formulas.has_guards(d, l) {
                    let mut selected = *reads
                        .last()
                        .expect("BUG: a choice reads a condition or its result");
                    if steps[selected].synthetic && steps[selected].op == "choose" {
                        selected = *choice_reads(&steps, &steps[selected])
                            .last()
                            .expect("BUG: grouped guards read a result");
                    }
                    Some(steps[selected].expression.clone())
                } else {
                    formats.formulas.body(d, l, &instance)
                }
            });
            let expression = source
                .or_else(|| formula.clone())
                .or_else(|| member.clone())
                .unwrap_or_else(|| op.to_owned());

            let local = t.origins.iter().find_map(|o| {
                formats
                    .step_styles
                    .get(&o.span.file)?
                    .get(&(place.expr, o.span.start, o.span.end))
            });
            let input = declared
                .and_then(|key| formats.inputs.get(&key))
                .or_else(|| public.and_then(|key| formats.inputs.get(&key)))
                .or_else(|| local.and_then(|s| s.input.as_ref()));
            let supplied = formats.supplied(&t.instance, input.map(AsRef::as_ref));
            declarations.push((public, input.filter(|_| supplied.is_none())));
            let style = supplied
                .map(|s| &s.style)
                .or_else(|| declared.and_then(|key| formats.styles.get(&key)))
                .or_else(|| public.and_then(|key| formats.styles.get(&key)))
                .or_else(|| local.and_then(|s| s.format.as_ref()))
                .cloned();
            let temporal = local.map_or(Temporal::Plain, |s| s.temporal);
            let pipeline = public.and_then(|(d, l)| {
                t.origins
                    .iter()
                    .find_map(|o| formats.formulas.pipeline(d, l, o.span))
            });
            steps.push(Explanation {
                pipeline,
                expression,
                member,
                body: formula,
                synthetic,
                internal,
                written_amount: false,
                op: if local.is_some_and(|s| s.conversion)
                    || owner.is_some_and(|(d, l)| {
                        t.origins
                            .iter()
                            .any(|o| formats.formulas.is_conversion(d, l, o.span))
                    }) {
                    "conversion"
                } else {
                    op
                }
                .to_owned(),
                style,
                temporal,
                state: self.0.state.clone(),
                result: t.step.outcome,
                repository: identity.repository.clone(),
                spec: identity.name.clone(),
                effective_from: identity.effective_from,
                instance,
                path: supplied.map_or(t.instance, |s| s.owner.clone()),
                positions: t.positions,
                origins: t
                    .origins
                    .into_iter()
                    .map(|o| {
                        (
                            calendar
                                .map(|(_, _, subject)| subject)
                                .or_else(|| authored_name(o.declaration))
                                .unwrap_or(&identity.name)
                                .to_owned(),
                            o.span.clone(),
                        )
                    })
                    .collect(),
                reads,
                formatted: OnceCell::new(),
                violations: Vec::new(),
            });
        }
        for (i, (key, input)) in declarations.into_iter().enumerate() {
            let (prior, rest) = steps.split_at_mut(i);
            let step = &mut rest[0];
            if let Some((d, l)) = key {
                let member = &answer.sources().definitions[d].members[&l];
                step.member = authored_name(&member.name).map(str::to_owned);
                step.temporal = formats
                    .temporal_ranges
                    .get(&(d, l))
                    .copied()
                    .unwrap_or(member.temporal);
                // Only a range uses a pair of offsets for one formatted
                // result. List items have their own indexed offset paths.
                if step.temporal != Temporal::Plain
                    && matches!(step.result, super::CoreOutcome::Val(id) if crate::runtime::eval::cells::list_len(answer.heap(),id).is_none())
                {
                    if let Some(style) = format::zone_style(
                        &mut answer,
                        &step.path,
                        l,
                        step.temporal,
                        step.style.as_deref(),
                        None,
                    ) {
                        step.style = Some(style.into());
                    }
                }
            }
            if let Some((owner, style, written)) =
                input.and_then(|input| formats.row_unit(&mut answer, &step.path, input))
            {
                step.written_amount = written;
                step.path = owner;
                step.style = Some(style.clone());
            }
            if step.style.is_none() && matches!(step.op.as_str(), "name" | "project" | "binder") {
                if let Some(&read) = step.reads.last() {
                    let target = &prior[read];
                    step.style.clone_from(&target.style);
                    step.path.clone_from(&target.path);
                    step.temporal = target.temporal;
                }
            }
            step.violations = self.decode_violations(&answer, step.result);
        }
        // A shared memo records completion order, which depends on what the
        // caller read first. Present the target's own dependency order, with
        // shared reads occurring once and every edge pointing backwards.
        if let Some(root) = steps.len().checked_sub(1) {
            let dependencies = steps
                .iter()
                .map(|step| step.reads.iter().rev().copied().collect())
                .collect();
            let order =
                crate::compiler::lower::evidence::dependency_order(dependencies, [root], |_| {
                    unreachable!("BUG: a trace only reads earlier steps")
                })
                .expect("BUG: trace is acyclic");
            assert_eq!(
                order.len(),
                steps.len(),
                "BUG: disconnected explanation step"
            );
            let mut positions = vec![0; steps.len()];
            for (position, &index) in order.iter().enumerate() {
                positions[index] = position;
            }
            for step in &mut steps {
                for read in &mut step.reads {
                    *read = positions[*read];
                }
            }
            for i in 0..steps.len() {
                while positions[i] != i {
                    let target = positions[i];
                    steps.swap(i, target);
                    positions.swap(i, target);
                }
            }
        }
        let body = steps.last().map_or_else(String::new, |s| {
            s.body().unwrap_or(&s.expression).to_owned()
        });
        let mut row_keys = BTreeMap::<String, Vec<usize>>::new();
        let mut keys = std::collections::BTreeSet::new();
        for step in &steps {
            if step.op == "unique" {
                for &id in step.reads.iter().skip(1) {
                    let field = &steps[id];
                    if field.member.is_some() && !field.instance.is_empty() && keys.insert(id) {
                        row_keys.entry(field.instance.clone()).or_default().push(id);
                    }
                }
            }
        }
        ExplanationGraph {
            body,
            steps,
            row_keys,
        }
    }
}

impl Explanation {
    /// The member's selected formula, or the condition that prevented selection.
    pub fn body(&self) -> Option<&str> {
        self.body.as_deref()
    }

    pub fn path(&self) -> String {
        match &self.member {
            Some(m) if !self.instance.is_empty() => format!("{}.{m}", self.instance),
            Some(m) => m.clone(),
            None => self.instance.clone(),
        }
    }

    pub fn format(&self) -> Option<&str> {
        self.formatted
            .get_or_init(|| {
                let value = self.value()?;
                format::step_text(
                    &mut self.state.borrow_mut(),
                    &self.path,
                    self.style.as_deref(),
                    self.temporal,
                    value,
                )
            })
            .as_deref()
    }
    pub fn violations(&self) -> &[Violation] {
        &self.violations
    }
}

impl Serialize for Explanation {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut s = serializer.serialize_struct("Explanation", 17)?;
        s.serialize_field("pipeline", &self.pipeline)?;
        s.serialize_field("body", &self.body)?;
        s.serialize_field("path", &self.path())?;
        s.serialize_field("synthetic", &self.synthetic)?;
        s.serialize_field("member", &self.member)?;
        s.serialize_field("op", &self.op)?;
        s.serialize_field("expression", &self.expression)?;
        s.serialize_field("value", &self.value())?;
        s.serialize_field("formatted", &self.format())?;
        s.serialize_field("violations", &self.violations)?;
        s.serialize_field("repository", &self.repository)?;
        s.serialize_field("spec", &self.spec)?;
        s.serialize_field("effective_from", &self.effective_from)?;
        s.serialize_field("instance", &self.instance)?;
        s.serialize_field("positions", &self.positions)?;
        s.serialize_field("origins", &self.origins)?;
        s.serialize_field("reads", &self.reads)?;
        s.end()
    }
}

fn operation(node: &Node) -> &'static str {
    match node {
        Node::Boolean(..) => "boolean",
        Node::Number(..) => "number",
        Node::Text(..) => "text",
        Node::Given(..) => "given",
        Node::SelfInstance => "self_instance",
        Node::Name(..) => "name",
        Node::Binder(..) => "binder",
        Node::Project(..) => "project",
        Node::Apply(..) => "apply",
        Node::Unit(..) => "unit",
        Node::Prim(op, _) => match op {
            Op::Add => "add",
            Op::Sub => "sub",
            Op::Mod => "mod",
            Op::Mul => "mul",
            Op::Div => "div",
            Op::Pow => "pow",
            Op::Abs => "abs",
            Op::Round => "round",
            Op::Floor => "floor",
            Op::Ceil => "ceil",
            Op::Sqrt => "sqrt",
            Op::Sin => "sin",
            Op::Cos => "cos",
            Op::Tan => "tan",
            Op::Asin => "asin",
            Op::Acos => "acos",
            Op::Atan => "atan",
            Op::Log => "log",
            Op::Exp => "exp",
            Op::Lt => "lt",
            Op::Le => "le",
            Op::Gt => "gt",
            Op::Ge => "ge",
            Op::Is => "is",
            Op::Not => "not",
            Op::ToNumber => "to_number",
            Op::ToRatio => "to_ratio",
            Op::TextLength => "text_length",
        },
        Node::Range(..) => "range",
        Node::Lower(..) => "lower",
        Node::IsVeto(..) => "is_veto",
        Node::Upper(..) => "upper",
        Node::Member(..) => "member",
        Node::And(..) => "and",
        Node::Or(..) => "or",
        Node::Choose(..) => "choose",
        Node::Violate(..) => "violate",
        Node::List(..) => "list",
        Node::Append(..) => "append",
        Node::Map(..) => "map",
        Node::Filter(..) => "filter",
        Node::Sort(..) => "sort",
        Node::Find(..) => "find",
        Node::Any(..) => "any",
        Node::All(..) => "all",
        Node::Sum(..) => "sum",
        Node::Product(..) => "product",
        Node::Top(..) => "top",
        Node::First(..) => "first",
        Node::Last(..) => "last",
        Node::Unique(..) => "unique",
        Node::Index(..) => "index",
        Node::Lookup(..) => "lookup",
        Node::SizeOf(..) => "size_of",
    }
}
