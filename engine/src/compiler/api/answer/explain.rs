//! Each step appears once. Edges address earlier steps in the same trace.
use super::{
    data, format, on_demand, AnswerFormats, CoreOutcome, Explanation, Outcome, State, Target,
    Violation,
};
use crate::compiler::lower::formulas::Authored;
use crate::runtime::{eval::cells, ir::program::Node, ir::syntax::Op, Segment, Temporal};
use serde::{ser::SerializeStruct, Serialize, Serializer};
use std::{
    cell::{OnceCell, RefCell},
    collections::{BTreeMap, VecDeque},
    ops::Deref,
    rc::Rc,
    sync::Arc,
};

/// The ordered evaluation trace of one result, shared by all presentations.
pub struct ExplanationGraph {
    /// Indices of the key fields that were read, for each row.
    pub(super) keys: BTreeMap<usize, Vec<usize>>,
    body: String,
    steps: Vec<Explanation>,
    pub(super) shared: Rc<Shared>,
}

/// What the steps of one explanation share, so that each stores its own part only.
pub(super) struct Shared {
    pub state: State,
    formats: Arc<AnswerFormats>,
    pub places: Places,
    printed: RefCell<Printed>,
}

/// The path that was printed last, with the end of each place on it. The next step usually has
/// the same instance or one just above or below it.
#[derive(Default)]
struct Printed {
    text: String,
    ends: Vec<(usize, usize)>,
}

/// The caller paths of the instances, in a tree. Place 0 is the root.
#[derive(Default)]
pub(super) struct Places {
    /// The place above and the last segment of every place after the root.
    parts: Vec<(usize, Segment)>,
    /// The number of segments of the path of every place after the root.
    depths: Vec<usize>,
    below: BTreeMap<(usize, Segment), usize>,
}

impl Places {
    /// A name has the same spelling whether or not a path goes on below it.
    fn key(above: usize, part: &Segment) -> (usize, Segment) {
        let part = match part {
            Segment::Application(name) => Segment::Member(name.clone()),
            other => other.clone(),
        };
        (above, part)
    }

    fn add(&mut self, above: usize, part: Segment) -> usize {
        let next = self.parts.len() + 1;
        let place = *self.below.entry(Self::key(above, &part)).or_insert(next);
        if place == next {
            self.parts.push((above, part));
            self.depths.push(self.depth(above) + 1);
        }
        place
    }

    /// The first row of the list that a member of this place is written as.
    pub fn first_row(&self, place: usize, member: &str) -> Option<usize> {
        let list = member.split('.').try_fold(place, |place, name| {
            self.below
                .get(&(place, Segment::Member(name.to_owned())))
                .copied()
        })?;
        self.below.get(&(list, Segment::Position(1))).copied()
    }

    fn depth(&self, place: usize) -> usize {
        place.checked_sub(1).map_or(0, |index| self.depths[index])
    }

    fn up(&self, place: usize, steps: usize) -> usize {
        (0..steps).fold(place, |place, _| self.parts[place - 1].0)
    }

    fn path(&self, place: usize) -> Vec<Segment> {
        let mut path = Vec::new();
        let mut at = place;
        while at != 0 {
            let (above, part) = &self.parts[at - 1];
            path.push(part.clone());
            at = *above;
        }
        path.reverse();
        path
    }
}

impl Shared {
    /// The caller path of a place as text.
    pub fn path(&self, place: usize) -> String {
        let Printed { text, ends } = &mut *self.printed.borrow_mut();
        let places = &self.places;
        let mut new = Vec::new();
        let mut at = place;
        let end = loop {
            let Some(index) = places.depth(at).checked_sub(1) else {
                break 0;
            };
            if let Some(&(_, end)) = ends.get(index).filter(|&&(known, _)| known == at) {
                break end;
            }
            new.push(at);
            at = places.parts[at - 1].0;
        };
        if new.is_empty() {
            return text[..end].to_owned();
        }
        text.truncate(end);
        ends.truncate(places.depth(at));
        for at in new.into_iter().rev() {
            match &places.parts[at - 1].1 {
                Segment::Member(name) | Segment::Application(name) => {
                    if !text.is_empty() {
                        text.push('.');
                    }
                    text.push_str(name);
                }
                Segment::Position(position) => {
                    text.push('.');
                    text.push_str(&position.to_string());
                }
            }
            ends.push((at, text.len()));
        }
        text.clone()
    }

    fn print(&self, text: &Text) -> String {
        match text {
            Text::Authored(text, place) => self.formats.formulas.print(*text, &self.path(*place)),
            Text::Name(name) => name.clone(),
        }
    }
}

/// The text of a step.
#[derive(Clone)]
pub(super) enum Text {
    /// Source text, as read from the instance at a place.
    Authored(Authored, usize),
    Name(String),
}

/// An instance, as a path below a place.
#[derive(Clone)]
pub(super) struct Owner {
    place: usize,
    parts: Vec<Segment>,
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
    /// Indices of key fields actually read for each one-based row path.
    pub fn row_keys(&self) -> BTreeMap<String, &[usize]> {
        self.keys
            .iter()
            .map(|(&row, keys)| (self.shared.path(row), keys.as_slice()))
            .collect()
    }
}

impl Serialize for ExplanationGraph {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut s = serializer.serialize_struct("ExplanationGraph", 3)?;
        s.serialize_field("row_keys", &self.row_keys())?;
        s.serialize_field("body", &self.body)?;
        s.serialize_field("steps", &self.steps)?;
        s.end()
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

/// The steps to keep when the last one is explained through a number of levels, and whether the
/// explanation stops at the step. A rule starts the next level, provided that `leads_back`: the
/// caller can explain it from its path.
fn cut(
    steps: &[Explanation],
    rules: &[bool],
    levels: usize,
    mut leads_back: impl FnMut(&Explanation, usize) -> bool,
) -> Vec<Option<bool>> {
    let mut kept = vec![None; steps.len()];
    let mut starts = vec![None; steps.len()];
    let mut pending = VecDeque::from_iter(steps.len().checked_sub(1).map(|root| (root, 0)));
    // The steps of the current level come before those of the next.
    while let Some((id, level)) = pending.pop_front() {
        if kept[id].is_some() {
            continue;
        }
        kept[id] = Some(level == levels);
        if level == levels {
            continue;
        }
        for &read in &steps[id].reads {
            let starts = *starts[read].get_or_insert_with(|| {
                let step = &steps[read];
                rules[read] && !step.reads.is_empty() && leads_back(step, read)
            });
            if starts {
                pending.push_back((read, level + 1));
            } else {
                pending.push_front((read, level));
            }
        }
    }
    kept
}

/// Drop the steps that are not kept and renumber the reads of the others.
fn keep(steps: &mut Vec<Explanation>, kept: &[Option<bool>]) {
    let mut position = 0;
    let positions: Vec<_> = kept
        .iter()
        .map(|kept| {
            let at = position;
            position += usize::from(kept.is_some());
            at
        })
        .collect();
    let mut kept = kept.iter();
    steps.retain_mut(|step| {
        let Some(stops) = *kept.next().expect("BUG: one decision for each step") else {
            return false;
        };
        step.more = stops;
        if stops {
            step.reads.clear();
        }
        for read in &mut step.reads {
            *read = positions[*read];
        }
        true
    });
}

/// An instance of the trace.
struct Traced<'a> {
    place: usize,
    /// The place that the steps show. The steps of a calendar show the instance that uses it.
    shown: usize,
    calendar: Option<(&'a crate::runtime::Identity, &'a str)>,
    /// Its node in the supplied styles.
    styles: Option<usize>,
    /// The first name of its path was generated.
    generated: bool,
}

/// The instances of a trace, each from the instance above it.
fn trace_places<'a>(
    instances: Vec<crate::runtime::TraceInstance>,
    formats: &'a AnswerFormats,
    places: &mut Places,
) -> Vec<Traced<'a>> {
    let mut traced: Vec<Traced> = Vec::with_capacity(instances.len());
    for crate::runtime::TraceInstance { above, parts } in instances {
        let above = above.map(|index| &traced[index]);
        let start = above.map_or(0, |above| above.place);
        let styles = above.map_or(Some(data::InputStyles::ROOT), |above| above.styles);
        let styles = styles.and_then(|node| formats.supplied.follow(node, &parts));
        let mut calendar = above.and_then(|above| above.calendar);
        let mut shown = above
            .filter(|_| calendar.is_some())
            .map(|above| above.shown);
        let found = match calendar {
            None => formats.execution.sources().calendar_caller(&parts),
            Some(_) => None,
        };
        let generated = match above.filter(|above| above.place != 0) {
            Some(above) => above.generated,
            None => {
                matches!(parts.first(), Some(Segment::Member(name) | Segment::Application(name)) if name.starts_with('#'))
            }
        };
        let mut place = start;
        for (index, part) in parts.into_iter().enumerate() {
            if let Some((_, identity, subject)) = found.filter(|&(prefix, ..)| prefix == index) {
                shown = Some(place);
                calendar = Some((identity, subject));
            }
            place = places.add(place, part);
        }
        traced.push(Traced {
            place,
            shown: shown.unwrap_or(place),
            calendar,
            styles,
            generated,
        });
    }
    traced
}

impl Outcome {
    /// Explain this result, through a number of levels or entirely.
    pub(super) fn build_explanation(&self, levels: Option<usize>) -> ExplanationGraph {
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
        let mut results = Vec::with_capacity(trace.len());
        let mut rules = Vec::with_capacity(trace.len());
        let mut places = Places::default();
        let instances = trace_places(trace.instances, formats, &mut places);
        let shared = Rc::new(Shared {
            state: self.0.state.clone(),
            formats: formats.clone(),
            places,
            printed: RefCell::default(),
        });
        for t in trace.steps {
            let &Traced {
                place: at,
                shown: instance,
                calendar,
                styles,
                generated,
            } = &instances[t.instance];
            let place = t.step.place;
            // The private fallback and its read forward the authored expression
            // to the field. They do not add steps to its explanation.
            if matches!(t.node, Node::Given(label, _) | Node::Name(label)
                if formats.execution.sources().definitions[t.definition].members[label].name.starts_with("#written"))
            {
                let read = match t.step.reads.as_slice() {
                    [] => None,
                    [p] => indices[&(p.frame, p.expr)],
                    _ => unreachable!("BUG: a fallback reads at most one value"),
                };
                indices.insert((place.frame, place.expr), read);
                continue;
            }
            results.push(place);
            let index = steps.len();
            indices.insert((place.frame, place.expr), Some(index));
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
                .filter_map(|p| indices[&(p.frame, p.expr)])
                .collect();
            let op = operation(t.node);
            let identity = calendar.map_or(t.identity, |(identity, _)| identity);
            let internal =
                calendar.is_some() || generated || (declared.is_some() && member.is_none());
            let source = owner.and_then(|(d, l)| {
                t.origins
                    .iter()
                    .find_map(|o| formats.formulas.expression(d, l, o.span))
                    .map(|text| Text::Authored(text, instance))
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
                    let body = formats.formulas.body(d, l)?;
                    Some(Text::Authored(body, instance))
                }
            });
            let expression = source
                .or_else(|| formula.clone())
                .unwrap_or_else(|| Text::Name(member.clone().unwrap_or_else(|| op.to_owned())));
            rules.push(
                member.is_some() && public.is_some_and(|(d, l)| formats.formulas.is_rule(d, l)),
            );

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
            let supplied = styles
                .zip(input)
                .and_then(|(at, input)| Some((formats.supplied.get(at, input)?, input)));
            let input = input.filter(|_| supplied.is_none());
            declarations.push((public, input, place.frame));
            let style = supplied
                .map(|(s, _)| &s.style)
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
                shared: shared.clone(),
                result: t.step.outcome,
                book: identity.book.clone(),
                spec: identity.name.clone(),
                effective_from: identity.effective_from,
                instance,
                owner: match supplied {
                    Some((s, input)) if !s.owned_by(input) => {
                        let (up, parts) = s.owner_from(input);
                        let place = up.map_or(0, |steps| shared.places.up(at, steps));
                        Owner { place, parts }
                    }
                    _ => Owner {
                        place: at,
                        parts: Vec::new(),
                    },
                },
                positions: t.positions,
                origins: t
                    .origins
                    .into_iter()
                    .map(|o| {
                        (
                            calendar
                                .map(|(_, subject)| subject)
                                .or_else(|| authored_name(o.declaration))
                                .unwrap_or(&identity.name)
                                .to_owned(),
                            o.span.clone(),
                        )
                    })
                    .collect(),
                reads,
                more: false,
                formatted: OnceCell::new(),
                violations: Rc::default(),
            });
        }
        if let Some(levels) = levels {
            let kept = cut(&steps, &rules, levels, |step, id| {
                formats
                    .place(&mut answer, &step.path())
                    .is_some_and(|place| {
                        (place.frame, place.expr) == (results[id].frame, results[id].expr)
                    })
            });
            keep(&mut steps, &kept);
            let mut kept = kept.iter();
            declarations.retain(|_| kept.next().is_some_and(Option::is_some));
        }
        let mut decoded: BTreeMap<usize, Rc<[Violation]>> = BTreeMap::new();
        for (i, (key, input, frame)) in declarations.into_iter().enumerate() {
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
                        &step.owner_path(),
                        l,
                        step.temporal,
                        step.style.as_deref(),
                        None,
                    ) {
                        step.style = Some(style.into());
                    }
                }
            }
            let mut read = input.and_then(|input| input.split_last());
            if step.temporal == Temporal::Plain {
                let mut passed = || {
                    let (Segment::Member(field), row) = read? else {
                        return None;
                    };
                    let reader = cells::frame_instance(answer.heap(), frame);
                    let instance = on_demand(answer.instance_below(reader, row))?;
                    formats.passed_unit(&answer, instance, field)
                };
                if key.is_some_and(|key| formats.branches.contains_key(&key)) || passed().is_some()
                {
                    let owner = step.owner_path();
                    let input = input.map(AsRef::as_ref);
                    let style = step.style.clone();
                    let unit = formats.preferred(&mut answer, &owner, key, input, style.as_ref());
                    if let Some((parts, style)) = unit {
                        step.style = Some(style.clone());
                        step.owner = Owner { place: 0, parts };
                        read = None;
                    }
                }
            }
            if let Some((Segment::Member(field), row)) = read {
                // Only a field of a row has the unit of that row.
                if matches!(row.last().or(step.owner_end()), Some(Segment::Position(_))) {
                    let reader = cells::frame_instance(answer.heap(), frame);
                    let unit = on_demand(answer.instance_below(reader, row))
                        .and_then(|row| formats.row_style(&answer, row, field));
                    if let Some((style, written)) = unit {
                        step.written_amount = written;
                        step.owner.parts.extend_from_slice(row);
                        step.style = Some(style.clone());
                    }
                }
            }
            if step.style.is_none() && matches!(step.op.as_str(), "name" | "project" | "binder") {
                if let Some(&read) = step.reads.last() {
                    let target = &prior[read];
                    step.style.clone_from(&target.style);
                    step.owner.clone_from(&target.owner);
                    step.temporal = target.temporal;
                }
            }
            if let CoreOutcome::Violation(id) = step.result {
                step.violations = decoded
                    .entry(id)
                    .or_insert_with(|| self.decode_violations(&answer, step.result).into())
                    .clone();
            }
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
        let body = steps
            .last()
            .map_or_else(String::new, |s| s.body().unwrap_or_else(|| s.expression()));
        let mut row_keys = BTreeMap::<usize, Vec<usize>>::new();
        let mut keys = std::collections::BTreeSet::new();
        for step in &steps {
            if step.op == "unique" {
                for &id in step.reads.iter().skip(1) {
                    let field = &steps[id];
                    if field.member.is_some() && field.instance != 0 && keys.insert(id) {
                        row_keys.entry(field.instance).or_default().push(id);
                    }
                }
            }
        }
        ExplanationGraph {
            body,
            steps,
            keys: row_keys,
            shared,
        }
    }
}

impl Explanation {
    /// The member's selected formula, or the condition that prevented selection.
    pub fn body(&self) -> Option<String> {
        Some(self.shared.print(self.body.as_ref()?))
    }

    /// The source text of this step, with its references as read from its instance.
    pub fn expression(&self) -> String {
        self.shared.print(&self.expression)
    }

    /// The caller path of the instance that this step belongs to. The root has none.
    pub fn instance(&self) -> String {
        self.shared.path(self.instance)
    }

    pub fn path(&self) -> String {
        let instance = self.instance();
        match &self.member {
            Some(m) if !instance.is_empty() => format!("{instance}.{m}"),
            Some(m) => m.clone(),
            None => instance,
        }
    }

    /// The last segment of the path of the owner.
    pub(super) fn owner_end(&self) -> Option<&Segment> {
        let places = &self.shared.places;
        self.owner
            .parts
            .last()
            .or_else(|| Some(&places.parts.get(self.owner.place.checked_sub(1)?)?.1))
    }

    pub(super) fn owner_path(&self) -> Vec<Segment> {
        let mut path = self.shared.places.path(self.owner.place);
        path.extend_from_slice(&self.owner.parts);
        path
    }

    pub fn format(&self) -> Option<&str> {
        self.formatted
            .get_or_init(|| {
                let value = self.value()?;
                // Most texts do not depend on the instance.
                let owner = match self.style.as_deref() {
                    Some(style) if style.reads_instance() => self.owner_path(),
                    _ => Vec::new(),
                };
                format::step_text(
                    &self.shared.formats,
                    &mut self.shared.state.borrow_mut(),
                    &owner,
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
        let mut s = serializer.serialize_struct("Explanation", 17 + usize::from(self.more))?;
        s.serialize_field("pipeline", &self.pipeline)?;
        s.serialize_field("body", &self.body())?;
        s.serialize_field("path", &self.path())?;
        s.serialize_field("synthetic", &self.synthetic)?;
        s.serialize_field("member", &self.member)?;
        s.serialize_field("op", &self.op)?;
        s.serialize_field("expression", &self.expression())?;
        s.serialize_field("value", &self.value())?;
        s.serialize_field("formatted", &self.format())?;
        s.serialize_field("violations", self.violations())?;
        s.serialize_field("book", &self.book)?;
        s.serialize_field("spec", &self.spec)?;
        s.serialize_field("effective_from", &self.effective_from)?;
        s.serialize_field("instance", &self.instance())?;
        s.serialize_field("positions", &self.positions)?;
        s.serialize_field("origins", &self.origins)?;
        s.serialize_field("reads", &self.reads)?;
        if self.more {
            s.serialize_field("more", &true)?;
        }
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

#[cfg(test)]
mod tests {
    use crate::{data, Engine, InputValue};

    const PART: &str = "spec part
data components: part list
data own_cost: number
rule unit_cost: own_cost + (components -> sum components.unit_cost)
";

    #[test]
    fn a_deep_explanation_stores_each_path_step_once() {
        let mut engine = Engine::new();
        engine.load(PART).unwrap();
        let plan = engine.plan("part").unwrap();
        let depth = 300;
        // The innermost part has no cost, so every part reports the same violation.
        let mut part = data! {};
        for _ in 0..depth {
            part = data! {"own_cost": 1, "components": InputValue::Rows(vec![part])};
        }
        let answer = plan.evaluate("2026", "2026", part).unwrap();
        let graph = answer["unit_cost"].explain();
        assert_eq!(graph.shared.places.parts.len(), 2 * depth);
        assert!(graph.iter().all(|step| step.owner.parts.is_empty()));
        let innermost = format!("{}own_cost", "components.1.".repeat(depth));
        assert!(graph.iter().any(|step| step.path() == innermost));
        let violations: std::collections::BTreeSet<_> = graph
            .iter()
            .filter(|step| !step.violations().is_empty())
            .map(|step| step.violations().as_ptr())
            .collect();
        assert_eq!(violations.len(), 1);
    }
}
