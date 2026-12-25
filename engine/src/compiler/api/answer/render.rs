use super::{CoreOutcome, Explanation, ExplanationGraph, Requirement, Value};
use crate::runtime::{Segment, Temporal};
use std::{collections::BTreeSet, fmt};

impl ExplanationGraph {
    /// Conditions establishing the selected branch, in presentation order.
    pub fn conditions(&self) -> Vec<(String, bool)> {
        let Some(root) = self
            .root()
            .filter(|root| root.op == "choose" && !root.synthetic)
        else {
            return Vec::new();
        };
        let mut guards = super::explain::choice_reads(self, root);
        if guards.pop().is_none() {
            return Vec::new();
        }
        self.order_guards(&mut guards);
        guards
            .into_iter()
            .filter_map(|id| {
                let step = &self[id];
                let Value::Boolean(value) = step.value()? else {
                    return None;
                };
                let (condition, inverted) = self.condition_text(step);
                Some((condition, value != inverted))
            })
            .collect()
    }

    fn order_guards(&self, guards: &mut [usize]) -> usize {
        let failed = guards
            .iter()
            .take_while(|&&id| matches!(self[id].value(), Some(Value::Boolean(false))))
            .count();
        guards[..failed].reverse();
        failed
    }

    fn condition_text(&self, step: &Explanation) -> (String, bool) {
        // A failed "is not" proves equality. Both lowered operators
        // have the same source span, so use the compared operands.
        if let ("not", &[id], Some(Value::Boolean(false))) =
            (step.op.as_str(), step.reads.as_slice(), step.value())
        {
            let predicate = &self[id];
            if let ("is", &[left, right]) = (predicate.op.as_str(), predicate.reads.as_slice()) {
                return (
                    format!(
                        "{} is {}",
                        self[left].expression(),
                        self[right].expression()
                    ),
                    true,
                );
            }
        }
        let inverse = match step.op.as_str() {
            "lt" => Some(">="),
            "le" => Some(">"),
            "gt" => Some("<="),
            "ge" => Some("<"),
            "is" => Some("is not"),
            _ => None,
        };
        if let (Some(op), &[left, right], Some(Value::Boolean(false))) =
            (inverse, step.reads.as_slice(), step.value())
        {
            (
                format!(
                    "{} {op} {}",
                    self[left].expression(),
                    self[right].expression()
                ),
                true,
            )
        } else if matches!(step.op.as_str(), "and" | "or" | "member")
            && matches!(step.value(), Some(Value::Boolean(false)))
        {
            (format!("{} is false", step.expression()), true)
        } else {
            (step.expression(), false)
        }
    }
}

impl fmt::Display for super::Violation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(message) = &self.message {
            f.write_str(message)?;
        } else {
            match self.requirement {
                Requirement::Present => {
                    if let Some([list @ .., Segment::Position(position), Segment::Member(field)]) =
                        super::segments(&self.path).as_deref()
                    {
                        write!(f, "Required field '{field}' was not provided on row {position} of list '{}'.", super::path_string(list))?
                    } else {
                        write!(f, "Required data '{}' was not provided.", self.path)?
                    }
                }
                Requirement::DivisorNotZero => f.write_str("Division by zero is not allowed.")?,
                Requirement::Shape => {
                    write!(f, "The input for '{}' has the wrong shape.", self.path)?
                }
                Requirement::StepPositive => f.write_str("The step must be positive.")?,
                Requirement::InsideDomain => {
                    f.write_str("The input is outside the domain of this operation.")?
                }
                Requirement::WithinExactLimit => {
                    f.write_str("The result exceeds the exact arithmetic limit.")?
                }
                Requirement::PrecisionEnough => {
                    f.write_str("The operation requires more precision.")?
                }
                Requirement::ScalePositive => f.write_str("The scale must be positive.")?,
                Requirement::ListNotEmpty => {
                    f.write_str("The list must contain at least one item.")?
                }
                Requirement::CountWhole => f.write_str("The count must be a whole number.")?,
                Requirement::Match => f.write_str("No matching item was found.")?,
                Requirement::KeyContainsValue => {
                    f.write_str("The key does not identify a value.")?
                }
                Requirement::KeysDistinct => f.write_str("List keys must be distinct.")?,
                Requirement::Stated => {
                    write!(f, "The requirement for '{}' was not met.", self.path)?
                }
                Requirement::Length
                | Requirement::Options
                | Requirement::EmptyAverage
                | Requirement::Lower
                | Requirement::Upper
                | Requirement::Minimum
                | Requirement::Maximum
                | Requirement::Above
                | Requirement::Below
                | Requirement::LowerExclusive
                | Requirement::UpperExclusive => {
                    unreachable!("BUG: a bound or empty average has a message")
                }
            }
        }
        Ok(())
    }
}

fn result(f: &mut fmt::Formatter<'_>, step: &Explanation) -> fmt::Result {
    if let Some(value) = step.format() {
        return write!(f, ": {value}");
    }
    if !step.violations().is_empty() {
        for (index, source) in step.violations().iter().enumerate() {
            f.write_str(if index == 0 { ": " } else { ", " })?;
            write!(f, "{source}")?;
        }
        return Ok(());
    }
    match step.value().expect("BUG: non-violating step has a value") {
        Value::List { len } => write!(f, ": list ({len})"),
        Value::Keyed { len } => write!(f, ": keyed list ({len})"),
        Value::Instance => f.write_str(": instance"),
        Value::Amount(..) | Value::Range(..) => f.write_str(": display unit unavailable"),
        _ => unreachable!("BUG: a plain scalar always has display text"),
    }
}

// Bound indentation so a long chain has linear output size. Beyond this
// depth the explicit level keeps parent and sibling relationships visible.
fn branch(f: &mut fmt::Formatter<'_>, path: &[bool], last: bool) -> fmt::Result {
    writeln!(f)?;
    const LIMIT: usize = 24;
    if path.len() > LIMIT {
        write!(f, "[{}] ", path.len() + 1)?;
    } else {
        for &end in path {
            f.write_str(if end { "   " } else { "│  " })?;
        }
    }
    f.write_str(if last { "└─ " } else { "├─ " })
}

enum Line {
    Step(usize, Option<usize>),
    Text(String),
}

struct Row {
    /// The place of the row.
    instance: usize,
    key: String,
    value: String,
}

// Explanations are topologically ordered. Mark dependencies once, so a
// constant subtree stays in the formula without being printed a second time.
struct Tree<'a> {
    graph: &'a ExplanationGraph,
    visible: Vec<bool>,
    uses: Vec<usize>,
    /// The places of the instances that the explanation shows.
    instances: BTreeSet<usize>,
}

impl<'a> Tree<'a> {
    fn new(graph: &'a ExplanationGraph) -> Self {
        let mut visible = Vec::with_capacity(graph.len());
        let mut uses = vec![0; graph.len()];
        let mut instances = BTreeSet::new();
        for step in graph {
            instances.insert(step.instance);
            for &read in &step.reads {
                uses[read] += 1;
            }
            visible.push(
                step.member.is_some()
                    || !step.violations().is_empty()
                    || (!matches!(step.op.as_str(), "unit" | "size_of")
                        && step.reads.iter().any(|&id| visible[id])),
            );
        }
        Self {
            graph,
            visible,
            uses,
            instances,
        }
    }

    // Follow the reference used to supply a row field. The binding is
    // authoritative even when several rules have the same value.
    fn binding(&self, field: &Explanation) -> Option<(usize, usize)> {
        let Some(Segment::Position(position)) = field.owner_end() else {
            return None;
        };
        let ("given", &[id]) = (field.op.as_str(), field.reads.as_slice()) else {
            return None;
        };
        let source = &self.graph[id];
        let target = match (source.op.as_str(), source.reads.as_slice()) {
            ("name", &[target]) | ("project", &[_, target]) => target,
            _ => return None,
        };
        Some((*position, target))
    }

    // Only collapse direct scalar fields. Rule-valued fields and compound
    // predicates keep their ordinary children and sharing.
    fn row_value(&self, mut read: usize) -> Option<&'a Explanation> {
        let operand = &self.graph[read];
        if let ("binder", &[projection]) = (operand.op.as_str(), operand.reads.as_slice()) {
            read = projection;
        } else if matches!(operand.op.as_str(), "lt" | "le" | "gt" | "ge" | "is") {
            let &[left, right] = operand.reads.as_slice() else {
                return None;
            };
            if self.visible[right] {
                return None;
            }
            read = left;
        }
        let projection = &self.graph[read];
        let ("project", &[row, id]) = (projection.op.as_str(), projection.reads.as_slice()) else {
            return None;
        };
        let mut field = &self.graph[id];
        if self.graph[row].op != "binder" {
            return None;
        }
        if field.written_amount {
            while let ("name", &[source]) = (field.op.as_str(), field.reads.as_slice()) {
                field = &self.graph[source];
            }
            return Some(field);
        }
        (field.op == "given" && field.reads.iter().all(|&id| !self.visible[id])).then_some(field)
    }

    fn key_text(&self, ids: &[usize]) -> Option<String> {
        let mut parts = Vec::with_capacity(ids.len());
        for &id in ids {
            let key = &self.graph[id];
            parts.push(format!("{}: {}", key.member.as_ref()?, key.format()?));
        }
        Some(parts.join(", "))
    }

    // Only name a predicate's row from a projection on its own binder.
    // Key checks already read these values, including for rejected rows.
    fn predicate_key(&self, step: &Explanation) -> Option<String> {
        let mut instance = None;
        for &read in &step.reads {
            let projection = &self.graph[read];
            let ("project", &[row, id]) = (projection.op.as_str(), projection.reads.as_slice())
            else {
                continue;
            };
            let binder = &self.graph[row];
            if binder.op != "binder" || binder.positions != step.positions {
                continue;
            }
            let owner = self.graph[id].instance;
            if instance.is_some_and(|prior| prior != owner) {
                return None;
            }
            instance = Some(owner);
        }
        self.key_text(self.graph.keys.get(&instance?)?)
    }

    fn keyed_field(&self, field: &'a Explanation) -> Option<Row> {
        let ids = self.graph.keys.get(&field.instance)?;
        if ids.iter().any(|&id| self.graph[id].member == field.member) {
            return None;
        }
        Some(Row {
            instance: field.instance,
            key: format!("{},", self.key_text(ids)?),
            value: format!("{}: {}", field.member.as_ref()?, field.format()?),
        })
    }

    fn lookup(&self, step: &Explanation) -> Option<(&Explanation, &Explanation, Row)> {
        let ("project", &[receiver, field]) = (step.op.as_str(), step.reads.as_slice()) else {
            return None;
        };
        let lookup = &self.graph[receiver];
        let field = &self.graph[field];
        let ("lookup", &[_, key]) = (lookup.op.as_str(), lookup.reads.as_slice()) else {
            return None;
        };
        let key = &self.graph[key];
        let ("name", &[id]) = (key.op.as_str(), key.reads.as_slice()) else {
            return None;
        };
        let input = &self.graph[id];
        if input.op != "given"
            || field.op != "given"
            || field.reads.iter().any(|&id| self.visible[id])
        {
            return None;
        }
        Some((lookup, input, self.keyed_field(field)?))
    }

    // A checked operation (including avg and calendar arithmetic) lowers
    // to several steps at a single syntax site. A source-level unless has
    // separate sites for its conditions and results.
    fn checked_expression(&self, step: &Explanation) -> bool {
        step.op == "choose"
            && !step.synthetic
            && !step.reads.is_empty()
            && step.origins.first().is_some_and(|origin| {
                step.reads.iter().all(|&id| {
                    let child = &self.graph[id];
                    !child.origins.is_empty() && child.origins.iter().all(|item| item == origin)
                })
            })
    }

    fn rows(&self, step: &Explanation) -> Option<Vec<Row>> {
        let step = if self.checked_expression(step) {
            // Average divides the total by a count on the same input.
            let value = &self.graph[*step.reads.last()?];
            let ("div", &[total, count]) = (value.op.as_str(), value.reads.as_slice()) else {
                return None;
            };
            if self.graph[count].op != "sum" || self.graph[total].op != "sum" {
                return None;
            }
            &self.graph[total]
        } else if matches!(step.op.as_str(), "first" | "last") {
            let sorted = &self.graph[*step.reads.first()?];
            if sorted.op != "sort" || sorted.member.is_some() {
                return None;
            }
            sorted
        } else {
            step
        };
        if !matches!(
            step.op.as_str(),
            "sum" | "product" | "any" | "all" | "filter" | "sort"
        ) {
            return None;
        }
        let (&list, reads) = step.reads.split_first()?;
        let source = &self.graph[list];
        if reads.is_empty() || !step.violations().is_empty() {
            return None;
        }
        let original_len = match source.op.as_str() {
            "append" => {
                let initial = &self.graph[*source.reads.first()?];
                let Value::List { len } = initial.value()? else {
                    return None;
                };
                len
            }
            "name" | "map" => reads.len(),
            _ => return None,
        };
        let mut rows = Vec::new();
        for (index, &read) in reads.iter().enumerate() {
            let field = self.row_value(read)?;
            if step.op == "filter"
                && !matches!(self.graph[read].value(), Some(Value::Boolean(true)))
            {
                continue;
            }
            if self.graph.keys.contains_key(&field.instance) {
                rows.push(self.keyed_field(field)?);
            } else {
                let mut value = format!("{}: {}", field.member.as_ref()?, field.format()?);
                if reads.len() > 1 {
                    let prefix = if index < original_len {
                        ""
                    } else {
                        "appended "
                    };
                    value = format!("{prefix}{}. {value}", index + 1);
                }
                rows.push(Row {
                    instance: field.instance,
                    key: String::new(),
                    value,
                });
            }
        }
        (!rows.is_empty()).then_some(rows)
    }

    // A date span reads both endpoints of one range. The trace already
    // contains their order and the exact difference in seconds.
    fn date_span(&self, step: &Explanation) -> Option<(Vec<usize>, String)> {
        let ("conversion", &[difference]) = (step.op.as_str(), step.reads.as_slice()) else {
            return None;
        };
        let difference = &self.graph[difference];
        let &[upper, lower] = difference.reads.as_slice() else {
            return None;
        };
        let &[id] = self.graph[upper].reads.as_slice() else {
            return None;
        };
        let range = &self.graph[id];
        if self.graph[lower].reads != [id] {
            return None;
        }
        let (last, start) = if range.op == "range" {
            let &[first, second] = range.reads.as_slice() else {
                return None;
            };
            let a = &self.graph[first];
            let b = &self.graph[second];
            let (CoreOutcome::Val(hi), CoreOutcome::Val(first_id), CoreOutcome::Val(second_id)) =
                (self.graph[upper].result, a.result, b.result)
            else {
                return None;
            };
            if hi == first_id {
                (a, b)
            } else {
                assert_eq!(
                    hi, second_id,
                    "BUG: upper endpoint must be one of the dates"
                );
                (b, a)
            }
        } else {
            // A supplied range has one read. Its two projections already hold the
            // ordered endpoints, including for a range reached through an alias.
            (&self.graph[upper], &self.graph[lower])
        };
        if last.temporal != Temporal::Date || start.temporal != Temporal::Date {
            return None;
        }
        let Value::Amount(x, _) = difference.value()? else {
            return None;
        };
        let seconds = crate::compiler::api::decimal::render(
            x.is_negative(),
            &x.numerator(),
            &x.denominator(),
        );
        Some((
            self.children(range),
            format!(
                "{} − {} = {seconds} second",
                last.format()?,
                start.format()?
            ),
        ))
    }

    fn heading(
        &self,
        f: &mut fmt::Formatter<'_>,
        step: &Explanation,
        path: &[bool],
        rows: Option<&[Row]>,
    ) -> fmt::Result {
        if step.member.is_some() {
            f.write_str(&step.path())?;
            if let ("filter", Some(rows)) = (step.op.as_str(), rows) {
                for (i, row) in rows.iter().enumerate() {
                    f.write_str(if i == 0 { ": " } else { ", " })?;
                    f.write_str(&self.graph.shared.path(row.instance))?;
                }
            } else if let (Some(row), Some(Value::List { len: 1 })) =
                // Only an authored singleton names its written row. A
                // one-row request is still a list supplied by the caller.
                (self.written_row(step), step.value())
            {
                write!(f, ": {}", self.graph.shared.path(row))?;
            } else {
                result(f, step)?;
            }
            if step.more {
                f.write_str(" (more)")?;
            }
        } else if step.op == "violate" && step.expression().starts_with("veto ") {
            f.write_str("veto")?;
            branch(f, path, true)?;
            f.write_str(&step.expression())?;
        } else {
            f.write_str(&self.graph.condition_text(step).0)?;
        }
        Ok(())
    }

    /// The shown instance of the first row of a list that its source writes.
    fn written_row(&self, step: &Explanation) -> Option<usize> {
        if step.op != "list"
            && !(step.op == "given" && step.reads.iter().any(|&id| self.graph[id].op == "list"))
        {
            return None;
        }
        let places = &self.graph.shared.places;
        places
            .first_row(step.instance, step.member.as_ref()?)
            .filter(|row| self.instances.contains(row))
    }

    fn children_of_equality_are_redundant(&self, step: &Explanation) -> bool {
        let ("is", None, &[left, right]) = (step.op.as_str(), &step.member, step.reads.as_slice())
        else {
            return false;
        };
        let lhs = &self.graph[left];
        lhs.op == "name"
            && self.graph[right].op == "text"
            && matches!(step.value(), Some(Value::Boolean(true)))
            && lhs
                .reads
                .iter()
                .all(|&id| self.graph[id].op == "given" || self.graph[id].synthetic)
    }

    fn projection(&self, step: &Explanation) -> Option<usize> {
        match (step.op.as_str(), step.reads.as_slice()) {
            ("project", &[receiver, target])
                if matches!(
                    self.graph[receiver].op.as_str(),
                    "name" | "binder" | "self_instance"
                ) =>
            {
                Some(target)
            }
            _ => None,
        }
    }

    fn children(&self, parent: &Explanation) -> Vec<usize> {
        if let Some(target) = self.projection(parent) {
            return vec![target];
        }
        if parent.member.is_some() && parent.synthetic && parent.op == "choose" {
            // Generated checks have the public member's outcome. Their
            // validation predicates are available in the underlying trace.
            return Vec::new();
        }
        if self.children_of_equality_are_redundant(parent) {
            return Vec::new();
        }
        let checked = self.checked_expression(parent);
        let mut pending = if checked {
            let &selected = parent
                .reads
                .last()
                .expect("BUG: checked operation reads a result");
            self.graph[selected].reads.clone()
        } else if parent.op == "choose" && !parent.synthetic {
            super::explain::choice_reads(self.graph, parent)
        } else {
            parent.reads.clone()
        };
        let mut internal = BTreeSet::new();
        let held_and = parent.op == "and"
            && parent.member.is_none()
            && matches!(parent.value(), Some(Value::Boolean(true)));
        let mut fallback = false;
        if !checked && parent.op == "choose" {
            // Present rejected conditions in source order, then the
            // deciding condition and its selected value.
            if let Some((_, guards)) = pending.split_last_mut() {
                let failed = self.graph.order_guards(guards);
                fallback = failed == guards.len();
                // Matching a text literal identifies the value and already
                // excludes other literals tested against the same input.
                if let Some(&winner) = guards.get(failed) {
                    let matched = &self.graph[winner];
                    if self.children_of_equality_are_redundant(matched) {
                        let body = pending.pop().expect("BUG: matched guard has a body");
                        pending.retain(|&id| {
                            let test = &self.graph[id];
                            !(test.op == "is"
                                && test.reads.first() == matched.reads.first()
                                && test
                                    .reads
                                    .get(1)
                                    .is_some_and(|&id| self.graph[id].op == "text")
                                && matches!(test.value(), Some(Value::Boolean(false))))
                        });
                        pending.push(body);
                    }
                }
            }
        }
        let mut children = Vec::new();
        while let Some(id) = pending.pop() {
            if !self.visible[id] {
                continue;
            }
            let child = &self.graph[id];
            // The raw trace retains a masked violation. A decisive boolean
            // result does not rely on that missing or invalid input.
            if matches!(parent.op.as_str(), "and" | "or")
                && parent.violations().is_empty()
                && !child.violations().is_empty()
            {
                continue;
            }
            if parent.op == "given" && child.op == "apply" {
                continue;
            }
            if child.synthetic && child.internal {
                if internal.insert(id) {
                    pending.extend_from_slice(&child.reads);
                }
                continue;
            }
            if child.member.is_none() {
                if let Some(target) = self.projection(child) {
                    children.push(target);
                    continue;
                }
                if let ("name", &[target]) = (child.op.as_str(), child.reads.as_slice()) {
                    children.push(target);
                    continue;
                }
                // Shared subexpressions keep their own node. Inlining only
                // single-use nodes keeps even diamond-shaped graphs linear.
                let associative =
                    matches!(child.op.as_str(), "add" | "mul") && child.op == parent.op;
                if held_and && child.op == "is" && self.children_of_equality_are_redundant(child) {
                    continue;
                }
                let comparison = held_and
                    && (matches!(child.op.as_str(), "lt" | "le" | "gt" | "ge" | "is")
                        || (child.op == "not"
                            && child.reads.iter().any(|&id| self.graph[id].op == "is")));
                let missed_choice = fallback
                    && child.op == "is"
                    && matches!(child.value(), Some(Value::Boolean(false)));
                if self.uses[id] == 1
                    && (associative
                        || (parent.op == "conversion"
                            && matches!(child.op.as_str(), "mul" | "div" | "add" | "sub"))
                        || comparison
                        || missed_choice
                        || (parent.op != "choose" && child.expression() == parent.expression()))
                {
                    pending.extend_from_slice(&child.reads);
                    continue;
                }
            }
            children.push(id);
        }
        if held_and || fallback {
            let mut shown = BTreeSet::new();
            children.retain(|&id| shown.insert(id));
        }
        children
    }
}

impl fmt::Display for ExplanationGraph {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(root) = self.len().checked_sub(1) else {
            return f.write_str(self.body());
        };
        let tree = Tree::new(self);
        let mut expanded = vec![false; self.len()];
        let mut path = Vec::new();
        let mut pending = vec![(Line::Step(root, None), 0usize, true)];
        while let Some((line, depth, last)) = pending.pop() {
            path.truncate(depth.saturating_sub(1));
            if depth > 0 {
                branch(f, &path, last)?;
                path.push(last);
            }
            let (id, row) = match line {
                Line::Step(id, row) => (id, row),
                Line::Text(note) => {
                    f.write_str(&note)?;
                    continue;
                }
            };
            let id = if let Some((position, target)) = tree.binding(&self[id]) {
                write!(f, "{position}. ")?;
                target
            } else {
                if let Some(position) = row {
                    write!(f, "{position}. ")?;
                    if let Some(key) = tree.predicate_key(&self[id]) {
                        write!(f, "{key}, ")?;
                    }
                }
                id
            };
            let step = &self[id];
            let rows = if expanded[id] { None } else { tree.rows(step) };
            tree.heading(f, step, &path, rows.as_deref())?;
            if expanded[id] {
                if step.op != "given" && !step.synthetic {
                    f.write_str(" (see above)")?;
                }
                continue;
            }
            expanded[id] = true;
            let mut indent = depth + 1;
            if step.member.is_some()
                && !step.reads.is_empty()
                && tree.projection(step).is_none()
                && (tree.checked_expression(step)
                    || !matches!(step.op.as_str(), "choose" | "given" | "name"))
            {
                branch(f, &path, true)?;
                f.write_str(&step.body().unwrap_or_else(|| step.expression()))?;
                path.push(true);
                indent += 1;
            }
            if let Some((lookup, input, row)) = tree.lookup(step) {
                branch(f, &path, true)?;
                f.write_str(&lookup.expression())?;
                path.push(true);
                branch(f, &path, false)?;
                f.write_str(&input.path())?;
                result(f, input)?;
                branch(f, &path, true)?;
                write!(f, "{} {}", row.key, row.value)?;
                continue;
            }
            if let Some(rows) = rows {
                let width = rows
                    .iter()
                    .map(|row| row.key.chars().count())
                    .max()
                    .expect("BUG: compact list rows are nonempty");
                for (i, row) in rows.iter().enumerate() {
                    branch(f, &path, i + 1 == rows.len())?;
                    if width != 0 {
                        write!(f, "{:width$} ", row.key)?;
                    }
                    f.write_str(&row.value)?;
                }
                continue;
            }
            if let Some((inputs, note)) = tree.date_span(step) {
                pending.push((Line::Text(note), indent, true));
                pending.extend(
                    inputs
                        .into_iter()
                        .map(|id| (Line::Step(id, None), indent, false)),
                );
                continue;
            }
            let children = tree.children(step);
            if step.op == "conversion" {
                if let Some(rule) = step
                    .reads
                    .first()
                    .and_then(|&read| super::format::conversion_rule(&self[read], step))
                {
                    branch(f, &path, children.is_empty())?;
                    f.write_str(&rule)?;
                }
            }
            for (index, child) in children.into_iter().enumerate() {
                let positions = &self[child].positions;
                let row = if positions.len() > step.positions.len() {
                    positions.first().copied()
                } else {
                    None
                };
                pending.push((Line::Step(child, row), indent, index == 0));
            }
        }
        Ok(())
    }
}
