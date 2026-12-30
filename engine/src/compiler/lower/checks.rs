//! Input checks keep the external key and violation subject on the raw member.
use super::{error, span, Error, Form, Graph, Op, ParsedValue, Scope};
use crate::compiler::parsing::{
    CommandArg, Constraint, DataValue, LogicalConnective, TypeConstraintCommand as Command,
};
use crate::DiagnosticKind as Code;
use std::collections::BTreeMap;

pub(super) fn calendar_input(elem: &super::Elem) -> bool {
    match elem {
        super::Elem::Range(kind) => {
            super::units::date_type(&crate::runtime::plan::types::range_elem(kind))
        }
        _ => super::units::date_type(elem),
    }
}

#[derive(Clone, Copy)]
pub(super) struct SelectionCase {
    pub selector: super::MemberId,
    pub index: usize,
}

#[derive(Clone, Copy)]
pub(super) struct ParentCheck {
    pub endpoint: bool,
    pub field: super::MemberId,
    pub selection: Option<SelectionCase>,
}

impl SelectionCase {
    fn version(self, scopes: &[Scope]) -> usize {
        scopes[self.selector.0].alternatives[&self.selector.1][self.index].1
    }

    fn in_force(
        self,
        g: &mut Graph,
        scopes: &[Scope],
        d: usize,
        at: &super::Span,
    ) -> Result<usize, Error> {
        let (owner, label) = self.selector;
        let versions = &scopes[owner].alternatives[&label];
        let selection = &g.nodes[g.roots[&self.selector]];
        let branch = 2 * (self.index + usize::from(versions[0].0.is_some()));
        let start = branch.checked_sub(1).map(|pos| selection.parts[pos]);
        let end = selection.parts.get(branch + 1).copied();
        let lower = start.unwrap_or_else(|| g.push(at, Form::Boolean(true), vec![]));
        let active = if let Some(date) = end {
            let before = g.push(at, Form::Primitive(Op::Not), vec![date]);
            g.push(
                at,
                Form::Junction(LogicalConnective::And),
                vec![lower, before],
            )
        } else {
            lower
        };
        if let Some(receiver) = g.import_receiver(scopes, d, owner, at)? {
            let export = g.change_label(scopes, &[owner]);
            g.member(owner, export, format!("#in_force{export}"), active);
            Ok(g.push(at, Form::Projection((owner, export)), vec![receiver]))
        } else {
            Ok(active)
        }
    }

    // Only the active version defines this bound. Other branches are
    // unreachable under its in-force guard, and need no matching rule or unit.
    fn project(
        self,
        g: &mut Graph,
        scopes: &[Scope],
        d: usize,
        value: usize,
        at: &super::Span,
    ) -> Result<usize, Error> {
        let (owner, label) = self.selector;
        let versions = &scopes[owner].alternatives[&label];
        let defs = versions.iter().map(|&(_, v)| v).collect::<Vec<_>>();
        let export = g.change_label(scopes, &defs);
        for (index, &v) in defs.iter().enumerate() {
            let result = if index == self.index {
                value
            } else {
                g.push(
                    at,
                    Form::Violation(crate::runtime::goal::NO_VERSION_IN_FORCE, value),
                    vec![],
                )
            };
            g.member(v, export, format!("#bound{export}"), result);
        }
        let receiver = match g.import_receiver(scopes, d, owner, at)? {
            Some(receiver) => g.push(at, Form::Projection(self.selector), vec![receiver]),
            None => g.push(at, Form::Name(self.selector), vec![]),
        };
        Ok(g.push(at, Form::Across(defs, export), vec![receiver]))
    }
}

#[derive(Clone, Copy)]
pub(super) struct Limit {
    pub value: usize,
    pub strict: bool,
}

impl Limit {
    // All fixed magnitudes are interned in the same heap.
    pub fn excludes(
        self,
        heap: &mut crate::runtime::eval::heap::Heap,
        value: usize,
        lower: bool,
    ) -> bool {
        if self.value == value {
            return self.strict;
        }
        if lower {
            super::keys::greater(heap, self.value, value)
        } else {
            super::keys::greater(heap, value, self.value)
        }
    }
}

pub(super) struct RangeChecks {
    pub field: super::MemberId,
    pub checked: usize,
    pub checks: Vec<(Command, usize, usize, bool)>,
    pub samples: Vec<(usize, &'static str)>,
}

#[derive(Default)]
struct OptionChecks<'a> {
    options: Vec<usize>,
    matches: Vec<usize>,
    literals: std::collections::HashSet<&'a crate::compiler::parsing::ParsedValue>,
    position: Option<usize>,
}

impl OptionChecks<'_> {
    fn insert(
        self,
        graph: &mut Graph,
        at: &super::Span,
        raw: usize,
        tests: &mut Vec<(usize, usize)>,
    ) {
        if let Some(position) = self.position {
            let any = graph.push(at, Form::Junction(LogicalConnective::Or), self.matches);
            let invalid = graph.push(at, Form::Primitive(Op::Not), vec![any]);
            let violation = graph.push(
                at,
                Form::Violation(crate::runtime::goal::OPTIONS, raw),
                self.options,
            );
            tests.insert(position, (invalid, violation));
        }
    }
}

impl Graph {
    fn option_equal(&mut self, at: &super::Span, range: bool, x: usize, y: usize) -> usize {
        if !range {
            return self.push(at, Form::Primitive(Op::Is), vec![x, y]);
        }
        let matches = [
            crate::compiler::parsing::RangeBound::Lower,
            crate::compiler::parsing::RangeBound::Upper,
        ]
        .map(|bound| {
            let left = self.push(at, Form::Endpoint(bound), vec![x]);
            let right = self.push(at, Form::Endpoint(bound), vec![y]);
            self.push(at, Form::Primitive(Op::Is), vec![left, right])
        });
        self.push(at, Form::Junction(LogicalConnective::And), matches.to_vec())
    }

    pub(super) fn checked_field(&self, d: usize, l: usize) -> usize {
        self.about
            .iter()
            .find_map(|(&(owner, label), &raw)| (owner == d && raw == l).then_some(label))
            .unwrap_or(l)
    }

    fn check_scalar_bounds(
        &self,
        name: &str,
        bounds: &[(Command, usize, &CommandArg)],
        choices: &[usize],
        samples: &[(usize, &str)],
    ) -> Result<(), Error> {
        use super::keys::{fixed, greater};
        use crate::runtime::eval::{cells::num_of, heap::Heap};
        let mut heap = Heap::new();
        let mut lengths = Vec::new();
        let mut lower = None;
        let mut upper = None;
        for &(command, id, label) in bounds {
            let Some(limit) = fixed(self, &mut heap, id)?.filter(|&v| num_of(&heap, v).is_some())
            else {
                continue;
            };
            let is_lower = match command {
                Command::Length => {
                    lengths.push(limit);
                    continue;
                }
                Command::Minimum | Command::Above => true,
                Command::Maximum | Command::Below => false,
                _ => unreachable!("BUG: expected scalar bound"),
            };
            let next = Limit {
                value: limit,
                strict: matches!(command, Command::Above | Command::Below),
            };
            let side = if is_lower { &mut lower } else { &mut upper };
            if side.is_none_or(|(prior, _, _): (Limit, Command, &CommandArg)| {
                next.excludes(&mut heap, prior.value, is_lower)
            }) {
                *side = Some((next, command, label));
            }
            if let (Some((a, _, min)), Some((b, _, max))) = (lower, upper) {
                if greater(&mut heap, a.value, b.value) {
                    return Err(error(Code::InvalidRange, &self.nodes[id].at, format!("Invalid range for '{name}': minimum {min} is greater than maximum {max}")));
                }
                if a.value == b.value && (a.strict || b.strict) {
                    return Err(error(
                        Code::InvalidRange,
                        &self.nodes[id].at,
                        format!("No values satisfy the bounds for '{name}'."),
                    ));
                }
            }
        }
        let mut allowed = std::collections::BTreeSet::new();
        for &id in choices {
            if let Some(value) = fixed(self, &mut heap, id)? {
                allowed.insert(value);
            } else {
                // A request-dependent scale can make this option match.
                allowed.clear();
                break;
            }
        }
        let options = choices.iter().map(|&id| (id, "option"));
        for (id, source) in samples.iter().copied().chain(options) {
            let Some(value) = fixed(self, &mut heap, id)? else {
                continue;
            };
            if !allowed.is_empty() && !allowed.contains(&value) {
                return Err(error(
                    Code::ConstraintViolation,
                    &self.nodes[id].at,
                    format!("{source} is outside the allowed options for {name}"),
                ));
            }
            if !lengths.is_empty() {
                use crate::runtime::eval::outcomes::{apply_primitive, Primitive};
                if let Primitive::Value(length) =
                    apply_primitive(&mut heap, Op::TextLength, &[value])
                {
                    if lengths.iter().any(|&bound| length != bound) {
                        return Err(error(
                            Code::ConstraintViolation,
                            &self.nodes[id].at,
                            format!("{source} violates the length constraint for {name}"),
                        ));
                    }
                }
            }
            if num_of(&heap, value).is_none() {
                continue;
            }
            for (side, is_lower) in [(lower, true), (upper, false)] {
                let Some((bound, command, _)) = side else {
                    continue;
                };
                if bound.excludes(&mut heap, value, is_lower) {
                    return Err(error(
                        Code::ConstraintViolation,
                        &self.nodes[id].at,
                        format!("{source} violates the {command} constraint"),
                    ));
                }
            }
        }
        Ok(())
    }

    // A named list inherits the size constraints of its list declarations.
    // The element type has its own, independent, constraints.
    fn list_limits<'a>(
        scopes: &[Scope<'a>],
        d: usize,
        l: usize,
    ) -> Result<Vec<&'a Constraint>, Error> {
        let data = &scopes[d].spec.data[l];
        let mut declarations = Vec::new();
        if !scopes[d].rows.contains_key(&l) {
            if let DataValue::Definition {
                base: Some(base), ..
            } = &data.value
            {
                if let Some((_, parents)) =
                    Self::value_list_type(scopes, d, base, &span(&data.source_location))?
                {
                    declarations = parents;
                }
            }
        }
        let mut lower = None;
        let mut upper = None;
        for field in declarations.into_iter().chain([l]) {
            let DataValue::Definition { constraints, .. } = &scopes[d].spec.data[field].value
            else {
                continue;
            };
            for c in constraints
                .iter()
                .flatten()
                .filter(|c| matches!(c.command, Command::Minimum | Command::Maximum))
            {
                let value = match c.args.as_slice() {
                    [CommandArg::Literal(ParsedValue::Number(n))] => n.to_u32(),
                    _ => None,
                }
                .ok_or_else(|| {
                    error(
                        Code::InvalidConstraint,
                        &span(&c.source_location),
                        format!(
                            "list {} requires a whole number from 0 to {}",
                            c.command,
                            u32::MAX
                        ),
                    )
                })?;
                if c.command == Command::Minimum {
                    if lower.is_none_or(|(min, _)| value > min) {
                        lower = Some((value, c));
                    }
                } else if upper.is_none_or(|(max, _)| value < max) {
                    upper = Some((value, c));
                }
                if let (Some((min, _)), Some((max, _))) = (lower, upper) {
                    if min > max {
                        return Err(error(
                            Code::InvalidConstraint,
                            &span(&c.source_location),
                            format!("list minimum {min} is greater than maximum {max}"),
                        ));
                    }
                }
            }
        }
        Ok(lower.into_iter().chain(upper).map(|(_, c)| c).collect())
    }

    pub(super) fn check_inputs(&mut self, scopes: &[Scope]) -> Result<(), Error> {
        let mut checked = BTreeMap::new();
        for (&(d, l), &i) in &self.roots {
            if scopes[d].selection_storage || l >= scopes[d].spec.data.len() {
                continue;
            }
            let list = matches!(self.nodes[i].form, Form::Rows(_) | Form::Items(_));
            let limits = if list {
                Self::list_limits(scopes, d, l)?
            } else {
                Vec::new()
            };
            let date = !self.durations.contains(&(d, l))
                && match &self.nodes[i].form {
                    Form::Items(_) if !limits.is_empty() => false,
                    Form::Argument(_) if self.local_amounts.contains_key(&(d, l)) => false,
                    Form::Given(_, Some(e)) => calendar_input(e),
                    Form::Given(_, None) => {
                        matches!(
                            self.nodes[self.nodes[i].parts[0]].form,
                            Form::Date | Form::Time
                        )
                    }
                    Form::Rows(_) => {
                        matches!(&self.nodes[self.nodes[i].parts[0]].form, Form::Items(e) if calendar_input(e))
                    }
                    _ => continue,
                };
            if let DataValue::Definition {
                constraints: Some(commands),
                ..
            } = &scopes[d].spec.data[l].value
            {
                let mut seen = std::collections::HashSet::new();
                for command in commands {
                    if matches!(
                        command.command,
                        Command::Minimum
                            | Command::Maximum
                            | Command::Above
                            | Command::Below
                            | Command::Precision
                            | Command::Length
                            | Command::Lower
                            | Command::Upper
                            | Command::Suggest
                    ) && !seen.insert(command.command)
                    {
                        return Err(error(
                            Code::InvalidConstraint,
                            &span(&command.source_location),
                            format!("duplicate {} constraint", command.command),
                        ));
                    }
                }
            }
            let mut groups = Vec::new();
            for &ParentCheck {
                field: (owner, field),
                endpoint,
                selection,
            } in self
                .parents
                .get(&(d, l))
                .into_iter()
                .flatten()
                .rev()
                .chain(std::iter::once(&ParentCheck {
                    field: (d, l),
                    endpoint: false,
                    selection: None,
                }))
            {
                let DataValue::Definition { constraints, .. } =
                    &scopes[owner].spec.data[field].value
                else {
                    unreachable!("BUG: a given has a declaration")
                };
                let commands = constraints.as_deref().unwrap_or_default();
                if scopes[d].variant_rows.contains_key(&l) {
                    continue;
                }
                if commands.iter().any(|c| {
                    if endpoint {
                        return matches!(
                            c.command,
                            Command::Minimum | Command::Maximum | Command::Above | Command::Below
                        );
                    }
                    !matches!(
                        c.command,
                        Command::Unit
                            | Command::Trait
                            | Command::Help
                            | Command::Suggest
                            | Command::Default
                            | Command::Add
                    )
                }) {
                    groups.push((
                        owner,
                        commands,
                        selection,
                        endpoint,
                        list && (owner, field) == (d, l),
                    ));
                }
            }
            if date
                || !limits.is_empty()
                || !groups.is_empty()
                || self.row_supplied.contains_key(&(d, l))
                || self.row_overrides.contains_key(&(d, l))
                || self.local_amounts.contains_key(&(d, l))
            {
                let derived = scopes[d].labels.len() + l;
                let label = if self.roots.contains_key(&(d, derived)) {
                    self.change_label(scopes, &[d]) + l
                } else {
                    derived
                };
                checked.insert((d, l), (label, date, groups, limits));
            }
        }
        for o in &mut self.nodes {
            if let Form::Name(m) | Form::Projection(m) = &mut o.form {
                if let Some(&(label, ..)) = checked.get(m) {
                    m.1 = label;
                }
            }
        }
        for ((d, l), (label, date, groups, limits)) in checked {
            let at = &self.nodes[self.roots[&(d, l)]].at.clone();
            let raw = self.push(at, Form::Name((d, l)), vec![]);
            // The private list argument is optional on replacement rows. Read
            // the raw input there so the written fallback has one owner.
            if let Some(&(port, _)) = self.row_assignments.get(&(d, l)) {
                if port.0 == d && matches!(self.nodes[self.roots[&(d, l)]].form, Form::Rows(_)) {
                    let arg = self.roots[&port];
                    self.nodes[arg].form = Form::Rows(port);
                    self.nodes[arg].parts.push(raw);
                }
            }
            // A row's raw argument holds only caller data. Resolve an omitted
            // field using this version's fallback in its own instance, so unit
            // rates, dependencies and the checks below see the selected value.
            let raw = if let Some(&present) = self.row_supplied.get(&(d, l)) {
                let root = self.roots[&(d, l)];
                let fallback = self.nodes[root].parts[0];
                // The written rows of a global have one owner: the choice.
                if self.book_defaults.contains_key(&(d, l)) && scopes[d].rows.contains_key(&l) {
                    let Form::Items(ty) = &self.nodes[fallback].form else {
                        unreachable!("BUG: written rows are a list")
                    };
                    let empty = Form::Items(crate::runtime::plan::types::clone_elem(ty));
                    let empty = self.push(at, empty, vec![]);
                    self.nodes[root].parts[0] = empty;
                }
                self.push(at, Form::Choose, vec![fallback, present, raw])
            } else {
                raw
            };
            let inherited = if let Some(&(active, value)) = self.row_overrides.get(&(d, l)) {
                self.push(at, Form::Choose, vec![raw, active, value])
            } else {
                raw
            };
            let inherited = self.amount_input((d, l), inherited, at);
            let raw = if let Some(&marker) = self.row_inherited.get(&(d, l)) {
                let supplied = self.push(at, Form::Name((d, marker)), vec![]);
                self.push(at, Form::Choose, vec![inherited, supplied, raw])
            } else {
                inherited
            };
            let mut tests = Vec::new();
            let form = &self.nodes[self.roots[&(d, l)]].form;
            let list = matches!(form, Form::Rows(_) | Form::Items(_));
            let range = matches!(form, Form::Given(_, Some(super::Elem::Range(_))))
                || (matches!(form, Form::Rows(_))
                    && matches!(
                        self.nodes[self.nodes[self.roots[&(d, l)]].parts[0]].form,
                        Form::Items(super::Elem::Range(_))
                    ));
            let supplied = if list {
                self.push(at, Form::Binder(raw, 0), vec![])
            } else {
                raw
            };
            // Precision rounds the value. The other constraints check the
            // rounded value, and the violation subject stays the raw member.
            // A value has one precision: the nearest declaration leads. The
            // versions of one selected parent are alternatives of that one.
            let mut leading = Vec::new();
            for &(owner, commands, selection, endpoint, ..) in groups.iter().rev() {
                if endpoint {
                    continue;
                }
                let alternative = match (leading.first(), selection) {
                    (None, _) => true,
                    (Some(&(_, _, Some(SelectionCase { selector, .. }))), Some(case)) => {
                        selector == case.selector
                    }
                    _ => false,
                };
                if let Some(c) = commands
                    .iter()
                    .find(|c| alternative && c.command == Command::Precision)
                {
                    leading.push((owner, c, selection));
                }
            }
            let mut rounded = supplied;
            for (owner, c, selection) in leading {
                let site = span(&c.source_location);
                let [CommandArg::Literal(
                    literal @ (ParsedValue::Number(n) | ParsedValue::NumberWithUnit(n, _)),
                )] = c.args.as_slice()
                else {
                    return Err(error(
                        Code::InvalidPrecision,
                        &site,
                        "the precision step must be a number",
                    ));
                };
                if n.is_sign_negative() || n.is_zero() {
                    return Err(error(
                        Code::InvalidPrecision,
                        &site,
                        "the precision step must be greater than zero",
                    ));
                }
                let source = selection.map_or(d, |case| case.version(scopes));
                let imported = self
                    .import_receiver(scopes, source, owner, at)?
                    .map(|id| (owner, id));
                let step = self.literal_in(scopes, source, imported, literal, &site)?;
                rounded = match selection {
                    Some(case) => {
                        let step = if matches!(self.nodes[step].form, Form::Number(_)) {
                            step
                        } else {
                            case.project(self, scopes, d, step, &site)?
                        };
                        let stepped =
                            self.push(&site, Form::Primitive(Op::Round), vec![supplied, step]);
                        let active = case.in_force(self, scopes, d, at)?;
                        self.push(at, Form::Choose, vec![rounded, active, stepped])
                    }
                    None => self.push(&site, Form::Primitive(Op::Round), vec![supplied, step]),
                };
            }
            let precise = if rounded == supplied {
                raw
            } else if list {
                self.push(at, Form::Map, vec![raw, rounded])
            } else {
                rounded
            };
            let item = if precise == raw {
                supplied
            } else if list {
                self.push(at, Form::Binder(precise, 0), vec![])
            } else {
                precise
            };
            if date {
                let dates = if range {
                    [
                        crate::compiler::parsing::RangeBound::Lower,
                        crate::compiler::parsing::RangeBound::Upper,
                    ]
                    .map(|bound| self.push(at, Form::Endpoint(bound), vec![item]))
                    .to_vec()
                } else {
                    vec![item]
                };
                for point in dates {
                    for (condition, goal) in
                        self.date_checks(d, at, point, self.times.contains(&(d, l)))
                    {
                        let args = if list { vec![] } else { vec![point] };
                        tests.push((condition, self.push(at, Form::Violation(goal, raw), args)));
                    }
                }
            }
            let mut bounds = RangeChecks {
                checked: label,
                field: (d, l),
                checks: vec![],
                samples: vec![],
            };
            let mut scalar_bounds = Vec::new();
            let mut inherited_options = OptionChecks::default();
            for (owner, commands, selection, endpoint, declaration) in groups {
                let start = tests.len();
                let source = selection.map_or(d, |case| case.version(scopes));
                let receiver = self.import_receiver(scopes, source, owner, at)?;
                let mut selected_options = OptionChecks::default();
                let OptionChecks {
                    options,
                    matches,
                    literals,
                    position,
                } = if selection.is_some() {
                    &mut selected_options
                } else {
                    &mut inherited_options
                };
                for c in commands {
                    if declaration && matches!(c.command, Command::Minimum | Command::Maximum) {
                        continue;
                    }
                    // On a named element type the scalar limits constrain
                    // the endpoints. Only range declarations constrain width.
                    let strict = matches!(c.command, Command::Above | Command::Below);
                    let command = match (endpoint, c.command) {
                        (true, Command::Minimum | Command::Above) => Command::Lower,
                        (true, Command::Maximum | Command::Below) => Command::Upper,
                        (true, _) => continue,
                        (false, command) => command,
                    };
                    let site = span(&c.source_location);
                    if matches!(
                        command,
                        Command::Unit
                            | Command::Trait
                            | Command::Help
                            | Command::Suggest
                            | Command::Default
                            | Command::Add
                    ) {
                        continue;
                    }
                    if let (Command::Options, [CommandArg::Label(name)]) =
                        (command, c.args.as_slice())
                    {
                        let scope = &scopes[owner];
                        let &rule = scope
                            .labels
                            .get(name.as_str())
                            .filter(|&&id| id >= scope.spec.data.len())
                            .ok_or_else(|| {
                                error(
                                    Code::InvalidConstraint,
                                    &site,
                                    format!("options requires a list rule named {name}"),
                                )
                            })?;
                        let choices = self.choices.entry((d, l)).or_default();
                        choices.selected |= selection.is_some();
                        choices.rules.push((owner, rule));
                        let offered = match receiver {
                            Some(receiver) => {
                                self.push(&site, Form::Projection((owner, rule)), vec![receiver])
                            }
                            None => self.push(&site, Form::Name((owner, rule)), vec![]),
                        };
                        let offered = match selection {
                            Some(case) => case.project(self, scopes, d, offered, &site)?,
                            None => offered,
                        };
                        let value = self.push(&site, Form::Binder(offered, 0), vec![]);
                        let target = if list {
                            self.push(&site, Form::Binder(precise, 1), vec![])
                        } else {
                            item
                        };
                        let equal = self.option_equal(&site, range, target, value);
                        let any = self.push(&site, Form::Any, vec![offered, equal]);
                        // An empty offer has no predicate invocation. Demand
                        // the datum even then, so missing input stays present.
                        let available = self.option_equal(&site, range, item, item);
                        let missing = self.push(&site, Form::Primitive(Op::Not), vec![available]);
                        matches.push(self.push(
                            &site,
                            Form::Junction(LogicalConnective::Or),
                            vec![missing, any],
                        ));
                        position.get_or_insert(tests.len());
                        continue;
                    }
                    let mut args = Vec::new();
                    for arg in &c.args {
                        let CommandArg::Literal(v) = arg else {
                            if command == Command::Options {
                                return Err(error(
                                    Code::InvalidConstraint,
                                    &site,
                                    "options requires either a list rule or literal values",
                                ));
                            }
                            return Err(error(
                                Code::InvalidConstraint,
                                &site,
                                "Supply a literal value for this constraint.",
                            ));
                        };
                        if matches!(command, Command::Option | Command::Options)
                            && !literals.insert(v)
                        {
                            return Err(error(
                                Code::DuplicateOption,
                                &site,
                                "duplicate option literal",
                            ));
                        }
                        if matches!(command, Command::Option | Command::Options) {
                            let choices = self.choices.entry((d, l)).or_default();
                            choices.selected |= selection.is_some();
                            choices.literals.push(v.clone());
                        }
                        let imported = receiver.map(|id| (owner, id));
                        let arg = self.literal_in(scopes, source, imported, v, &site)?;
                        let arg = if matches!(
                            command,
                            Command::Minimum
                                | Command::Maximum
                                | Command::Above
                                | Command::Below
                                | Command::Lower
                                | Command::Upper
                        ) {
                            self.constant_zero(scopes, owner, arg, &site).unwrap_or(arg)
                        } else {
                            arg
                        };
                        args.push(match selection {
                            Some(case)
                                if !matches!(
                                    self.nodes[arg].form,
                                    Form::Number(_) | Form::Boolean(_) | Form::Text(_)
                                ) =>
                            {
                                case.project(self, scopes, d, arg, &site)?
                            }
                            _ => arg,
                        });
                    }
                    match (command, args.as_slice()) {
                        (Command::Lower | Command::Upper, [bound]) if range => {
                            let (endpoint, op, goal) = if command == Command::Lower {
                                (
                                    crate::compiler::parsing::RangeBound::Lower,
                                    if strict { Op::Le } else { Op::Lt },
                                    if strict {
                                        crate::runtime::goal::LOWER_EXCLUSIVE
                                    } else {
                                        crate::runtime::goal::LOWER
                                    },
                                )
                            } else {
                                (
                                    crate::compiler::parsing::RangeBound::Upper,
                                    if strict { Op::Ge } else { Op::Gt },
                                    if strict {
                                        crate::runtime::goal::UPPER_EXCLUSIVE
                                    } else {
                                        crate::runtime::goal::UPPER
                                    },
                                )
                            };
                            let point = self.push(&site, Form::Endpoint(endpoint), vec![item]);
                            let invalid =
                                self.push(&site, Form::Primitive(op), vec![point, *bound]);
                            if selection.is_none() {
                                bounds.checks.push((command, *bound, invalid, strict));
                            }
                            tests.push((
                                invalid,
                                self.push(&site, Form::Violation(goal, raw), args),
                            ));
                        }
                        (Command::Lower | Command::Upper, _) if !range => {
                            return Err(error(
                                Code::InvalidConstraint,
                                &site,
                                "lower and upper require a range input",
                            ));
                        }
                        (
                            Command::Minimum | Command::Maximum | Command::Above | Command::Below,
                            [bound],
                        ) => {
                            use crate::runtime::goal;
                            let (op, goal) = match command {
                                Command::Minimum => (Op::Lt, goal::MINIMUM),
                                Command::Maximum => (Op::Gt, goal::MAXIMUM),
                                Command::Above => (Op::Le, goal::ABOVE),
                                Command::Below => (Op::Ge, goal::BELOW),
                                _ => unreachable!("BUG: expected magnitude bound"),
                            };
                            let comparison = if range {
                                Form::WidthCheck(d, op)
                            } else {
                                Form::Primitive(op)
                            };
                            let condition = self.push(&site, comparison, vec![item, *bound]);
                            if range && selection.is_none() {
                                bounds.checks.push((command, *bound, condition, strict));
                            } else if !range && selection.is_none() {
                                scalar_bounds.push((command, *bound, &c.args[0]));
                            }
                            tests.push((
                                condition,
                                self.push(&site, Form::Violation(goal, raw), args),
                            ));
                        }
                        (Command::Length, [bound]) => {
                            let Form::Number(ref q) = self.nodes[*bound].form else {
                                return Err(error(
                                    Code::InvalidConstraint,
                                    &site,
                                    "Expected a whole number greater than or equal to zero.",
                                ));
                            };
                            crate::runtime::math::rationals::small_integer(q)
                                .and_then(|n| u32::try_from(n).ok())
                                .ok_or_else(|| {
                                    error(
                                        Code::InvalidConstraint,
                                        &site,
                                        "Expected a whole number greater than or equal to zero.",
                                    )
                                })?;
                            if selection.is_none() {
                                scalar_bounds.push((command, *bound, &c.args[0]));
                            }
                            let length =
                                self.push(&site, Form::Primitive(Op::TextLength), vec![item]);
                            let equal =
                                self.push(&site, Form::Primitive(Op::Is), vec![length, *bound]);
                            let invalid = self.push(&site, Form::Primitive(Op::Not), vec![equal]);
                            tests.push((
                                invalid,
                                self.push(
                                    &site,
                                    Form::Violation(crate::runtime::goal::LENGTH, raw),
                                    args,
                                ),
                            ));
                        }
                        // Rounded above. The step is published below.
                        (Command::Precision, [_]) => {}
                        (Command::Option | Command::Options, [_, ..]) => {
                            position.get_or_insert(tests.len());
                            for &option in &args {
                                matches.push(self.option_equal(&site, range, item, option));
                            }
                            options.extend(args);
                        }
                        _ => {
                            return Err(error(
                                Code::InvalidConstraint,
                                &site,
                                "unsupported constraint or argument count",
                            ))
                        }
                    }
                    if matches!(
                        command,
                        Command::Lower
                            | Command::Upper
                            | Command::Minimum
                            | Command::Maximum
                            | Command::Above
                            | Command::Below
                            | Command::Precision
                            | Command::Length
                    ) {
                        let published = if list {
                            &mut self.element_bounds
                        } else {
                            &mut self.bounds
                        };
                        let bounds = published.entry((d, l)).or_insert_with(|| Some(Vec::new()));
                        if selection.is_some() {
                            *bounds = None;
                        } else if let Some(rows) = bounds {
                            let [CommandArg::Literal(value)] = c.args.as_slice() else {
                                unreachable!("BUG: validated bound requires one literal")
                            };
                            rows.push(crate::compiler::Bound {
                                exclusive: strict,
                                command,
                                value: value.clone(),
                            });
                        }
                    }
                }
                if let Some(case) = selection {
                    selected_options.insert(self, at, raw, &mut tests);
                    let active = case.in_force(self, scopes, d, at)?;
                    let no = self.push(at, Form::Boolean(false), vec![]);
                    for (invalid, _) in &mut tests[start..] {
                        *invalid = self.push(at, Form::Choose, vec![no, active, *invalid]);
                    }
                }
            }
            if !inherited_options.options.is_empty()
                && inherited_options.options.len() == inherited_options.matches.len()
            {
                self.key_options
                    .insert((d, l), inherited_options.options.clone());
            }
            inherited_options.insert(self, at, raw, &mut tests);
            if !range && (!scalar_bounds.is_empty() || self.key_options.contains_key(&(d, l))) {
                let mut samples = Vec::new();
                if let DataValue::Definition {
                    constraints: Some(commands),
                    ..
                } = &scopes[d].spec.data[l].value
                {
                    for command in commands.iter().filter(|c| c.command == Command::Suggest) {
                        if let [CommandArg::Literal(v)] = command.args.as_slice() {
                            samples.push((
                                self.literal(scopes, d, v, &span(&command.source_location))?,
                                "suggestion",
                            ));
                        }
                    }
                }
                let choices = self.key_options.get(&(d, l)).map_or(&[][..], Vec::as_slice);
                if (date
                    || !choices.is_empty()
                    || scalar_bounds
                        .iter()
                        .any(|(cmd, ..)| matches!(cmd, Command::Above | Command::Below)))
                    && !self.row_supplied.contains_key(&(d, l))
                {
                    let root = self.roots[&(d, l)];
                    if let Some(&fallback) = self.nodes[root].parts.first() {
                        if list && matches!(self.nodes[fallback].form, Form::Items(_)) {
                            samples.extend(
                                self.nodes[fallback]
                                    .parts
                                    .iter()
                                    .map(|&item| (item, "list item")),
                            );
                        } else if !list {
                            samples.push((fallback, "fallback"));
                        }
                    }
                }
                self.check_scalar_bounds(
                    &scopes[d].spec.data[l].reference.name,
                    &scalar_bounds,
                    choices,
                    &samples,
                )?;
            }
            if !bounds.checks.is_empty() {
                if !list && !self.row_supplied.contains_key(&(d, l)) {
                    let root = self.roots[&(d, l)];
                    if let Some(&fallback) = self.nodes[root].parts.first() {
                        if matches!(self.nodes[fallback].form, Form::Range) {
                            bounds.samples.push((fallback, "fallback"));
                        }
                    }
                    if let DataValue::Definition {
                        constraints: Some(commands),
                        ..
                    } = &scopes[d].spec.data[l].value
                    {
                        for command in commands.iter().filter(|c| c.command == Command::Suggest) {
                            if let [CommandArg::Literal(
                                v @ crate::compiler::parsing::ParsedValue::Range(..),
                            )] = command.args.as_slice()
                            {
                                let id =
                                    self.literal(scopes, d, v, &span(&command.source_location))?;
                                bounds.samples.push((id, "suggestion"));
                            }
                        }
                    }
                }
                self.range_checks.push(bounds);
            }
            // Core chooses the last true branch. The first failing declaration wins.
            let mut parts = vec![precise];
            for (condition, failure) in tests.into_iter().rev() {
                let invalid = if list {
                    self.push(at, Form::Any, vec![precise, condition])
                } else {
                    condition
                };
                parts.extend([invalid, failure]);
            }
            let valid = if parts.len() == 1 {
                precise
            } else {
                self.push(at, Form::Choose, parts)
            };
            let name = if label == scopes[d].labels.len() + l {
                self.about.insert((d, label), l);
                format!("{}#checked", scopes[d].spec.data[l].reference.name)
            } else {
                format!("#inherited{l}")
            };
            self.member(d, label, name, valid);
            // Size checks run once on the resolved list, outside the per-item
            // quantifier. Count does not force any row fields.
            if !limits.is_empty() {
                let public = (d, scopes[d].labels.len() + l);
                let result = self.roots[&public];
                let mut parts = vec![result];
                let count = self.list_count(at, raw);
                let mut published = Vec::new();
                for c in limits {
                    let [CommandArg::Literal(value)] = c.args.as_slice() else {
                        unreachable!("BUG: validated list limit requires one literal")
                    };
                    let site = span(&c.source_location);
                    let bound = self.literal(scopes, d, value, &site)?;
                    let (op, goal) = match c.command {
                        Command::Minimum => (Op::Lt, crate::runtime::goal::MINIMUM),
                        Command::Maximum => (Op::Gt, crate::runtime::goal::MAXIMUM),
                        _ => unreachable!("BUG: expected a list size constraint"),
                    };
                    let invalid = self.push(&site, Form::Primitive(op), vec![count, bound]);
                    let failure = self.push(&site, Form::Violation(goal, result), vec![bound]);
                    parts.extend([invalid, failure]);
                    published.push(crate::compiler::Bound {
                        command: c.command,
                        value: value.clone(),
                        exclusive: false,
                    });
                }
                self.bounds.insert((d, l), Some(published));
                let checked = self.push(at, Form::Choose, parts);
                if scopes[d].keyed_rows.contains(&l) {
                    self.keyed_sizes.insert((d, l), checked);
                }
                self.roots.insert(public, checked);
            }
        }
        for o in &mut self.nodes {
            if let Form::Index(d, items) | Form::Unique(d, items) = &mut o.form {
                for l in items {
                    if let Some((&(_, label), _)) = self
                        .about
                        .iter()
                        .find(|&(&(owner, _), &raw)| owner == *d && raw == *l)
                    {
                        *l = label;
                    }
                }
            }
        }
        Ok(())
    }
}
