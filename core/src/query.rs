//! Queries over the core graph (phase 2 of `plan-unified-graph-poc.md`).
//!
//! Each query reads the program, its static semantics, or an evaluation. None of
//! them needs a mechanism of its own: they are walks over the same terms and the
//! same dependency graph the cycle check uses.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::date::Date;

use super::check::{check, node_name, Checked, CoreError, Graph, Node};
use super::eval::{evaluate_reading_time, Request, RuleReport};
use super::prim;
use super::term::{
    DefId, ImplicitId, Literal, Op, Program, ProgramBuilder, RootBinding, Scale, Term, TermId,
    Type, UnitOwner,
};
use super::value::{Outcome, Value};

/// A type rendered by name, so that types of two programs or two versions compare.
pub fn type_name(program: &Program, ty: &Type) -> String {
    match ty {
        Type::Measure(family) => {
            let units: Vec<&str> = program.families[family.0]
                .units
                .iter()
                .map(|(name, _)| name.as_str())
                .collect();
            format!("measure({})", units.join(", "))
        }
        Type::Range(element) => format!("{} range", type_name(program, element)),
        Type::List(element) => format!("{} list", type_name(program, element)),
        Type::Instance(def) => program.def(*def).name.clone(),
        other => other.to_string(),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Port {
    pub name: String,
    pub ty: String,
    pub has_default: bool,
}

/// The function type of a definition (`CORE.md` 1.1, 5.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Interface {
    pub params: Vec<Port>,
    pub results: Vec<Port>,
}

pub fn interface(checked: &Checked, def: DefId) -> Interface {
    let program = &checked.program;
    let decl = program.def(def);
    Interface {
        params: decl
            .params
            .iter()
            .map(|param| Port {
                name: param.name.clone(),
                ty: type_name(program, &param.ty),
                has_default: param.default.is_some(),
            })
            .collect(),
        results: decl
            .results
            .iter()
            .enumerate()
            .map(|(index, result)| Port {
                name: result.name.clone(),
                ty: type_name(
                    program,
                    checked
                        .result_types
                        .get(&(def, index))
                        .expect("BUG: an accepted program types every result"),
                ),
                has_default: false,
            })
            .collect(),
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PortDiff {
    pub added: Vec<String>,
    pub removed: Vec<String>,
    /// Name, type before, type after.
    pub changed: Vec<(String, String, String)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InterfaceDiff {
    pub params: PortDiff,
    pub results: PortDiff,
}

fn diff_ports(before: &[Port], after: &[Port]) -> PortDiff {
    let before: BTreeMap<&str, &Port> = before
        .iter()
        .map(|port| (port.name.as_str(), port))
        .collect();
    let after: BTreeMap<&str, &Port> = after
        .iter()
        .map(|port| (port.name.as_str(), port))
        .collect();
    let mut diff = PortDiff::default();
    for (name, port) in &after {
        match before.get(name) {
            None => diff.added.push(name.to_string()),
            Some(old) if old.ty != port.ty => {
                diff.changed
                    .push((name.to_string(), old.ty.clone(), port.ty.clone()))
            }
            Some(_) => {}
        }
    }
    for name in before.keys() {
        if !after.contains_key(name) {
            diff.removed.push(name.to_string());
        }
    }
    diff
}

pub fn interface_diff(before: &Interface, after: &Interface) -> InterfaceDiff {
    InterfaceDiff {
        params: diff_ports(&before.params, &after.params),
        results: diff_ports(&before.results, &after.results),
    }
}

/// Every parameter and result a result depends on, directly or through instances.
pub fn dependencies(checked: &Checked, def: DefId, result: &str) -> BTreeSet<String> {
    let program = &checked.program;
    let index = program
        .def(def)
        .results
        .iter()
        .position(|candidate| candidate.name == result)
        .expect("BUG: dependencies of an existing result");
    let graph = Graph::build(program);
    let mut seen = BTreeSet::new();
    let mut work = vec![Node::Result(def, index)];
    while let Some(node) = work.pop() {
        for next in &graph.edges[&node] {
            if seen.insert(*next) {
                work.push(*next);
            }
        }
    }
    seen.into_iter()
        .filter(|node| !matches!(node, Node::Def(_)))
        .map(|node| node_name(program, node))
        .collect()
}

/// Terms of a definition: result bodies, parameter defaults and refinements, providers.
fn def_terms(program: &Program, def: DefId) -> Vec<TermId> {
    let mut terms = body_terms(program, def);
    terms.extend(provider_terms(program, def));
    terms
}

fn provider_terms(program: &Program, def: DefId) -> Vec<TermId> {
    program
        .def(def)
        .providers
        .iter()
        .map(|(_, binding)| *binding)
        .collect()
}

/// Terms evaluated in the definition's own scope, where its providers apply.
fn body_terms(program: &Program, def: DefId) -> Vec<TermId> {
    let decl = program.def(def);
    let mut terms: Vec<TermId> = (0..decl.results.len())
        .map(|index| program.result_body(def, index))
        .collect();
    for param in &decl.params {
        terms.extend(param.default);
        terms.extend(param.origin);
        for predicate in &param.predicates {
            match predicate {
                super::term::Predicate::Minimum(term) | super::term::Predicate::Maximum(term) => {
                    terms.push(*term)
                }
                super::term::Predicate::Options(options) => terms.extend(options.iter().copied()),
            }
        }
    }
    terms
}

/// Children of a term, in source order.
pub(crate) fn children(term: &Term) -> Vec<TermId> {
    match term {
        Term::Literal(_)
        | Term::EmptyList(_)
        | Term::Veto(_)
        | Term::Param { .. }
        | Term::Result { .. }
        | Term::Bound(_)
        | Term::Implicit(_)
        | Term::Rows { .. } => Vec::new(),
        Term::MeasureLiteral { owner, .. } => match owner {
            UnitOwner::Term(owner) => vec![*owner],
            UnitOwner::Scope | UnitOwner::Callee => Vec::new(),
        },
        Term::Project { record, .. } => vec![*record],
        Term::Apply { args, provides, .. } => args
            .iter()
            .map(|(_, arg)| *arg)
            .chain(provides.iter().map(|(_, binding)| *binding))
            .collect(),
        Term::Select { key, candidates } => std::iter::once(*key)
            .chain(candidates.iter().map(|(_, candidate)| *candidate))
            .collect(),
        Term::Op { operands, .. } | Term::And(operands) | Term::Or(operands) => operands.clone(),
        Term::ListLiteral(elements) => elements.clone(),
        Term::As { operand, .. } | Term::InUnit { operand, .. } | Term::IsVeto(operand) => {
            vec![*operand]
        }
        Term::Choose { default, branches } => {
            let mut all = vec![*default];
            for (condition, body) in branches {
                all.push(*condition);
                all.push(*body);
            }
            all
        }
        Term::Map { list, body, .. }
        | Term::Fold { list, body, .. }
        | Term::Filter { list, body, .. }
        | Term::Sort { list, body, .. }
        | Term::Find { list, body, .. } => vec![*list, *body],
        Term::Top { list, count } => vec![*list, *count],
        Term::Append { left, right } => vec![*left, *right],
        Term::First(list) | Term::Last(list) => vec![*list],
        Term::Round { operand, step, .. } => {
            let mut all = vec![*operand];
            all.extend(step.iter().copied());
            all
        }
    }
}

/// Definitions that terms apply, directly: applications and instance lists.
fn applied(program: &Program, terms: Vec<TermId>) -> BTreeSet<DefId> {
    let mut found = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut work = terms;
    while let Some(term) = work.pop() {
        if !seen.insert(term) {
            continue;
        }
        match program.term(term) {
            Term::Apply { def: callee, .. } => {
                found.insert(*callee);
            }
            Term::Rows { def: owner, param } => {
                if let Type::List(element) = &program.def(*owner).params[*param].ty {
                    if let Type::Instance(row) = element.as_ref() {
                        found.insert(*row);
                    }
                }
            }
            _ => {}
        }
        work.extend(children(program.term(term)));
    }
    found
}

/// Definitions a definition applies, other than itself.
fn callees(program: &Program, def: DefId) -> BTreeSet<DefId> {
    let mut found = applied(program, def_terms(program, def));
    found.remove(&def);
    found
}

fn implicit_reads(program: &Program, terms: Vec<TermId>) -> BTreeSet<ImplicitId> {
    let mut reads = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut work = terms;
    while let Some(term) = work.pop() {
        if !seen.insert(term) {
            continue;
        }
        if let Term::Implicit(implicit) = program.term(term) {
            reads.insert(*implicit);
        }
        work.extend(children(program.term(term)));
    }
    reads
}

/// The implicit parameters a definition needs from outside (`CORE.md` 6.4): those
/// its own scope reads, directly or through what it applies, minus those it
/// provides; plus those its provider bindings read, which see the outer scope.
pub fn implicits(checked: &Checked) -> Vec<BTreeSet<ImplicitId>> {
    let program = &checked.program;
    let count = program.defs.len();
    struct Scope {
        reads: BTreeSet<ImplicitId>,
        calls: BTreeSet<DefId>,
    }
    let scope = |terms: Vec<TermId>, own: DefId| {
        let mut calls = applied(program, terms.clone());
        calls.remove(&own);
        Scope {
            reads: implicit_reads(program, terms),
            calls,
        }
    };
    let bodies: Vec<Scope> = (0..count)
        .map(|def| scope(body_terms(program, DefId(def)), DefId(def)))
        .collect();
    let providers: Vec<Scope> = (0..count)
        .map(|def| scope(provider_terms(program, DefId(def)), DefId(def)))
        .collect();
    let provided: Vec<BTreeSet<ImplicitId>> = program
        .defs
        .iter()
        .map(|def| {
            def.providers
                .iter()
                .map(|(implicit, _)| *implicit)
                .collect()
        })
        .collect();
    let closure = |part: &Scope, sets: &[BTreeSet<ImplicitId>]| {
        let mut needed = part.reads.clone();
        for callee in &part.calls {
            needed.extend(sets[callee.0].iter().copied());
        }
        for implicit in &part.reads {
            if let RootBinding::Global(root) = &program.implicits[implicit.0].root {
                if let Term::Apply { def: global, .. } = program.term(*root) {
                    needed.extend(sets[global.0].iter().copied());
                }
            }
        }
        needed
    };
    let mut sets: Vec<BTreeSet<ImplicitId>> = vec![BTreeSet::new(); count];
    loop {
        let mut changed = false;
        for def in 0..count {
            let mut next = closure(&bodies[def], &sets);
            for implicit in &provided[def] {
                next.remove(implicit);
            }
            next.extend(closure(&providers[def], &sets));
            if next != sets[def] {
                sets[def] = next;
                changed = true;
            }
        }
        if !changed {
            return sets;
        }
    }
}

fn join(path: &str, segment: &str) -> String {
    if path.is_empty() {
        segment.to_string()
    } else {
        format!("{path}.{segment}")
    }
}

/// The request keys a root accepts: its open parameters, lifted by path
/// (`CORE.md` 7.2). `*` stands for a row number; `**` for the rows of a self-list
/// at any depth below.
pub fn request_keys(checked: &Checked, root: DefId) -> Vec<String> {
    fn walk(
        program: &Program,
        def: DefId,
        prefix: &str,
        sealed: &BTreeSet<usize>,
        stack: &mut Vec<DefId>,
        out: &mut BTreeSet<String>,
    ) {
        stack.push(def);
        let decl = program.def(def);
        for (index, param) in decl.params.iter().enumerate() {
            if sealed.contains(&index) {
                continue;
            }
            let key = join(prefix, &param.name);
            out.insert(key.clone());
            if let Type::List(element) = &param.ty {
                if let Type::Instance(row) = element.as_ref() {
                    if stack.contains(row) {
                        out.insert(format!("{key}.**"));
                    } else {
                        walk(
                            program,
                            *row,
                            &format!("{key}.*"),
                            &BTreeSet::new(),
                            stack,
                            out,
                        );
                    }
                }
            }
        }
        for term in def_terms(program, def) {
            applications(program, term, prefix, stack, out);
        }
        stack.pop();
    }

    fn applications(
        program: &Program,
        term: TermId,
        prefix: &str,
        stack: &mut Vec<DefId>,
        out: &mut BTreeSet<String>,
    ) {
        match program.term(term) {
            Term::Apply {
                def, name, args, ..
            } => {
                let sealed = args.iter().map(|(index, _)| *index).collect();
                walk(program, *def, &join(prefix, name), &sealed, stack, out);
                for (_, arg) in args {
                    applications(program, *arg, prefix, stack, out);
                }
            }
            Term::Map { list, binder, body }
            | Term::Fold {
                list, binder, body, ..
            }
            | Term::Filter { list, binder, body }
            | Term::Sort {
                list, binder, body, ..
            }
            | Term::Find { list, binder, body } => {
                applications(program, *list, prefix, stack, out);
                let element = join(&join(prefix, &program.binders[binder.0]), "*");
                applications(program, *body, &element, stack, out);
            }
            other => {
                for child in children(other) {
                    applications(program, child, prefix, stack, out);
                }
            }
        }
    }

    let program = &checked.program;
    let mut out = BTreeSet::new();
    let mut stack = Vec::new();
    walk(program, root, "", &BTreeSet::new(), &mut stack, &mut out);
    for implicit in &implicits(checked)[root.0] {
        if let RootBinding::Global(binding) = &program.implicits[implicit.0].root {
            applications(program, *binding, "", &mut stack, &mut out);
        }
    }
    out.into_iter().collect()
}

/// The program as it reads at one version instant: every comparison of
/// `?effective` with a date literal is folded, and the branches it decides are
/// removed. Evaluating the result at that instant gives the same outcomes.
pub fn as_of(checked: &Checked, instant: &Date) -> Result<Checked, Vec<CoreError>> {
    let now = checked
        .program
        .implicits
        .iter()
        .position(|implicit| matches!(implicit.root, RootBinding::Effective))
        .map(ImplicitId);
    let request_zone = instant.offset_minutes.unwrap_or(0);
    let mut rewriter = Rewriter {
        builder: ProgramBuilder::from_program(checked.program.clone()),
        now,
        instant: instant.in_zone(request_zone),
        zone: request_zone,
        memo: HashMap::new(),
    };
    for def in 0..rewriter.builder.program().defs.len() {
        let def = DefId(def);
        for index in 0..rewriter.builder.program().def(def).results.len() {
            let body = rewriter.builder.program().result_body(def, index);
            let folded = rewriter.rewrite(body);
            rewriter.builder.program_mut().defs[def.0].results[index].body = Some(folded);
        }
        for index in 0..rewriter.builder.program().def(def).params.len() {
            if let Some(default) = rewriter.builder.program().def(def).params[index].default {
                let folded = rewriter.rewrite(default);
                rewriter.builder.program_mut().defs[def.0].params[index].default = Some(folded);
            }
            if let Some(origin) = rewriter.builder.program().def(def).params[index].origin {
                let folded = rewriter.rewrite(origin);
                rewriter.builder.program_mut().defs[def.0].params[index].origin = Some(folded);
            }
        }
        for index in 0..rewriter.builder.program().def(def).providers.len() {
            let binding = rewriter.builder.program().def(def).providers[index].1;
            let folded = rewriter.rewrite(binding);
            rewriter.builder.program_mut().defs[def.0].providers[index].1 = folded;
        }
    }
    for family in 0..rewriter.builder.program().families.len() {
        for unit in 0..rewriter.builder.program().families[family].units.len() {
            if let Scale::Term(term) = rewriter.builder.program().families[family].units[unit].1 {
                let folded = rewriter.rewrite(term);
                rewriter.builder.program_mut().families[family].units[unit].1 = Scale::Term(folded);
            }
        }
    }
    check(rewriter.builder.finish())
}

struct Rewriter {
    builder: ProgramBuilder,
    now: Option<ImplicitId>,
    instant: Date,
    /// The zone local dates are placed in: the instant's (`CORE.md` 3.4).
    zone: i32,
    memo: HashMap<TermId, TermId>,
}

impl Rewriter {
    fn literal_bool(&self, term: TermId) -> Option<bool> {
        match self.builder.program().term(term) {
            Term::Literal(Literal::Bool(value)) => Some(*value),
            _ => None,
        }
    }

    fn is_now(&self, term: TermId) -> bool {
        matches!(self.builder.program().term(term), Term::Implicit(id) if Some(*id) == self.now)
    }

    fn rewrite(&mut self, term: TermId) -> TermId {
        if let Some(done) = self.memo.get(&term) {
            return *done;
        }
        let span = self.builder.program().span(term);
        let original = self.builder.program().term(term).clone();
        let result = match original {
            Term::Op { op, operands } => {
                let operands: Vec<TermId> = operands
                    .iter()
                    .map(|operand| self.rewrite(*operand))
                    .collect();
                self.fold_op(op, operands, span)
            }
            Term::And(operands) | Term::Or(operands) => {
                let absorbing = matches!(self.builder.program().term(term), Term::Or(_));
                let operands: Vec<TermId> = operands
                    .iter()
                    .map(|operand| self.rewrite(*operand))
                    .collect();
                if operands
                    .iter()
                    .any(|operand| self.literal_bool(*operand) == Some(absorbing))
                {
                    self.builder
                        .term_at(Term::Literal(Literal::Bool(absorbing)), span)
                } else {
                    let live: Vec<TermId> = operands
                        .into_iter()
                        .filter(|operand| self.literal_bool(*operand) != Some(!absorbing))
                        .collect();
                    match live.as_slice() {
                        [] => self
                            .builder
                            .term_at(Term::Literal(Literal::Bool(!absorbing)), span),
                        [single] => *single,
                        _ => self.builder.term_at(
                            if absorbing {
                                Term::Or(live)
                            } else {
                                Term::And(live)
                            },
                            span,
                        ),
                    }
                }
            }
            Term::Choose { default, branches } => {
                let mut default = self.rewrite(default);
                let mut live = Vec::new();
                for (condition, body) in branches {
                    let condition = self.rewrite(condition);
                    let body = self.rewrite(body);
                    match self.literal_bool(condition) {
                        Some(false) => {}
                        Some(true) => {
                            default = body;
                            live.clear();
                        }
                        None => live.push((condition, body)),
                    }
                }
                if live.is_empty() {
                    default
                } else {
                    self.builder.term_at(
                        Term::Choose {
                            default,
                            branches: live,
                        },
                        span,
                    )
                }
            }
            other => {
                let rebuilt = self.rebuild(other);
                self.builder.term_at(rebuilt, span)
            }
        };
        self.memo.insert(term, result);
        result
    }

    fn fold_op(
        &mut self,
        op: Op,
        operands: Vec<TermId>,
        span: Option<super::term::CoreSpan>,
    ) -> TermId {
        let date = |rewriter: &Self, term: TermId| match rewriter.builder.program().term(term) {
            Term::Literal(Literal::Date(date)) => Some(date.in_zone(rewriter.zone)),
            _ => None,
        };
        if let [left, right] = operands.as_slice() {
            let values = if self.is_now(*left) {
                date(self, *right)
                    .map(|date| [Value::Date(self.instant.clone()), Value::Date(date)])
            } else if self.is_now(*right) {
                date(self, *left).map(|date| [Value::Date(date), Value::Date(self.instant.clone())])
            } else {
                None
            };
            if let Some(values) = values {
                if let Outcome::Val(Value::Bool(value)) = prim::apply(op, &values) {
                    return self
                        .builder
                        .term_at(Term::Literal(Literal::Bool(value)), span);
                }
            }
        }
        if let (Op::Not, [operand]) = (op, operands.as_slice()) {
            if let Some(value) = self.literal_bool(*operand) {
                return self
                    .builder
                    .term_at(Term::Literal(Literal::Bool(!value)), span);
            }
        }
        self.builder.term_at(Term::Op { op, operands }, span)
    }

    fn rebuild(&mut self, term: Term) -> Term {
        match term {
            Term::MeasureLiteral {
                magnitude,
                family,
                unit,
                owner,
            } => Term::MeasureLiteral {
                magnitude,
                family,
                unit,
                owner: match owner {
                    UnitOwner::Term(owner) => UnitOwner::Term(self.rewrite(owner)),
                    other => other,
                },
            },
            Term::Project { record, field } => Term::Project {
                record: self.rewrite(record),
                field,
            },
            Term::Apply {
                def,
                name,
                args,
                provides,
            } => Term::Apply {
                def,
                name,
                args: args
                    .into_iter()
                    .map(|(index, arg)| (index, self.rewrite(arg)))
                    .collect(),
                provides: provides
                    .into_iter()
                    .map(|(implicit, binding)| (implicit, self.rewrite(binding)))
                    .collect(),
            },
            Term::Select { key, candidates } => Term::Select {
                key: self.rewrite(key),
                candidates: candidates
                    .into_iter()
                    .map(|(start, candidate)| (start, self.rewrite(candidate)))
                    .collect(),
            },
            Term::ListLiteral(elements) => Term::ListLiteral(
                elements
                    .into_iter()
                    .map(|element| self.rewrite(element))
                    .collect(),
            ),
            Term::As {
                operand,
                family,
                unit,
            } => Term::As {
                operand: self.rewrite(operand),
                family,
                unit,
            },
            Term::InUnit {
                operand,
                family,
                unit,
            } => Term::InUnit {
                operand: self.rewrite(operand),
                family,
                unit,
            },
            Term::IsVeto(operand) => Term::IsVeto(self.rewrite(operand)),
            Term::Map { list, binder, body } => Term::Map {
                list: self.rewrite(list),
                binder,
                body: self.rewrite(body),
            },
            Term::Fold {
                kind,
                list,
                binder,
                body,
            } => Term::Fold {
                kind,
                list: self.rewrite(list),
                binder,
                body: self.rewrite(body),
            },
            Term::Filter { list, binder, body } => Term::Filter {
                list: self.rewrite(list),
                binder,
                body: self.rewrite(body),
            },
            Term::First(list) => Term::First(self.rewrite(list)),
            Term::Sort {
                list,
                binder,
                body,
                descending,
            } => Term::Sort {
                list: self.rewrite(list),
                binder,
                body: self.rewrite(body),
                descending,
            },
            Term::Top { list, count } => Term::Top {
                list: self.rewrite(list),
                count: self.rewrite(count),
            },
            Term::Find { list, binder, body } => Term::Find {
                list: self.rewrite(list),
                binder,
                body: self.rewrite(body),
            },
            Term::Append { left, right } => Term::Append {
                left: self.rewrite(left),
                right: self.rewrite(right),
            },
            Term::Round {
                mode,
                operand,
                step,
            } => Term::Round {
                mode,
                operand: self.rewrite(operand),
                step: step.map(|step| self.rewrite(step)),
            },
            Term::Last(list) => Term::Last(self.rewrite(list)),
            leaf @ (Term::Literal(_)
            | Term::EmptyList(_)
            | Term::Veto(_)
            | Term::Param { .. }
            | Term::Result { .. }
            | Term::Bound(_)
            | Term::Implicit(_)
            | Term::Rows { .. }) => leaf,
            Term::Op { .. } | Term::And(_) | Term::Or(_) | Term::Choose { .. } => {
                unreachable!("BUG: handled by rewrite")
            }
        }
    }
}

/// A term reads `?effective` other than by comparing it with a value that does
/// not depend on it: its outcome can change continuously (`CORE.md` 10.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Continuous {
    pub term: TermId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Segment {
    pub from: Date,
    pub to: Date,
    /// The root's results anywhere in the segment.
    pub results: Vec<RuleReport>,
}

/// Terms a root can reach: its own terms, and those of every definition it applies.
fn reachable_terms(program: &Program, root: DefId) -> BTreeSet<TermId> {
    let mut defs = BTreeSet::from([root]);
    let mut work = vec![root];
    while let Some(def) = work.pop() {
        for callee in callees(program, def) {
            if defs.insert(callee) {
                work.push(callee);
            }
        }
    }
    let mut terms = BTreeSet::new();
    let mut pending: Vec<TermId> = defs
        .iter()
        .flat_map(|def| def_terms(program, *def))
        .collect();
    for implicit in &program.implicits {
        if let RootBinding::Global(binding) = &implicit.root {
            pending.push(*binding);
        }
    }
    for family in &program.families {
        for (_, scale) in &family.units {
            if let Scale::Term(term) = scale {
                pending.push(*term);
            }
        }
    }
    while let Some(term) = pending.pop() {
        if terms.insert(term) {
            pending.extend(children(program.term(term)));
        }
    }
    terms
}

fn continuous_use(program: &Program, root: DefId) -> Option<Continuous> {
    let now = program
        .implicits
        .iter()
        .position(|implicit| matches!(implicit.root, RootBinding::Effective))
        .map(ImplicitId)?;
    let reads_now = |term: TermId| matches!(program.term(term), Term::Implicit(id) if *id == now);
    let terms = reachable_terms(program, root);
    let depends_on_now = |term: TermId| {
        let mut seen = BTreeSet::new();
        let mut work = vec![term];
        while let Some(term) = work.pop() {
            if !seen.insert(term) {
                continue;
            }
            if reads_now(term) {
                return true;
            }
            work.extend(children(program.term(term)));
        }
        false
    };
    // A result or default that is `?effective` itself hands time on as a value.
    if let Some(term) = (0..program.defs.len())
        .flat_map(|def| def_terms(program, DefId(def)))
        .find(|term| terms.contains(term) && reads_now(*term))
    {
        return Some(Continuous { term });
    }
    for term in &terms {
        let node = program.term(*term);
        let operands = children(node);
        let comparison = matches!(
            node,
            Term::Op {
                op: Op::Gt | Op::Lt | Op::Ge | Op::Le | Op::Is | Op::IsNot,
                ..
            }
        );
        for (position, operand) in operands.iter().enumerate() {
            if !reads_now(*operand) {
                continue;
            }
            if !comparison {
                return Some(Continuous { term: *term });
            }
            let other = operands[1 - position];
            if depends_on_now(other) {
                return Some(Continuous { term: *term });
            }
        }
    }
    None
}

fn after(instant: &Date) -> Date {
    instant
        .plus_microsecond()
        .expect("BUG: a boundary is a date that compared as a value")
}

fn earlier(a: &Date, b: &Date) -> bool {
    prim::compare(&Value::Date(a.clone()), &Value::Date(b.clone()))
        .expect("BUG: segment boundaries are valid dates")
        == std::cmp::Ordering::Less
}

/// Splits `[from, to)` of the version instant where the root's outcomes may
/// change because they read `?effective`. `?now` stays the request's date. Within a
/// segment every comparison with `?effective` keeps its value, so the evaluation
/// at the segment's start holds for the whole segment.
pub fn segments(
    checked: &Checked,
    root: DefId,
    request: &Request,
    from: &Date,
    to: &Date,
) -> Result<Vec<Segment>, Continuous> {
    if let Some(continuous) = continuous_use(&checked.program, root) {
        return Err(continuous);
    }
    let request_zone = request.now.offset_minutes.unwrap_or(0);
    let to = &to.in_zone(request_zone);
    let mut segments = Vec::new();
    let mut start = from.in_zone(request_zone);
    while earlier(&start, to) {
        let (evaluation, reads) = evaluate_reading_time(checked, root, request, &start);
        let next = reads
            .into_iter()
            .map(|read| if read.after { after(&read.at) } else { read.at })
            .filter(|boundary| earlier(&start, boundary))
            .min_by(|a, b| {
                prim::compare(&Value::Date(a.clone()), &Value::Date(b.clone()))
                    .expect("BUG: segment boundaries are valid dates")
            });
        let end = match next {
            Some(boundary) if earlier(&boundary, to) => boundary,
            _ => to.clone(),
        };
        segments.push(Segment {
            from: start,
            to: end.clone(),
            results: evaluation.results,
        });
        start = end;
    }
    Ok(segments)
}
