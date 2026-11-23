//! Static semantics (`CORE.md` section 6): the one cycle check, typing, and
//! constant folding.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::prim;
use super::query::{children, type_name};
use super::term::{
    BinderId, CoreSpan, DefId, Dimension, FamilyId, FoldKind, Literal, Op, Predicate, Program,
    Scale, Term, TermId, Type, UnitOwner,
};
use super::value::{Outcome, Value};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoreErrorKind {
    Cycle(Vec<String>),
    Type(String),
    ConstantVeto(String),
    DeclaredTypeRequired(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoreError {
    pub kind: CoreErrorKind,
    pub span: Option<CoreSpan>,
}

impl std::fmt::Display for CoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(span) = self.span {
            write!(f, "{span}: ")?;
        }
        match &self.kind {
            CoreErrorKind::Cycle(members) => write!(f, "cycle: {}", members.join(" -> ")),
            CoreErrorKind::Type(message) => write!(f, "type error: {message}"),
            CoreErrorKind::ConstantVeto(message) => write!(f, "constant has no value: {message}"),
            CoreErrorKind::DeclaredTypeRequired(field) => {
                write!(
                    f,
                    "'{field}' is read through a self-list and needs a declared type"
                )
            }
        }
    }
}

/// A program accepted by the static semantics.
pub struct Checked {
    pub program: Program,
    /// The static type of every typed term.
    pub types: HashMap<TermId, Type>,
    pub result_types: HashMap<(DefId, usize), Type>,
    /// The origin of every typed term whose type holds a measure and that can have a
    /// value (`CORE.md` 6.3), and of every `in` that sizes a value of another family,
    /// an intermediate or a date span by its target's scope origin.
    pub origins: HashMap<TermId, Origin>,
}

/// Which instance sizes the values of a measure term (`CORE.md` 3.3, 6.3).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Origin {
    /// `·`: a static family; no instance is needed.
    Static,
    /// `one(π)`: every value of the term is sized by the instance `π` evaluates to.
    One(Sizer),
    /// `several`: no single instance is known.
    Several,
}

/// `π` of `one(π)`: the instance evaluating the term or a term of its scope, then
/// the fields projected from it, outermost last.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Sizer {
    pub base: SizerBase,
    pub fields: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SizerBase {
    /// `self`.
    Instance,
    Term(TermId),
}

impl Sizer {
    fn instance() -> Self {
        Sizer {
            base: SizerBase::Instance,
            fields: Vec::new(),
        }
    }

    /// The sizer a term denotes: a chain of projections from its innermost record.
    fn of_term(program: &Program, term: TermId) -> Self {
        let mut fields = Vec::new();
        let mut base = term;
        while let Term::Project { record, field } = program.term(base) {
            fields.push(field.clone());
            base = *record;
        }
        fields.reverse();
        Sizer {
            base: SizerBase::Term(base),
            fields,
        }
    }
}

/// The family of the measures a value of `ty` holds: directly, or as the ends of a
/// range or the elements of a list.
pub fn measure_family(ty: &Type) -> Option<FamilyId> {
    match ty {
        Type::Measure(family) => Some(*family),
        Type::Range(element) | Type::List(element) => measure_family(element),
        _ => None,
    }
}

/// The dimension of a scalar type: a family's, an intermediate's, or the empty one of
/// a number or a ratio (`CORE.md` 4.2).
fn dimension_of(program: &Program, ty: &Type) -> Option<Dimension> {
    match ty {
        Type::Measure(family) => Some(program.families[family.0].dimension.clone()),
        Type::Dim(dimension) => Some(dimension.clone()),
        Type::Number | Type::Ratio => Some(Dimension::new()),
        _ => None,
    }
}

/// Whether an operation on operands of these types is typed by dimension: a product,
/// quotient or power of measures (`CORE.md` 4.2). Scaling a measure by a number or a
/// ratio, and a quotient of one family, are not.
pub fn is_product(op: Op, types: &[Type]) -> bool {
    let dimensional = |ty: &Type| matches!(ty, Type::Measure(_) | Type::Dim(_));
    match (op, types) {
        (Op::Mul, [left, right]) => dimensional(left) && dimensional(right),
        (Op::Div, [Type::Measure(left), Type::Measure(right)]) => left != right,
        (Op::Div, [left, right]) => {
            dimensional(right) && (dimensional(left) || *left == Type::Number)
        }
        (Op::Pow, [base, _]) => dimensional(base),
        _ => false,
    }
}

/// `+`, `-`, `choose` and lists: equal origins keep it, different ones give `several`.
/// A term with no measure value adds nothing.
fn join(left: Option<Origin>, right: Option<Origin>) -> Option<Origin> {
    match (left, right) {
        (None, other) | (other, None) => other,
        (Some(left), Some(right)) if left == right => Some(left),
        _ => Some(Origin::Several),
    }
}

fn mentions(program: &Program, term: TermId, binder: BinderId) -> bool {
    let mut work = vec![term];
    while let Some(term) = work.pop() {
        match program.term(term) {
            Term::Bound(bound) if *bound == binder => return true,
            other => work.extend(children(other)),
        }
    }
    false
}

/// Whether `body` applies `owner`: a `uses` instance, possibly selected among versions.
fn applies(program: &Program, body: TermId, owner: DefId) -> bool {
    match program.term(body) {
        Term::Apply { def, .. } => *def == owner,
        Term::Select { candidates, .. } => candidates
            .iter()
            .all(|(_, candidate)| applies(program, *candidate, owner)),
        _ => false,
    }
}

/// A node of the dependency graph (`CORE.md` 6.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Node {
    Param(DefId, usize),
    Result(DefId, usize),
    Def(DefId),
}

pub fn check(program: Program) -> Result<Checked, Vec<CoreError>> {
    let graph = Graph::build(&program);
    let (order, cycles) = graph.strongly_connected();
    if !cycles.is_empty() {
        return Err(cycles
            .into_iter()
            .map(|members| CoreError {
                span: graph.span_of(&program, members[0]),
                kind: CoreErrorKind::Cycle(
                    members
                        .iter()
                        .map(|node| node_name(&program, *node))
                        .collect(),
                ),
            })
            .collect());
    }
    let mut typer = Typer::new(&program);
    typer.visible = visible_families(&program, &graph);
    let mut errors = Vec::new();
    // A node whose dependency failed is not typed: its error would only repeat the cause.
    let mut failed = BTreeSet::new();
    for node in order {
        if graph.edges[&node]
            .iter()
            .any(|dependency| failed.contains(dependency))
        {
            failed.insert(node);
            continue;
        }
        if let Err(error) = typer.node(node) {
            errors.push(error);
            failed.insert(node);
        }
    }
    if errors.is_empty() {
        for (index, family) in program.families.iter().enumerate() {
            for (unit, scale) in &family.units {
                if let Scale::Term(term) = scale {
                    // A scale is a term of the owner definition.
                    typer.current = Some(family.owner);
                    match typer.type_of(*term) {
                        Ok(Type::Number) => {}
                        Ok(other) => errors.push(typer.error(
                            *term,
                            format!(
                                "scale of unit '{unit}' of family {index} is {other}, not number"
                            ),
                        )),
                        Err(error) => errors.push(error),
                    }
                }
            }
        }
    }
    if errors.is_empty() {
        let types = typer.memo;
        let result_types = typer.result_types;
        let origins = typer.origins;
        Ok(Checked {
            program,
            types,
            result_types,
            origins,
        })
    } else {
        Err(errors)
    }
}

pub fn node_name(program: &Program, node: Node) -> String {
    match node {
        Node::Param(def, index) => {
            let def = program.def(def);
            format!("{}.{}", def.name, def.params[index].name)
        }
        Node::Result(def, index) => {
            let def = program.def(def);
            format!("{}.{}", def.name, def.results[index].name)
        }
        Node::Def(def) => program.def(def).name.clone(),
    }
}

/// The one dependency graph: the cycle check and the dependency queries read it.
pub struct Graph {
    nodes: Vec<Node>,
    pub edges: BTreeMap<Node, BTreeSet<Node>>,
}

impl Graph {
    pub fn build(program: &Program) -> Self {
        let mut nodes = Vec::new();
        let mut edges: BTreeMap<Node, BTreeSet<Node>> = BTreeMap::new();
        for (d, def) in program.defs.iter().enumerate() {
            let def_id = DefId(d);
            let mut items = BTreeSet::new();
            for (index, param) in def.params.iter().enumerate() {
                let node = Node::Param(def_id, index);
                items.insert(node);
                let mut refs = BTreeSet::new();
                if let Some(default) = param.default {
                    collect(program, def_id, default, &mut refs);
                }
                if let Some(origin) = param.origin {
                    collect(program, def_id, origin, &mut refs);
                }
                for predicate in &param.predicates {
                    for term in predicate_terms(predicate) {
                        collect(program, def_id, term, &mut refs);
                    }
                }
                nodes.push(node);
                edges.insert(node, refs);
            }
            for index in 0..def.results.len() {
                let node = Node::Result(def_id, index);
                items.insert(node);
                let mut refs = BTreeSet::new();
                collect(
                    program,
                    def_id,
                    program.result_body(def_id, index),
                    &mut refs,
                );
                nodes.push(node);
                edges.insert(node, refs);
            }
            let mut def_refs = items;
            for (_, provider) in &def.providers {
                collect(program, def_id, *provider, &mut def_refs);
            }
            nodes.push(Node::Def(def_id));
            edges.insert(Node::Def(def_id), def_refs);
        }
        // A literal sized by the instance whose parameter it binds reads that unit's
        // scale in the callee: the bound parameter depends on the scale.
        for term in &program.terms {
            let Term::Apply {
                def: callee, args, ..
            } = term
            else {
                continue;
            };
            for (index, arg) in args {
                for leaf in callee_sized_literals(program, *arg) {
                    let Term::MeasureLiteral { family, unit, .. } = program.term(leaf) else {
                        unreachable!("BUG: a callee-sized leaf is a measure literal");
                    };
                    if let Scale::Term(scale) = &program.families[family.0].units[*unit].1 {
                        let mut refs = BTreeSet::new();
                        collect(program, *callee, *scale, &mut refs);
                        edges
                            .get_mut(&Node::Param(*callee, *index))
                            .expect("BUG: every parameter is a node")
                            .extend(refs);
                    }
                }
            }
        }
        Graph { nodes, edges }
    }

    fn span_of(&self, program: &Program, node: Node) -> Option<CoreSpan> {
        match node {
            Node::Param(def, index) => program.def(def).params[index]
                .default
                .and_then(|term| program.span(term)),
            Node::Result(def, index) => program.span(program.result_body(def, index)),
            Node::Def(_) => None,
        }
    }

    /// Tarjan's algorithm. Returns nodes with dependencies first, and every cycle.
    fn strongly_connected(&self) -> (Vec<Node>, Vec<Vec<Node>>) {
        struct State {
            index: usize,
            indices: HashMap<Node, usize>,
            lowlink: HashMap<Node, usize>,
            stack: Vec<Node>,
            on_stack: BTreeSet<Node>,
            order: Vec<Node>,
            cycles: Vec<Vec<Node>>,
        }
        fn visit(graph: &Graph, node: Node, state: &mut State) {
            state.indices.insert(node, state.index);
            state.lowlink.insert(node, state.index);
            state.index += 1;
            state.stack.push(node);
            state.on_stack.insert(node);
            let successors = graph.edges[&node].clone();
            for next in &successors {
                if !state.indices.contains_key(next) {
                    visit(graph, *next, state);
                    let low = state.lowlink[&node].min(state.lowlink[next]);
                    state.lowlink.insert(node, low);
                } else if state.on_stack.contains(next) {
                    let low = state.lowlink[&node].min(state.indices[next]);
                    state.lowlink.insert(node, low);
                }
            }
            if state.lowlink[&node] == state.indices[&node] {
                let mut component = Vec::new();
                loop {
                    let member = state
                        .stack
                        .pop()
                        .expect("BUG: Tarjan stack holds the component");
                    state.on_stack.remove(&member);
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                let self_loop = successors.contains(&node);
                if component.len() > 1 || self_loop {
                    component.sort();
                    state.cycles.push(component.clone());
                }
                state.order.extend(component);
            }
        }
        let mut state = State {
            index: 0,
            indices: HashMap::new(),
            lowlink: HashMap::new(),
            stack: Vec::new(),
            on_stack: BTreeSet::new(),
            order: Vec::new(),
            cycles: Vec::new(),
        };
        for node in &self.nodes {
            if !state.indices.contains_key(node) {
                visit(self, *node, &mut state);
            }
        }
        (state.order, state.cycles)
    }
}

fn predicate_terms(predicate: &Predicate) -> Vec<TermId> {
    match predicate {
        Predicate::Minimum(term) | Predicate::Maximum(term) => vec![*term],
        Predicate::Options(terms) => terms.clone(),
    }
}

/// Collects the graph nodes a term of definition `def` depends on.
fn collect(program: &Program, def: DefId, term: TermId, refs: &mut BTreeSet<Node>) {
    let mut seen = BTreeSet::new();
    let mut work = vec![term];
    while let Some(term) = work.pop() {
        if !seen.insert(term) {
            continue;
        }
        match program.term(term) {
            Term::Literal(_) | Term::Veto(_) | Term::Bound(_) | Term::EmptyList(_) => {}
            Term::MeasureLiteral {
                family,
                unit,
                owner,
                ..
            } => {
                let family_decl = &program.families[family.0];
                match owner {
                    UnitOwner::Term(owner) => work.push(*owner),
                    UnitOwner::Scope => {
                        if let Scale::Term(scale) = &family_decl.units[*unit].1 {
                            work.push(*scale);
                        }
                    }
                    // Read in the callee's frame; `Graph::build` adds its edges.
                    UnitOwner::Callee => {}
                }
            }
            Term::Param { def, index } => {
                refs.insert(Node::Param(*def, *index));
            }
            Term::Result { def, index } => {
                refs.insert(Node::Result(*def, *index));
            }
            Term::Implicit(implicit) => {
                if let super::term::RootBinding::Global(root) = &program.implicits[implicit.0].root
                {
                    work.push(*root);
                }
            }
            Term::Apply {
                def: callee,
                args,
                provides,
                ..
            } => {
                refs.insert(Node::Def(*callee));
                work.extend(args.iter().map(|(_, arg)| *arg));
                work.extend(provides.iter().map(|(_, binding)| *binding));
            }
            Term::Select { key, candidates } => {
                work.push(*key);
                work.extend(candidates.iter().map(|(_, candidate)| *candidate));
            }
            Term::Rows { def: owner, param } => {
                refs.insert(Node::Param(*owner, *param));
                if let Type::List(element) = &program.def(*owner).params[*param].ty {
                    if let Type::Instance(row_def) = element.as_ref() {
                        if *row_def != def {
                            refs.insert(Node::Def(*row_def));
                        }
                    }
                }
            }
            Term::Project { record, .. } => work.push(*record),
            Term::Op { operands, .. } | Term::And(operands) | Term::Or(operands) => {
                work.extend(operands.iter().copied());
            }
            Term::ListLiteral(elements) => work.extend(elements.iter().copied()),
            Term::As { operand, .. } | Term::InUnit { operand, .. } | Term::IsVeto(operand) => {
                work.push(*operand);
            }
            Term::Choose { default, branches } => {
                work.push(*default);
                for (condition, body) in branches {
                    work.push(*condition);
                    work.push(*body);
                }
            }
            Term::Map { list, body, .. }
            | Term::Fold { list, body, .. }
            | Term::Filter { list, body, .. }
            | Term::Sort { list, body, .. }
            | Term::Find { list, body, .. } => {
                work.push(*list);
                work.push(*body);
            }
            Term::Top { list, count } => {
                work.push(*list);
                work.push(*count);
            }
            Term::Append { left, right } => {
                work.push(*left);
                work.push(*right);
            }
            Term::First(list) | Term::Last(list) => work.push(*list),
            Term::Round { operand, step, .. } => {
                work.push(*operand);
                work.extend(step.iter().copied());
            }
        }
    }
}

const INTERMEDIATE: &str = "a product of measures whose dimension no named type in scope has can only be multiplied, divided, raised to a power or converted with `as` or `in`";

struct Typer<'a> {
    program: &'a Program,
    /// The definition whose terms are being typed.
    current: Option<DefId>,
    /// The unit families each definition sees: its own and those of the definitions it applies.
    visible: HashMap<DefId, Vec<FamilyId>>,
    result_types: HashMap<(DefId, usize), Type>,
    binder_types: HashMap<BinderId, Type>,
    memo: HashMap<TermId, Type>,
    origins: HashMap<TermId, Origin>,
    result_origins: HashMap<(DefId, usize), Option<Origin>>,
    binder_origins: HashMap<BinderId, Option<Origin>>,
}

fn unify(left: &Type, right: &Type) -> Option<Type> {
    match (left, right) {
        (Type::Never, other) | (other, Type::Never) => Some(other.clone()),
        (Type::List(a), Type::List(b)) => unify(a, b).map(|t| Type::List(Box::new(t))),
        (a, b) if a == b => Some(a.clone()),
        _ => None,
    }
}

impl<'a> Typer<'a> {
    fn new(program: &'a Program) -> Self {
        Typer {
            program,
            current: None,
            visible: HashMap::new(),
            result_types: HashMap::new(),
            binder_types: HashMap::new(),
            memo: HashMap::new(),
            origins: HashMap::new(),
            result_origins: HashMap::new(),
            binder_origins: HashMap::new(),
        }
    }

    fn error(&self, term: TermId, message: String) -> CoreError {
        CoreError {
            kind: CoreErrorKind::Type(message),
            span: self.program.span(term),
        }
    }

    fn node(&mut self, node: Node) -> Result<(), CoreError> {
        self.current = match node {
            Node::Param(def, _) | Node::Result(def, _) | Node::Def(def) => Some(def),
        };
        match node {
            Node::Def(_) => Ok(()),
            Node::Param(def, index) => {
                let param = &self.program.def(def).params[index];
                if let Some(origin) = param.origin {
                    self.type_of(origin)?;
                }
                let origin = self.param_origin(def, index, param.term)?;
                // The parameter's own term is evaluated for a report or a projection.
                if let Some(origin) = &origin {
                    self.origins.insert(param.term, origin.clone());
                }
                if let Some(default) = param.default {
                    let ty = self.type_of(default)?;
                    if unify(&ty, &param.ty).is_none() {
                        return Err(self.error(
                            default,
                            format!("default of '{}' is {ty}, expected {}", param.name, param.ty),
                        ));
                    }
                    self.fits_origin(default, &param.name, origin)?;
                    self.constant_refinement(default, &param.predicates)?;
                }
                for predicate in &param.predicates {
                    for term in predicate_terms(predicate) {
                        let ty = self.type_of(term)?;
                        if unify(&ty, &param.ty).is_none() {
                            return Err(self.error(
                                term,
                                format!(
                                    "refinement of '{}' is {ty}, expected {}",
                                    param.name, param.ty
                                ),
                            ));
                        }
                    }
                }
                Ok(())
            }
            Node::Result(def, index) => {
                let decl = &self.program.def(def).results[index];
                let body = self.program.result_body(def, index);
                let ty = self.type_of(body)?;
                let ty = match &decl.declared {
                    Some(declared) => unify(&ty, declared).ok_or_else(|| {
                        self.error(
                            body,
                            format!("'{}' is {ty}, declared {declared}", decl.name),
                        )
                    })?,
                    None => ty,
                };
                if let Type::Dim(_) = ty {
                    return Err(
                        self.error(body, format!("'{}' is {ty}: {INTERMEDIATE}", decl.name))
                    );
                }
                let origin = self.origins.get(&body).cloned();
                // The result's own term is evaluated for a report or a projection.
                if let Some(origin) = &origin {
                    self.origins.insert(decl.term, origin.clone());
                }
                self.result_origins.insert((def, index), origin);
                self.result_types.insert((def, index), ty);
                Ok(())
            }
        }
    }

    fn constant_refinement(
        &self,
        default: TermId,
        predicates: &[Predicate],
    ) -> Result<(), CoreError> {
        let Some(value) = literal_value(self.program, default) else {
            return Ok(());
        };
        for predicate in predicates {
            let holds = match predicate {
                Predicate::Minimum(bound) | Predicate::Maximum(bound) => {
                    let Some(bound_value) = literal_value(self.program, *bound) else {
                        continue;
                    };
                    let ordering =
                        prim::compare(&value, &bound_value).map_err(|message| CoreError {
                            kind: CoreErrorKind::ConstantVeto(message),
                            span: self.program.span(default),
                        })?;
                    if matches!(predicate, Predicate::Minimum(_)) {
                        ordering != std::cmp::Ordering::Less
                    } else {
                        ordering != std::cmp::Ordering::Greater
                    }
                }
                Predicate::Options(options) => {
                    let mut any = false;
                    for option in options {
                        if let Some(option_value) = literal_value(self.program, *option) {
                            any |= prim::equal(&value, &option_value).map_err(|message| {
                                CoreError {
                                    kind: CoreErrorKind::ConstantVeto(message),
                                    span: self.program.span(default),
                                }
                            })?;
                        } else {
                            any = true;
                        }
                    }
                    any
                }
            };
            if !holds {
                return Err(CoreError {
                    kind: CoreErrorKind::ConstantVeto(
                        "the default violates its refinement".to_string(),
                    ),
                    span: self.program.span(default),
                });
            }
        }
        Ok(())
    }

    fn field_type(&self, def: DefId, field: &str, at: TermId) -> Result<Type, CoreError> {
        let decl = self.program.def(def);
        if let Some(param) = decl.params.iter().find(|param| param.name == field) {
            return Ok(param.ty.clone());
        }
        let Some(index) = decl.results.iter().position(|result| result.name == field) else {
            return Err(self.error(at, format!("'{}' has no field '{field}'", decl.name)));
        };
        if let Some(ty) = self.result_types.get(&(def, index)) {
            return Ok(ty.clone());
        }
        decl.results[index]
            .declared
            .clone()
            .ok_or_else(|| CoreError {
                kind: CoreErrorKind::DeclaredTypeRequired(format!("{}.{field}", decl.name)),
                span: self.program.span(at),
            })
    }

    /// The type of a product, quotient or power typed by dimension (`CORE.md` 4.2): a
    /// number for the empty dimension, the one named family in scope with the dimension,
    /// or else an intermediate.
    fn product_type(
        &self,
        term: TermId,
        op: Op,
        operands: &[TermId],
        types: &[Type],
    ) -> Result<Type, CoreError> {
        let program = self.program;
        let dimension_or_error = |ty: &Type| {
            dimension_of(program, ty).ok_or_else(|| self.error(term, format!("{op:?} on {ty}")))
        };
        let scale = |dimension: &mut Dimension, other: &Dimension, factor: i32| {
            for (base, exponent) in other {
                let entry = dimension.entry(*base).or_insert(0);
                *entry += factor * exponent;
                if *entry == 0 {
                    dimension.remove(base);
                }
            }
        };
        let mut dimension = dimension_or_error(&types[0])?;
        match op {
            Op::Mul | Op::Div => {
                let right = dimension_or_error(&types[1])?;
                scale(&mut dimension, &right, if op == Op::Mul { 1 } else { -1 });
            }
            Op::Pow => {
                let Some(exponent) = integer_literal(program, operands[1]) else {
                    return Err(self.error(
                        operands[1],
                        "a power of a measure needs an integer literal exponent".to_string(),
                    ));
                };
                let base = std::mem::take(&mut dimension);
                scale(&mut dimension, &base, exponent);
            }
            _ => unreachable!("BUG: {op:?} is not typed by dimension"),
        }
        if dimension.is_empty() {
            return Ok(Type::Number);
        }
        let current = self
            .current
            .expect("BUG: terms are typed within a definition");
        let candidates: Vec<FamilyId> = self.visible[&current]
            .iter()
            .copied()
            .filter(|family| program.families[family.0].dimension == dimension)
            .collect();
        match candidates.as_slice() {
            [family] => Ok(Type::Measure(*family)),
            [] => Ok(Type::Dim(dimension)),
            _ => Err(self.error(
                term,
                "a product of measures matches more than one named type in scope".to_string(),
            )),
        }
    }

    fn type_of(&mut self, term: TermId) -> Result<Type, CoreError> {
        if let Some(ty) = self.memo.get(&term) {
            return Ok(ty.clone());
        }
        let ty = self.infer(term)?;
        self.intermediates_in_products(term)?;
        if let Some(origin) = self.origin(term, &ty)? {
            if let (Type::Measure(family), Origin::Several) = (&ty, &origin) {
                if self.program.families[family.0]
                    .first_literal_unit()
                    .is_none()
                {
                    return Err(self.error(
                        term,
                        format!(
                            "a {} from several instances has no unit to be shown in: none of its units has a literal scale",
                            type_name(self.program, &ty)
                        ),
                    ));
                }
            }
            self.origins.insert(term, origin);
        }
        self.memo.insert(term, ty.clone());
        Ok(ty)
    }

    /// `dim(d)` is only an operand of `*`, `/`, `^`, `as` and `in` (`CORE.md` 4.2).
    fn intermediates_in_products(&self, term: TermId) -> Result<(), CoreError> {
        let program = self.program;
        if matches!(
            program.term(term),
            Term::Op {
                op: Op::Mul | Op::Div | Op::Pow,
                ..
            } | Term::As { .. }
                | Term::InUnit { .. }
        ) {
            return Ok(());
        }
        for child in children(program.term(term)) {
            if let Some(ty @ Type::Dim(_)) = self.memo.get(&child) {
                return Err(self.error(child, format!("this is {ty}: {INTERMEDIATE}")));
            }
        }
        Ok(())
    }

    /// The scope origin of `family` in the current definition (`CORE.md` 6.3): `self`
    /// when it owns the family, the one `uses` instance that owns it, `·` for a static
    /// family, and otherwise `several`.
    fn scope_origin(&self, family: FamilyId) -> Origin {
        let program = self.program;
        let decl = &program.families[family.0];
        if decl.is_static() {
            return Origin::Static;
        }
        let current = self
            .current
            .expect("BUG: terms are typed within a definition");
        if decl.owner == current {
            return Origin::One(Sizer::instance());
        }
        let instances: Vec<TermId> = program
            .def(current)
            .results
            .iter()
            .enumerate()
            .filter(|(index, _)| applies(program, program.result_body(current, *index), decl.owner))
            .map(|(_, result)| result.term)
            .collect();
        match instances.as_slice() {
            [instance] => Origin::One(Sizer {
                base: SizerBase::Term(*instance),
                fields: Vec::new(),
            }),
            _ => Origin::Several,
        }
    }

    /// The origin of a parameter, in its own definition (`CORE.md` 6.3).
    fn param_origin(
        &self,
        def: DefId,
        index: usize,
        at: TermId,
    ) -> Result<Option<Origin>, CoreError> {
        let program = self.program;
        let param = &program.def(def).params[index];
        let Some(family) = measure_family(&param.ty) else {
            return Ok(None);
        };
        let decl = &program.families[family.0];
        if decl.is_static() {
            return Ok(Some(Origin::Static));
        }
        if decl.owner == def {
            return Ok(Some(Origin::One(Sizer::instance())));
        }
        match param.origin {
            Some(origin) => Ok(Some(Origin::One(Sizer::of_term(program, origin)))),
            None => Err(self.error(
                at,
                format!(
                    "'{}' is a {} owned by '{}', whose scales are dynamic: its type must be named through the uses instance that sizes it",
                    param.name,
                    type_name(program, &param.ty),
                    program.def(decl.owner).name
                ),
            )),
        }
    }

    /// The origin of field `field` of `callee`, in the callee.
    fn field_origin(
        &self,
        callee: DefId,
        field: &str,
        at: TermId,
    ) -> Result<Option<Origin>, CoreError> {
        let program = self.program;
        let decl = program.def(callee);
        if let Some(index) = decl.params.iter().position(|param| param.name == field) {
            return self.param_origin(callee, index, at);
        }
        let index = decl
            .results
            .iter()
            .position(|result| result.name == field)
            .expect("BUG: typing resolved the field");
        match self.result_origins.get(&(callee, index)) {
            Some(origin) => Ok(origin.clone()),
            // A result read through a self-list before it is typed: only its declared
            // type is known, so its values are of no one instance.
            None => Ok(decl.results[index]
                .declared
                .as_ref()
                .and_then(measure_family)
                .map(|family| {
                    if program.families[family.0].is_static() {
                        Origin::Static
                    } else {
                        Origin::Several
                    }
                })),
        }
    }

    /// A projection lifts the field's origin into the caller (`CORE.md` 6.3): `self`
    /// becomes the record, a field `x` of the callee becomes `record.x`, and any other
    /// origin, one that reads an implicit parameter, becomes `several`.
    fn lift(&self, origin: Option<Origin>, record: TermId, callee: DefId) -> Option<Origin> {
        let program = self.program;
        let Some(Origin::One(sizer)) = origin else {
            return origin;
        };
        let mut lifted = Sizer::of_term(program, record);
        match sizer.base {
            SizerBase::Instance => {}
            SizerBase::Term(base) => match program.term(base) {
                Term::Param { def, index } if *def == callee => {
                    lifted
                        .fields
                        .push(program.def(callee).params[*index].name.clone());
                }
                Term::Result { def, index } if *def == callee => {
                    lifted
                        .fields
                        .push(program.def(callee).results[*index].name.clone());
                }
                _ => return Some(Origin::Several),
            },
        }
        lifted.fields.extend(sizer.fields);
        Some(Origin::One(lifted))
    }

    /// The origin of a list operator's result outside it: `several` when the body's
    /// origin mentions the binder.
    fn outside(&self, body: TermId, binder: BinderId) -> Option<Origin> {
        match self.origins.get(&body) {
            Some(Origin::One(Sizer {
                base: SizerBase::Term(base),
                ..
            })) if mentions(self.program, *base, binder) => Some(Origin::Several),
            other => other.cloned(),
        }
    }

    /// The origin of a term of type `ty` (`CORE.md` 6.3), from its operands' origins.
    fn origin(&self, term: TermId, ty: &Type) -> Result<Option<Origin>, CoreError> {
        let program = self.program;
        let Some(family) = measure_family(ty) else {
            return Ok(None);
        };
        let decl = &program.families[family.0];
        if decl.is_static() {
            return Ok(Some(Origin::Static));
        }
        let of = |term: &TermId| self.origins.get(term).cloned();
        Ok(match program.term(term) {
            Term::MeasureLiteral { owner, .. } => Some(match owner {
                UnitOwner::Term(owner) => Origin::One(Sizer::of_term(program, *owner)),
                // A literal binding a parameter is evaluated in the callee's frame.
                UnitOwner::Callee => Origin::One(Sizer::instance()),
                UnitOwner::Scope => {
                    let current = self
                        .current
                        .expect("BUG: terms are typed within a definition");
                    if decl.owner != current {
                        return Err(self.error(
                            term,
                            format!(
                                "a literal of a {} owned by '{}', whose scales are dynamic, needs the instance that sizes it",
                                type_name(program, ty),
                                program.def(decl.owner).name
                            ),
                        ));
                    }
                    Origin::One(Sizer::instance())
                }
            }),
            Term::Param { def, index } => self.param_origin(*def, *index, term)?,
            Term::Result { def, index } => self
                .result_origins
                .get(&(*def, *index))
                .cloned()
                .expect("BUG: results are typed in dependency order"),
            Term::Bound(binder) => self
                .binder_origins
                .get(binder)
                .cloned()
                .expect("BUG: a binder is typed by its list operator before its body"),
            Term::Project { record, field } => match &self.memo[record] {
                Type::Instance(callee) => {
                    let origin = self.field_origin(*callee, field, term)?;
                    self.lift(origin, *record, *callee)
                }
                Type::Versions(callees) => {
                    let mut joined = None;
                    for callee in callees {
                        let origin = self.field_origin(*callee, field, term)?;
                        joined = join(joined, self.lift(origin, *record, *callee));
                    }
                    joined
                }
                other => unreachable!("BUG: a projection on {other} is typed"),
            },
            Term::Op { op, operands } => {
                let types: Vec<Type> = operands
                    .iter()
                    .map(|operand| self.memo[operand].clone())
                    .collect();
                if is_product(*op, &types) {
                    Some(self.scope_origin(family))
                } else {
                    match op {
                        Op::Add | Op::Sub | Op::RangeOf => join(of(&operands[0]), of(&operands[1])),
                        // Scaling by a number or a ratio keeps the measure's origin.
                        Op::Mul | Op::Div => operands
                            .iter()
                            .zip(&types)
                            .filter(|(_, ty)| measure_family(ty).is_some())
                            .map(|(operand, _)| of(operand))
                            .fold(None, join),
                        Op::Abs | Op::Lower | Op::Upper => of(&operands[0]),
                        other => unreachable!("BUG: {other:?} gives a measure"),
                    }
                }
            }
            Term::As {
                operand,
                family: target,
                ..
            } => {
                if measure_family(&self.memo[operand]) == Some(*target) {
                    of(operand)
                } else {
                    Some(self.scope_origin(*target))
                }
            }
            Term::Choose { default, branches } => branches
                .iter()
                .fold(of(default), |joined, (_, body)| join(joined, of(body))),
            Term::ListLiteral(elements) => elements.iter().map(of).fold(None, join),
            Term::Append { left, right } => join(of(left), of(right)),
            Term::EmptyList(_) => None,
            Term::Map { binder, body, .. } => self.outside(*body, *binder),
            Term::Fold {
                kind, binder, body, ..
            } => match (kind, self.outside(*body, *binder)) {
                // An empty sum is the zero literal, which fits every origin; with no
                // element of any origin, it has no owner.
                (FoldKind::Sum, None) => Some(Origin::Several),
                (_, origin) => origin,
            },
            Term::Filter { list, .. }
            | Term::Sort { list, .. }
            | Term::Top { list, .. }
            | Term::First(list)
            | Term::Last(list)
            | Term::Find { list, .. } => of(list),
            Term::Round { operand, .. } => of(operand),
            other => unreachable!("BUG: {other:?} has a measure type"),
        })
    }

    /// An argument or a default of a parameter of a dynamic family must have the
    /// parameter's origin (`CORE.md` 6.3).
    fn fits_origin(
        &self,
        value: TermId,
        name: &str,
        expected: Option<Origin>,
    ) -> Result<(), CoreError> {
        match (expected, self.origins.get(&value)) {
            (Some(Origin::Static) | None, _) => Ok(()),
            // A term of a measure type without an origin holds no measure value (the
            // bottom of `join`): an empty list, a list operator over one, or a term that
            // always vetoes. The evaluator panics if such a term ever gives a measure.
            (Some(_), None) => Ok(()),
            (Some(expected), Some(actual)) if expected == *actual => Ok(()),
            _ => Err(self.error(
                value,
                format!(
                    "'{name}' is sized by the scales of one instance and this value by another's; bind a literal, which the bound instance sizes, or a value of the same instance"
                ),
            )),
        }
    }

    fn infer(&mut self, term: TermId) -> Result<Type, CoreError> {
        let program = self.program;
        match program.term(term) {
            Term::Literal(literal) => Ok(match literal {
                Literal::Bool(_) => Type::Bool,
                Literal::Number(_) => Type::Number,
                Literal::Ratio(_) => Type::Ratio,
                Literal::Text(_) => Type::Text,
                Literal::Date(_) => Type::Date,
                Literal::Time(_) => Type::Time,
            }),
            Term::MeasureLiteral { family, owner, .. } => {
                match owner {
                    UnitOwner::Term(owner) => {
                        let owner_type = self.type_of(*owner)?;
                        let expected = Type::Instance(program.families[family.0].owner);
                        if owner_type != expected {
                            return Err(self.error(
                                term,
                                format!("unit owner is {owner_type}, expected {expected}"),
                            ));
                        }
                    }
                    UnitOwner::Scope => {}
                    // Typed by the application whose argument it is.
                    UnitOwner::Callee => {
                        return Err(self.error(
                            term,
                            "a literal sized by the instance it binds is only an argument of an application of its family's owner".to_string(),
                        ))
                    }
                }
                Ok(Type::Measure(*family))
            }
            Term::Param { def, index } => Ok(program.def(*def).params[*index].ty.clone()),
            Term::Result { def, index } => Ok(self
                .result_types
                .get(&(*def, *index))
                .cloned()
                .expect("BUG: results are typed in dependency order")),
            Term::Bound(binder) => Ok(self
                .binder_types
                .get(binder)
                .cloned()
                .expect("BUG: a binder is typed by its list operator before its body")),
            Term::Implicit(implicit) => Ok(program.implicits[implicit.0].ty.clone()),
            Term::Project { record, field } => match self.type_of(*record)? {
                Type::Instance(def) => self.field_type(def, field, term),
                Type::Versions(defs) => {
                    let mut ty: Option<Type> = None;
                    for def in &defs {
                        let field_type = self.field_type(*def, field, term)?;
                        ty = match ty {
                            None => Some(field_type),
                            Some(previous) => Some(unify(&previous, &field_type).ok_or_else(|| {
                                self.error(
                                    term,
                                    format!(
                                        "'{field}' has type {previous} in one version of '{}' and {field_type} in another",
                                        program.def(*def).name
                                    ),
                                )
                            })?),
                        };
                    }
                    Ok(ty.expect("BUG: a version family has at least two versions"))
                }
                other => Err(self.error(term, format!("projection '.{field}' on {other}"))),
            },
            Term::Apply {
                def,
                args,
                provides,
                ..
            } => {
                for (implicit, binding) in provides {
                    let ty = self.type_of(*binding)?;
                    let expected = &program.implicits[implicit.0].ty;
                    if unify(&ty, expected).is_none() {
                        return Err(self.error(
                            *binding,
                            format!("a binding of type {ty} for an implicit of type {expected}"),
                        ));
                    }
                }
                for (index, arg) in args {
                    let param = &program.def(*def).params[*index];
                    // A literal in a binding is sized by the instance it binds, so it
                    // always fits the parameter's origin (`CORE.md` 6.3).
                    let leaves = callee_sized_literals(program, *arg);
                    for leaf in &leaves {
                        let Term::MeasureLiteral { family, .. } = program.term(*leaf) else {
                            unreachable!("BUG: a callee-sized leaf is a measure literal");
                        };
                        if program.families[family.0].owner != *def {
                            return Err(self.error(
                                *leaf,
                                format!(
                                    "a literal sized by the instance it binds is an argument of '{}', which does not own its unit",
                                    program.def(*def).name
                                ),
                            ));
                        }
                        let ty = Type::Measure(*family);
                        if let Some(origin) = self.origin(*leaf, &ty)? {
                            self.origins.insert(*leaf, origin);
                        }
                        self.memo.insert(*leaf, ty);
                    }
                    let callee_sized = !leaves.is_empty();
                    let ty = self.type_of(*arg)?;
                    if unify(&ty, &param.ty).is_none() {
                        return Err(self.error(
                            *arg,
                            format!("argument '{}' is {ty}, expected {}", param.name, param.ty),
                        ));
                    }
                    if !callee_sized {
                        let expected = self.param_origin(*def, *index, *arg)?;
                        let expected = self.lift(expected, term, *def);
                        self.fits_origin(*arg, &param.name, expected)?;
                    }
                }
                Ok(Type::Instance(*def))
            }
            Term::Select { key, candidates } => {
                let key_type = self.type_of(*key)?;
                if unify(&key_type, &Type::Date).is_none() {
                    return Err(self.error(
                        *key,
                        format!("a version is selected by a date, not {key_type}"),
                    ));
                }
                let mut defs = Vec::new();
                for (_, candidate) in candidates {
                    match self.type_of(*candidate)? {
                        Type::Instance(def) => defs.push(def),
                        other => {
                            unreachable!("BUG: a version candidate is an application, not {other}")
                        }
                    }
                }
                defs.sort();
                defs.dedup();
                Ok(match defs.as_slice() {
                    [def] => Type::Instance(*def),
                    _ => Type::Versions(defs),
                })
            }
            Term::Rows { def, param } => {
                let ty = program.def(*def).params[*param].ty.clone();
                match &ty {
                    Type::List(element) if matches!(element.as_ref(), Type::Instance(_)) => Ok(ty),
                    _ => Err(self.error(term, format!("rows of a parameter of type {ty}"))),
                }
            }
            Term::Op { op, operands } => {
                let types = operands
                    .iter()
                    .map(|operand| self.type_of(*operand))
                    .collect::<Result<Vec<_>, _>>()?;
                if !matches!(op, Op::Mul | Op::Div | Op::Pow) {
                    if let Some((operand, ty)) = operands
                        .iter()
                        .zip(&types)
                        .find(|(_, ty)| matches!(ty, Type::Dim(_)))
                    {
                        return Err(self.error(*operand, format!("this is {ty}: {INTERMEDIATE}")));
                    }
                }
                match (op, types.as_slice()) {
                    (
                        Op::Add | Op::Sub,
                        [Type::Number, Type::Ratio] | [Type::Ratio, Type::Number],
                    ) => {
                        return Err(self.error(
                            term,
                            "a number plus or minus a ratio is ambiguous: write `n * (100% + r)` or `n + n * r`".to_string(),
                        ))
                    }
                    (Op::Div, [Type::Ratio, Type::Measure(_) | Type::Dim(_)]) => {
                        return Err(
                            self.error(term, "a ratio divided by a measure has no kind".to_string())
                        )
                    }
                    _ => {}
                }
                if is_product(*op, &types) {
                    return self.product_type(term, *op, operands, &types);
                }
                let ty = op_type(program, *op, &types).ok_or_else(|| {
                    self.error(
                        term,
                        format!(
                            "{op:?} on {}",
                            types
                                .iter()
                                .map(Type::to_string)
                                .collect::<Vec<_>>()
                                .join(", ")
                        ),
                    )
                })?;
                self.fold_constant(term, *op, operands)?;
                Ok(ty)
            }
            Term::And(operands) | Term::Or(operands) => {
                for operand in operands {
                    let ty = self.type_of(*operand)?;
                    if unify(&ty, &Type::Bool).is_none() {
                        return Err(self.error(*operand, format!("logical operand is {ty}")));
                    }
                }
                Ok(Type::Bool)
            }
            Term::As {
                operand,
                family: target,
                unit,
            }
            | Term::InUnit {
                operand,
                family: target,
                unit,
            } => {
                let ty = self.type_of(*operand)?;
                let target_decl = &program.families[target.0];
                let no_relabel = |from: &str| {
                    let unit = &target_decl.units[*unit].0;
                    self.error(
                        term,
                        format!(
                            "'{unit}' measures another dimension than this {from}, and a conversion does not relabel; write the number out, as in `(x in {}) * 1 {unit}`",
                            match &ty {
                                Type::Measure(family) => {
                                    let family = &program.families[family.0];
                                    family.units[family.fallback_unit()].0.clone()
                                }
                                _ => "its unit".to_string(),
                            }
                        ),
                    )
                };
                let family = match &ty {
                    Type::Measure(family) => {
                        if program.families[family.0].dimension != target_decl.dimension {
                            return Err(no_relabel(&type_name(program, &ty)));
                        }
                        *target
                    }
                    Type::Dim(dimension) => {
                        if *dimension != target_decl.dimension {
                            return Err(no_relabel("product"));
                        }
                        *target
                    }
                    // `lo...hi as unit`: the width of the range (`SUGAR.md` section 6).
                    Type::Range(element) => match element.as_ref() {
                        Type::Measure(family) if family == target => *family,
                        Type::Date if target_decl.kind.is_some() => *target,
                        other => {
                            return Err(self.error(
                                term,
                                format!("the width of a {other} range in a unit of another kind"),
                            ))
                        }
                    },
                    other => return Err(self.error(term, format!("unit conversion of {other}"))),
                };
                assert!(
                    *unit < target_decl.units.len(),
                    "BUG: unit index {unit} outside family {}",
                    family.0
                );
                // A value of another family, an intermediate or a date span takes the
                // target's scope origin (`CORE.md` 7.11); `in` records it, as its
                // number has no origin of its own.
                let origin = if measure_family(&ty) == Some(*target) {
                    self.origins.get(operand).cloned()
                } else {
                    let origin = self.scope_origin(*target);
                    if matches!(program.term(term), Term::InUnit { .. }) {
                        self.origins.insert(term, origin.clone());
                    }
                    Some(origin)
                };
                // Converting to a dynamic unit needs the one instance that sizes the
                // value (`CORE.md` 3.3, 6.3).
                if !target_decl.is_literal(*unit) && origin == Some(Origin::Several) {
                    return Err(self.error(
                        term,
                        format!(
                            "'{}' has a dynamic scale, and this value is not sized by one instance: convert the values before combining them",
                            target_decl.units[*unit].0
                        ),
                    ));
                }
                Ok(match program.term(term) {
                    Term::As { .. } => Type::Measure(family),
                    _ => Type::Number,
                })
            }
            Term::Choose { default, branches } => {
                let mut ty = self.type_of(*default)?;
                for (condition, body) in branches {
                    let condition_type = self.type_of(*condition)?;
                    if unify(&condition_type, &Type::Bool).is_none() {
                        return Err(
                            self.error(*condition, format!("condition is {condition_type}"))
                        );
                    }
                    let body_type = self.type_of(*body)?;
                    ty = unify(&ty, &body_type).ok_or_else(|| {
                        self.error(*body, format!("branch is {body_type}, expected {ty}"))
                    })?;
                }
                Ok(ty)
            }
            Term::Veto(_) => Ok(Type::Never),
            Term::IsVeto(operand) => {
                self.type_of(*operand)?;
                Ok(Type::Bool)
            }
            Term::EmptyList(element) => Ok(Type::List(Box::new(element.clone()))),
            Term::ListLiteral(elements) => {
                let mut ty = Type::Never;
                for element in elements {
                    let element_type = self.type_of(*element)?;
                    ty = unify(&ty, &element_type).ok_or_else(|| {
                        self.error(
                            *element,
                            format!("list element is {element_type}, expected {ty}"),
                        )
                    })?;
                }
                Ok(Type::List(Box::new(ty)))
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
                let list_type = self.type_of(*list)?;
                let element = match list_type {
                    Type::List(element) => *element,
                    other => return Err(self.error(*list, format!("list operator on {other}"))),
                };
                self.binder_types.insert(*binder, element.clone());
                let element_origin = self.origins.get(list).cloned();
                self.binder_origins.insert(*binder, element_origin);
                let body_type = self.type_of(*body)?;
                match program.term(term) {
                    Term::Map { .. } => Ok(Type::List(Box::new(body_type))),
                    Term::Sort { .. } => {
                        if body_type == Type::Never || ordered(&body_type) {
                            Ok(Type::List(Box::new(element)))
                        } else {
                            Err(self
                                .error(*body, format!("sort by {body_type}, which has no order")))
                        }
                    }
                    Term::Find { .. } => {
                        if unify(&body_type, &Type::Bool).is_none() {
                            return Err(self.error(*body, format!("find condition is {body_type}")));
                        }
                        Ok(element)
                    }
                    Term::Filter { .. } => {
                        if unify(&body_type, &Type::Bool).is_none() {
                            return Err(
                                self.error(*body, format!("filter condition is {body_type}"))
                            );
                        }
                        Ok(Type::List(Box::new(element)))
                    }
                    Term::Fold {
                        kind: kind @ (FoldKind::Min | FoldKind::Max),
                        ..
                    } if body_type != Type::Never && !ordered(&body_type) => Err(self.error(
                        *body,
                        format!("{kind:?} by {body_type}, which has no order"),
                    )),
                    Term::Fold { kind, .. } => fold_type(*kind, &body_type)
                        .ok_or_else(|| self.error(term, format!("{kind:?} over {body_type}"))),
                    _ => unreachable!("BUG: matched a list operator"),
                }
            }
            Term::Round { operand, step, .. } => {
                let ty = self.type_of(*operand)?;
                let Some(step) = step else {
                    return match ty {
                        Type::Number | Type::Never => Ok(Type::Number),
                        other => Err(self.error(
                            term,
                            format!(
                                "rounding {other} needs a step with a unit, as `-> round 0.05 eur`"
                            ),
                        )),
                    };
                };
                if !positive_literal(program, *step) {
                    return Err(self.error(
                        *step,
                        "a rounding step must be a positive literal".to_string(),
                    ));
                }
                let step_type = self.type_of(*step)?;
                match (&ty, &step_type) {
                    (Type::Number, Type::Number) | (Type::Ratio, Type::Ratio) => Ok(step_type),
                    (Type::Measure(a), Type::Measure(b)) if a == b => {
                        // The result keeps the operand's owner and takes the step's
                        // unit, so a step in a dynamic unit must be the operand's scale.
                        let Term::MeasureLiteral { unit, .. } = program.term(*step) else {
                            unreachable!(
                                "BUG: a positive literal step of a measure is a measure literal"
                            );
                        };
                        if !program.families[b.0].is_literal(*unit)
                            && self.origins.get(step) != self.origins.get(operand)
                        {
                            return Err(self.error(
                                *step,
                                "a rounding step in a unit with a dynamic scale must be sized by the instance that sizes the value".to_string(),
                            ));
                        }
                        Ok(step_type)
                    }
                    (Type::Never, _) => Ok(step_type),
                    _ => Err(self.error(*step, format!("a {step_type} step does not fit a {ty}"))),
                }
            }
            Term::Top { list, count } => {
                let list_type = self.type_of(*list)?;
                let count_type = self.type_of(*count)?;
                if unify(&count_type, &Type::Number).is_none() {
                    return Err(self.error(*count, format!("top takes a number, not {count_type}")));
                }
                match list_type {
                    Type::List(_) => Ok(list_type),
                    other => Err(self.error(*list, format!("top of {other}"))),
                }
            }
            Term::Append { left, right } => {
                let left_type = self.type_of(*left)?;
                let right_type = self.type_of(*right)?;
                match unify(&left_type, &right_type) {
                    Some(ty @ Type::List(_)) => Ok(ty),
                    _ => Err(self.error(term, format!("appending {right_type} to {left_type}"))),
                }
            }
            Term::First(list) | Term::Last(list) => match self.type_of(*list)? {
                Type::List(element) => Ok(*element),
                other => Err(self.error(*list, format!("first or last of {other}"))),
            },
        }
    }

    /// A strict operator over literals only is evaluated statically (`CORE.md` 6.5).
    fn fold_constant(&self, term: TermId, op: Op, operands: &[TermId]) -> Result<(), CoreError> {
        let values: Option<Vec<Value>> = operands
            .iter()
            .map(|operand| literal_value(self.program, *operand))
            .collect();
        let Some(values) = values else {
            return Ok(());
        };
        match prim::apply(op, &values) {
            Outcome::Val(_) => Ok(()),
            Outcome::Veto(reason) => Err(CoreError {
                kind: CoreErrorKind::ConstantVeto(format!("{reason:?}")),
                span: self.program.span(term),
            }),
        }
    }
}

/// The literals sized by the instance they bind in an argument: the argument itself,
/// or both ends of a range literal. Such an argument reads nothing of the caller and
/// is evaluated in the callee's frame (`CORE.md` 6.3).
pub fn callee_sized_literals(program: &Program, arg: TermId) -> Vec<TermId> {
    let callee = |term: &TermId| {
        matches!(
            program.term(*term),
            Term::MeasureLiteral {
                owner: UnitOwner::Callee,
                ..
            }
        )
    };
    match program.term(arg) {
        Term::MeasureLiteral {
            owner: UnitOwner::Callee,
            ..
        } => vec![arg],
        Term::Op {
            op: Op::RangeOf,
            operands,
        } if operands.iter().all(callee) => operands.clone(),
        _ => Vec::new(),
    }
}

/// An integer exponent written as a literal, negative allowed (`CORE.md` 4.2).
fn integer_literal(program: &Program, term: TermId) -> Option<i32> {
    match program.term(term) {
        Term::Literal(Literal::Number(value)) if value.is_integer() => value.numer_to_i32(),
        _ => None,
    }
}

fn positive_literal(program: &Program, term: TermId) -> bool {
    match program.term(term) {
        Term::Literal(Literal::Number(value) | Literal::Ratio(value)) => value.numer_is_positive(),
        Term::MeasureLiteral { magnitude, .. } => magnitude.numer_is_positive(),
        _ => false,
    }
}

/// The families each definition sees: its own, and those of the definitions its
/// terms apply directly (through `uses`, rows, versions and globals).
fn visible_families(program: &Program, graph: &Graph) -> HashMap<DefId, Vec<FamilyId>> {
    let mut visible = HashMap::new();
    for def in 0..program.defs.len() {
        let def = DefId(def);
        let mut defs = BTreeSet::from([def]);
        for item in &graph.edges[&Node::Def(def)] {
            for next in &graph.edges[item] {
                if let Node::Def(callee) = next {
                    defs.insert(*callee);
                }
            }
        }
        let families = program
            .families
            .iter()
            .enumerate()
            .filter(|(_, family)| defs.contains(&family.owner))
            .map(|(index, _)| FamilyId(index))
            .collect();
        visible.insert(def, families);
    }
    visible
}

fn literal_value(program: &Program, term: TermId) -> Option<Value> {
    match program.term(term) {
        Term::Literal(Literal::Bool(value)) => Some(Value::Bool(*value)),
        Term::Literal(Literal::Number(value)) => Some(Value::Number(value.clone())),
        Term::Literal(Literal::Ratio(value)) => Some(Value::Ratio(value.clone())),
        Term::Literal(Literal::Text(value)) => Some(Value::Text(value.clone())),
        // A local date has no zone until evaluation places it (`CORE.md` 3.4), so
        // date constants are not folded.
        Term::Literal(Literal::Date(_) | Literal::Time(_)) => None,
        _ => None,
    }
}

/// Whether comparison is a total preorder on the values of `ty` (`CORE.md` 8): the
/// types `<`, ranges, `sort`, `min` and `max` accept.
fn ordered(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Number | Type::Ratio | Type::Measure(_) | Type::Date | Type::Time
    )
}

fn op_type(program: &Program, op: Op, types: &[Type]) -> Option<Type> {
    use Type::*;
    let kind = |family: &crate::term::FamilyId| program.families[family.0].kind;
    let resolve = |a: &Type, b: &Type| match (a, b) {
        (Never, Never) => (Never, Never),
        (Never, other) => (other.clone(), other.clone()),
        (other, Never) => (other.clone(), other.clone()),
        _ => (a.clone(), b.clone()),
    };
    match op {
        Op::Not => match types {
            [Bool] | [Never] => Some(Bool),
            _ => None,
        },
        Op::Abs => match types {
            [ty @ (Number | Ratio | Measure(_) | Never)] => Some(ty.clone()),
            _ => None,
        },
        Op::Lower | Op::Upper => match types {
            [Range(element)] => Some((**element).clone()),
            [Never] => Some(Never),
            _ => None,
        },
        Op::ToNumber => match types {
            [Number | Never] => Some(Number),
            [Range(element)] if **element == Number => Some(Number),
            _ => None,
        },
        Op::ToRatio => match types {
            [Number | Ratio | Never] => Some(Ratio),
            _ => None,
        },
        Op::Math(_) => match types {
            [Number | Never] => Some(Number),
            _ => None,
        },
        _ => {
            let [left, right] = types else {
                return None;
            };
            let (left, right) = resolve(left, right);
            match op {
                Op::RangeOf => match (&left, &right) {
                    (Measure(a), Measure(b)) if a == b => Some(Range(Box::new(left.clone()))),
                    (a, b) if a == b && ordered(a) => Some(Range(Box::new(left.clone()))),
                    _ => None,
                },
                Op::In => match (&left, &right) {
                    (value, Range(element)) if unify(value, element).is_some() => Some(Bool),
                    // `to_time(d) in r` (`CORE.md` 8).
                    (Date, Range(element)) if **element == Time => Some(Bool),
                    _ => None,
                },
                Op::Add | Op::Sub => match (&left, &right) {
                    (Date, Measure(f)) | (Time, Measure(f)) if kind(f).is_some() => {
                        if left == Time && kind(f) != Some(crate::term::FamilyKind::Duration) {
                            return None;
                        }
                        Some(left.clone())
                    }
                    (Measure(f), Date) if op == Op::Add && kind(f).is_some() => Some(Date),
                    (Measure(f), Time)
                        if op == Op::Add && kind(f) == Some(crate::term::FamilyKind::Duration) =>
                    {
                        Some(Time)
                    }
                    (Number, Number) => Some(Number),
                    (Ratio, Ratio) => Some(Ratio),
                    (Measure(a), Measure(b)) if a == b => Some(Measure(*a)),
                    (Never, Never) => Some(Never),
                    _ => None,
                },
                Op::Mul => match (&left, &right) {
                    (Number, Number) | (Number, Ratio) | (Ratio, Number) => Some(Number),
                    (Ratio, Ratio) => Some(Ratio),
                    (Measure(f), Number | Ratio) | (Number | Ratio, Measure(f)) => {
                        Some(Measure(*f))
                    }
                    (Dim(d), Number | Ratio) | (Number | Ratio, Dim(d)) => Some(Dim(d.clone())),
                    // A product of a measure and a veto: `resolve` gave the veto the
                    // measure's type, and the term always vetoes.
                    (Measure(_) | Dim(_), Measure(_) | Dim(_)) | (Never, Never) => Some(Never),
                    _ => None,
                },
                Op::Div => match (&left, &right) {
                    (Number, Number) => Some(Number),
                    (Measure(f), Number | Ratio) => Some(Measure(*f)),
                    (Dim(d), Number | Ratio) => Some(Dim(d.clone())),
                    (Measure(a), Measure(b)) if a == b => Some(Number),
                    // A quotient has the numerator's kind (`CORE.md` 4.2).
                    (Ratio, Ratio) | (Ratio, Number) => Some(Ratio),
                    (Number, Ratio) => Some(Number),
                    (Measure(_) | Dim(_), Measure(_) | Dim(_)) | (Never, Never) => Some(Never),
                    _ => None,
                },
                Op::Gt | Op::Lt | Op::Ge | Op::Le => match (&left, &right) {
                    (Number, Number)
                    | (Ratio, Ratio)
                    | (Date, Date)
                    | (Time, Time)
                    | (Never, Never) => Some(Bool),
                    (Measure(a), Measure(b)) if a == b => Some(Bool),
                    _ => None,
                },
                Op::Is | Op::IsNot => match (&left, &right) {
                    (Bool, Bool)
                    | (Number, Number)
                    | (Ratio, Ratio)
                    | (Text, Text)
                    | (Date, Date)
                    | (Time, Time)
                    | (Never, Never) => Some(Bool),
                    (Measure(a), Measure(b)) if a == b => Some(Bool),
                    _ => None,
                },
                Op::Pow => match (&left, &right) {
                    // A power has the base's kind, whatever the exponent's kind
                    // (`CORE.md` 4.2); one of a measure is typed as a product.
                    (Number, Number | Ratio) | (Never, Never) => Some(Number),
                    (Ratio, Number | Ratio) => Some(Ratio),
                    _ => None,
                },
                Op::Mod => match (&left, &right) {
                    (Number, Number) | (Never, Never) => Some(Number),
                    _ => None,
                },
                Op::Not
                | Op::Abs
                | Op::ToRatio
                | Op::Lower
                | Op::Upper
                | Op::ToNumber
                | Op::Math(_) => {
                    unreachable!("BUG: handled above")
                }
            }
        }
    }
}

fn fold_type(kind: FoldKind, body: &Type) -> Option<Type> {
    match (kind, body) {
        (FoldKind::Count, _) => Some(Type::Number),
        (FoldKind::Any | FoldKind::All, Type::Bool) => Some(Type::Bool),
        (FoldKind::Sum | FoldKind::Avg, Type::Number | Type::Ratio | Type::Measure(_)) => {
            Some(body.clone())
        }
        (FoldKind::Product, Type::Number | Type::Ratio) => Some(body.clone()),
        (FoldKind::Min | FoldKind::Max, body) if ordered(body) => Some(body.clone()),
        _ => None,
    }
}
