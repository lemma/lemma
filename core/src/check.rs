//! Static semantics (`CORE.md` section 6): the one cycle check, typing, and
//! constant folding.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::prim;
use super::term::{
    CoreSpan, DefId, FamilyId, FoldKind, Literal, Op, Predicate, Program, Scale, Term, TermId, Type,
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
        Ok(Checked {
            program,
            types,
            result_types,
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
                    Some(owner) => work.push(*owner),
                    None => {
                        if let Scale::Term(scale) = &family_decl.units[*unit].1 {
                            work.push(*scale);
                        }
                    }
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

struct Typer<'a> {
    program: &'a Program,
    /// The definition whose terms are being typed.
    current: Option<DefId>,
    /// The unit families each definition sees: its own and those of the definitions it applies.
    visible: HashMap<DefId, Vec<FamilyId>>,
    result_types: HashMap<(DefId, usize), Type>,
    binder_types: HashMap<super::term::BinderId, Type>,
    memo: HashMap<TermId, Type>,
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
                if let Some(default) = param.default {
                    let ty = self.type_of(default)?;
                    if unify(&ty, &param.ty).is_none() {
                        return Err(self.error(
                            default,
                            format!("default of '{}' is {ty}, expected {}", param.name, param.ty),
                        ));
                    }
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

    /// The type of a product or quotient of two measures: the named family in scope
    /// with the resulting dimension, or a number when the dimensions cancel.
    fn product_type(
        &self,
        term: TermId,
        op: Op,
        left: FamilyId,
        right: FamilyId,
    ) -> Result<Type, CoreError> {
        let families = &self.program.families;
        let mut dimension = families[left.0].dimension.clone();
        let sign = if op == Op::Mul { 1 } else { -1 };
        for (base, exponent) in &families[right.0].dimension {
            let entry = dimension.entry(*base).or_insert(0);
            *entry += sign * exponent;
            if *entry == 0 {
                dimension.remove(base);
            }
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
            .filter(|family| families[family.0].dimension == dimension)
            .collect();
        match candidates.as_slice() {
            [family] => Ok(Type::Measure(*family)),
            [] => todo!("a product of measures whose dimension no named type in scope has; the engine allows it as an intermediate"),
            _ => Err(self.error(term, "a product of measures matches more than one named type in scope".to_string())),
        }
    }

    fn type_of(&mut self, term: TermId) -> Result<Type, CoreError> {
        if let Some(ty) = self.memo.get(&term) {
            return Ok(ty.clone());
        }
        let ty = self.infer(term)?;
        self.memo.insert(term, ty.clone());
        Ok(ty)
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
                if let Some(owner) = owner {
                    let owner_type = self.type_of(*owner)?;
                    let expected = Type::Instance(program.families[family.0].owner);
                    if owner_type != expected {
                        return Err(self.error(
                            term,
                            format!("unit owner is {owner_type}, expected {expected}"),
                        ));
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
                    let ty = self.type_of(*arg)?;
                    if unify(&ty, &param.ty).is_none() {
                        return Err(self.error(
                            *arg,
                            format!("argument '{}' is {ty}, expected {}", param.name, param.ty),
                        ));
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
                if let (Op::Mul | Op::Div, [Type::Measure(left), Type::Measure(right)]) =
                    (op, types.as_slice())
                {
                    if !(*op == Op::Div && left == right) {
                        return self.product_type(term, *op, *left, *right);
                    }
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
                let family = match ty {
                    Type::Measure(family) => {
                        if family != *target {
                            todo!("a conversion into another unit family keeps the magnitude (relabel); not implemented in the core yet");
                        }
                        family
                    }
                    // `lo...hi as unit`: the width of the range (`SUGAR.md` section 6).
                    Type::Range(element) => match *element {
                        Type::Measure(family) if family == *target => family,
                        Type::Date if program.families[target.0].kind.is_some() => *target,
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
                    *unit < program.families[family.0].units.len(),
                    "BUG: unit index {unit} outside family {}",
                    family.0
                );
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
                let body_type = self.type_of(*body)?;
                match program.term(term) {
                    Term::Map { .. } => Ok(Type::List(Box::new(body_type))),
                    Term::Sort { .. } => match body_type {
                        Type::Number
                        | Type::Ratio
                        | Type::Measure(_)
                        | Type::Date
                        | Type::Never => Ok(Type::List(Box::new(element))),
                        other => {
                            Err(self.error(*body, format!("sort by {other}, which has no order")))
                        }
                    },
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
                    (Type::Measure(a), Type::Measure(b)) if a == b => Ok(step_type),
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

fn op_type(program: &Program, op: Op, types: &[Type]) -> Option<Type> {
    use Type::*;
    let kind = |family: &crate::term::FamilyId| program.families[family.0].kind;
    let ordered = |ty: &Type| matches!(ty, Number | Ratio | Measure(_) | Date | Time);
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
                    (Date, Range(element)) if **element == Time => {
                        todo!("a date tested against a time range projects its clock")
                    }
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
                    (Measure(f), Time) if op == Op::Add && kind(f) == Some(crate::term::FamilyKind::Duration) => Some(Time),
                    (Number, Number) => Some(Number),
                    (Ratio, Ratio) => Some(Ratio),
                    (Measure(a), Measure(b)) if a == b => Some(Measure(*a)),
                    (Number, Ratio) | (Ratio, Number) => {
                        todo!("addition of a number and a ratio is not defined in CORE.md yet")
                    }
                    (Never, Never) => Some(Never),
                    _ => None,
                },
                Op::Mul => match (&left, &right) {
                    (Number, Number) | (Number, Ratio) | (Ratio, Number) => Some(Number),
                    (Ratio, Ratio) => Some(Ratio),
                    (Measure(f), Number | Ratio) | (Number | Ratio, Measure(f)) => {
                        Some(Measure(*f))
                    }
                    (Measure(_), Measure(_)) => {
                        unreachable!("BUG: products of measures are typed by product_type")
                    }
                    (Never, Never) => Some(Never),
                    _ => None,
                },
                Op::Div => match (&left, &right) {
                    (Number, Number) => Some(Number),
                    (Measure(f), Number | Ratio) => Some(Measure(*f)),
                    (Measure(a), Measure(b)) if a == b => Some(Number),
                    (Ratio, Ratio) | (Number, Ratio) | (Ratio, Number) => {
                        todo!("division involving ratios is not defined in CORE.md yet")
                    }
                    (Never, Never) => Some(Never),
                    _ => None,
                },
                Op::Gt | Op::Lt | Op::Ge | Op::Le => match (&left, &right) {
                    (Number, Number) | (Ratio, Ratio) | (Date, Date) | (Time, Time) | (Never, Never) => Some(Bool),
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
                    (Number, Number) | (Never, Never) => Some(Number),
                    (Ratio | Measure(_), Number) => todo!(
                        "powers of ratios and measures change their unit; the dimension algebra of CORE.md 4.2 is not implemented"
                    ),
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
        (
            FoldKind::Min | FoldKind::Max,
            Type::Number | Type::Ratio | Type::Measure(_) | Type::Date,
        ) => Some(body.clone()),
        _ => None,
    }
}
