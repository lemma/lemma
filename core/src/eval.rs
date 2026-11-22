//! Dynamic semantics (`CORE.md` sections 7 and 10): a naive reference evaluator.
//!
//! Every term occurrence, per frame, is evaluated at most once and yields an
//! [`Analysis`]: its outcome, open keys and asked keys. Computing open and asked
//! keys inspects terms the outcome does not demand. The demanded set is computed
//! afterwards by replaying the demand order over the memoized analyses.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::date::{Date, Granularity};
use crate::rational::{rational_new, NumericOperation, RationalInteger};

use super::check::Checked;
use super::prim;
use super::term::{
    BinderId, DefId, FamilyId, FamilyKind, FoldKind, ImplicitId, Literal, Op, Predicate, Program,
    RootBinding, Scale, Term, TermId, Type,
};
use super::value::{Analysis, Key, Measure, Outcome, ScaleSource, Thunk, Value, VetoReason};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FrameId(usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct InstanceId(usize);

type Env = Rc<BTreeMap<ImplicitId, Thunk>>;

struct Frame {
    instance: InstanceId,
    binders: Rc<Vec<(BinderId, Thunk)>>,
    env: Env,
    path: String,
}

struct Instance {
    def: DefId,
    path: String,
    args: BTreeMap<usize, Thunk>,
    frame: FrameId,
}

#[derive(Debug, Clone)]
pub enum RequestValue {
    Value(Value),
    /// A measure written in one of its family's units, as evaluation data is.
    Measure {
        magnitude: RationalInteger,
        unit: usize,
    },
    /// The number of rows of an instance list parameter.
    Rows(usize),
}

#[derive(Debug, Clone)]
pub struct Request {
    pub now: Date,
    pub data: BTreeMap<Key, RequestValue>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Demand {
    pub path: String,
    pub term: TermId,
    pub outcome: Outcome,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleReport {
    pub name: String,
    pub outcome: Outcome,
    pub open: BTreeSet<Key>,
    /// What the response reports as missing data: the asked keys of a veto.
    pub missing: BTreeSet<Key>,
    /// The outcome with list elements evaluated and instances named by their path.
    pub rendered: Rendered,
}

/// An outcome made concrete for a response: lists are evaluated element by
/// element, and an instance is named by its path (`staff.2`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Rendered {
    Veto(VetoReason),
    Value(Value),
    List(Vec<Rendered>),
    Instance(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Evaluation {
    pub results: Vec<RuleReport>,
    pub demanded: Vec<Demand>,
}

/// Where the outcome of a comparison with `?effective` can change (`CORE.md` 10.4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TimeRead {
    pub at: Date,
    /// The comparison changes right after `at` (`>`, `<=`, `is`), not at it.
    pub after: bool,
}

pub fn evaluate(checked: &Checked, root: DefId, request: &Request) -> Evaluation {
    evaluate_reading_time(checked, root, request, &request.now).0
}

/// Evaluates with the version instant `effective`, and reports every comparison
/// with `?effective` that evaluation computed. `?now` is the request's date.
pub fn evaluate_reading_time(
    checked: &Checked,
    root: DefId,
    request: &Request,
    effective: &Date,
) -> (Evaluation, Vec<TimeRead>) {
    let mut evaluator = Evaluator {
        program: &checked.program,
        types: &checked.types,
        request,
        request_zone: request.now.offset_minutes.unwrap_or(0),
        effective,
        frames: Vec::new(),
        instances: Vec::new(),
        memo: HashMap::new(),
        in_progress: HashSet::new(),
        element_frames: HashMap::new(),
    };
    let root_instance = evaluator.root(root);
    let frame = evaluator.instances[root_instance.0].frame;
    let def = checked.program.def(root);
    let analyses: Vec<Analysis> = def
        .results
        .iter()
        .map(|result| evaluator.eval(frame, result.term))
        .collect();
    // The demanded set is replayed before rendering, which evaluates list elements
    // that no result demanded.
    let mut demanded = Vec::new();
    let mut seen = HashSet::new();
    for result in &def.results {
        evaluator.demand(frame, result.term, &mut demanded, &mut seen);
    }
    let results = def
        .results
        .iter()
        .zip(analyses)
        .map(|(result, analysis)| {
            let missing = if analysis.outcome.is_value() {
                BTreeSet::new()
            } else {
                analysis.ask.clone()
            };
            let rendered = evaluator.render(&analysis.outcome);
            RuleReport {
                name: result.name.clone(),
                outcome: analysis.outcome,
                open: analysis.open,
                missing,
                rendered,
            }
        })
        .collect();
    let reads = evaluator.time_reads();
    (Evaluation { results, demanded }, reads)
}

fn join(path: &str, segment: &str) -> String {
    if path.is_empty() {
        segment.to_string()
    } else {
        format!("{path}.{segment}")
    }
}

fn union<'a>(sets: impl IntoIterator<Item = &'a BTreeSet<Key>>) -> BTreeSet<Key> {
    sets.into_iter().flatten().cloned().collect()
}

/// Combination of independent strict operands (`CORE.md` 7.4, 10.2, 10.3).
struct Strict {
    veto: Option<VetoReason>,
    values: Vec<Value>,
    open: BTreeSet<Key>,
    ask: BTreeSet<Key>,
}

fn strict(operands: &[Analysis]) -> Strict {
    let mut missing = BTreeSet::new();
    let mut stop = None;
    for (index, operand) in operands.iter().enumerate() {
        match &operand.outcome {
            Outcome::Veto(VetoReason::Missing(keys)) => missing.extend(keys.iter().cloned()),
            Outcome::Veto(_) => {
                stop = Some(index);
                break;
            }
            Outcome::Val(_) => {}
        }
    }
    let veto = match stop {
        Some(index) => match &operands[index].outcome {
            Outcome::Veto(reason) => Some(reason.clone()),
            Outcome::Val(_) => unreachable!("BUG: the stopping operand vetoes"),
        },
        None if !missing.is_empty() => Some(VetoReason::Missing(missing)),
        None => None,
    };
    let open = match stop {
        Some(index) if operands[index].settled() => {
            union(operands[..index].iter().map(|a| &a.open))
        }
        _ => union(operands.iter().map(|a| &a.open)),
    };
    let ask = if operands.iter().any(Analysis::settled_definitive_veto) {
        BTreeSet::new()
    } else {
        union(operands.iter().map(|a| {
            if a.outcome.is_value() {
                &a.open
            } else {
                &a.ask
            }
        }))
    };
    let values = if veto.is_none() {
        operands
            .iter()
            .map(|operand| match &operand.outcome {
                Outcome::Val(value) => value.clone(),
                Outcome::Veto(_) => unreachable!("BUG: no operand vetoes here"),
            })
            .collect()
    } else {
        Vec::new()
    };
    Strict {
        veto,
        values,
        open,
        ask,
    }
}

/// A term whose second part depends on the value of the first, such as a
/// projection on a record or the elements of a list.
fn dependent(selector: &Analysis, rest: Analysis) -> Analysis {
    let open = union([&selector.open, &rest.open]);
    let ask = match &selector.outcome {
        Outcome::Veto(_) => selector.ask.clone(),
        Outcome::Val(_) => union([&selector.open, &rest.ask]),
    };
    Analysis::new(rest.outcome, open, ask)
}

struct Evaluator<'a> {
    program: &'a Program,
    types: &'a HashMap<TermId, Type>,
    request: &'a Request,
    /// The zone of the request's effective date; UTC when it has none (`CORE.md` 3.4).
    request_zone: i32,
    effective: &'a Date,
    frames: Vec<Frame>,
    instances: Vec<Instance>,
    memo: HashMap<(FrameId, TermId), Analysis>,
    in_progress: HashSet<(FrameId, TermId)>,
    element_frames: HashMap<(FrameId, TermId), Vec<FrameId>>,
}

impl<'a> Evaluator<'a> {
    fn push_frame(&mut self, frame: Frame) -> FrameId {
        self.frames.push(frame);
        FrameId(self.frames.len() - 1)
    }

    fn new_instance(
        &mut self,
        def: DefId,
        path: String,
        args: BTreeMap<usize, Thunk>,
        outer: Env,
    ) -> InstanceId {
        let id = InstanceId(self.instances.len());
        let provider_frame = self.push_frame(Frame {
            instance: id,
            binders: Rc::new(Vec::new()),
            env: outer.clone(),
            path: path.clone(),
        });
        let mut env = (*outer).clone();
        for (implicit, binding) in &self.program.def(def).providers {
            env.insert(
                *implicit,
                Thunk::Eval {
                    frame: provider_frame,
                    term: *binding,
                },
            );
        }
        let frame = self.push_frame(Frame {
            instance: id,
            binders: Rc::new(Vec::new()),
            env: Rc::new(env),
            path: path.clone(),
        });
        self.instances.push(Instance {
            def,
            path,
            args,
            frame,
        });
        id
    }

    fn root(&mut self, root: DefId) -> InstanceId {
        let provider_frame = FrameId(self.frames.len());
        let mut env = BTreeMap::new();
        for (index, implicit) in self.program.implicits.iter().enumerate() {
            let thunk = match &implicit.root {
                RootBinding::Now => Thunk::Ready(Box::new(Outcome::Val(Value::Date(
                    self.request.now.in_zone(self.request_zone),
                )))),
                RootBinding::Effective => Thunk::Ready(Box::new(Outcome::Val(Value::Date(
                    self.effective.in_zone(self.request_zone),
                )))),
                RootBinding::Global(term) => Thunk::Eval {
                    frame: provider_frame,
                    term: *term,
                },
            };
            env.insert(ImplicitId(index), thunk);
        }
        let instance = self.new_instance(root, String::new(), BTreeMap::new(), Rc::new(env));
        assert_eq!(
            self.frames.len(),
            provider_frame.0 + 2,
            "BUG: the root provider frame is the first frame of the root instance"
        );
        instance
    }

    fn force(&mut self, thunk: &Thunk) -> Analysis {
        match thunk {
            Thunk::Ready(outcome) => {
                Analysis::new((**outcome).clone(), BTreeSet::new(), BTreeSet::new())
            }
            Thunk::Eval { frame, term } => self.eval(*frame, *term),
        }
    }

    /// Parameters and results are evaluated in their instance's frame.
    fn canonical(&self, frame: FrameId, term: TermId) -> FrameId {
        match self.program.term(term) {
            Term::Param { .. } | Term::Result { .. } => {
                self.instances[self.frames[frame.0].instance.0].frame
            }
            _ => frame,
        }
    }

    fn eval(&mut self, frame: FrameId, term: TermId) -> Analysis {
        let frame = self.canonical(frame, term);
        if let Some(analysis) = self.memo.get(&(frame, term)) {
            return analysis.clone();
        }
        assert!(
            self.in_progress.insert((frame, term)),
            "BUG: term {term:?} re-entered in frame {frame:?}; the cycle check rejects cycles"
        );
        let analysis = self.compute(frame, term);
        self.in_progress.remove(&(frame, term));
        self.memo.insert((frame, term), analysis.clone());
        analysis
    }

    /// The candidate whose version starts last at or before `instant`. A version date
    /// is local to the spec it belongs to (`CORE.md` 3.4).
    fn selected(
        &self,
        instant: &Date,
        candidates: &[(Option<Date>, TermId)],
    ) -> Result<Option<TermId>, String> {
        let mut chosen = None;
        for (start, candidate) in candidates {
            let in_force = match start {
                None => true,
                Some(start) => {
                    start.in_zone(self.request_zone).compare(instant)?
                        != std::cmp::Ordering::Greater
                }
            };
            if in_force {
                chosen = Some(*candidate);
            }
        }
        Ok(chosen)
    }

    fn instance_of(&self, frame: FrameId) -> &Instance {
        &self.instances[self.frames[frame.0].instance.0]
    }

    fn compute(&mut self, frame: FrameId, term: TermId) -> Analysis {
        let program = self.program;
        match program.term(term) {
            Term::Literal(literal) => Analysis::settled_value(match literal {
                Literal::Bool(value) => Value::Bool(*value),
                Literal::Number(value) => Value::Number(value.clone()),
                Literal::Ratio(value) => Value::Ratio(value.clone()),
                Literal::Text(value) => Value::Text(value.clone()),
                Literal::Date(value) => Value::Date(value.in_zone(self.request_zone)),
                Literal::Time(value) => Value::Time(value.in_zone(self.request_zone)),
            }),
            Term::Veto(message) => Analysis::new(
                Outcome::Veto(VetoReason::User(message.clone())),
                BTreeSet::new(),
                BTreeSet::new(),
            ),
            Term::Param { def, index } => self.param(frame, *def, *index),
            Term::Result { def, index } => {
                let body = program.result_body(*def, *index);
                self.eval(frame, body)
            }
            Term::Bound(binder) => {
                let thunk = self.frames[frame.0]
                    .binders
                    .iter()
                    .rev()
                    .find(|(bound, _)| bound == binder)
                    .map(|(_, thunk)| thunk.clone())
                    .expect("BUG: a bound term is evaluated inside its list operator");
                self.force(&thunk)
            }
            Term::Implicit(implicit) => {
                let thunk = self.frames[frame.0]
                    .env
                    .get(implicit)
                    .cloned()
                    .expect("BUG: the root binds every implicit parameter");
                self.force(&thunk)
            }
            Term::Project { record, field } => {
                let record = self.eval(frame, *record);
                let rest = match &record.outcome {
                    Outcome::Val(Value::Instance(instance)) => {
                        let instance = &self.instances[instance.0];
                        let def = program.def(instance.def);
                        let field_term = def
                            .params
                            .iter()
                            .find(|param| &param.name == field)
                            .map(|param| param.term)
                            .or_else(|| {
                                def.results
                                    .iter()
                                    .find(|result| &result.name == field)
                                    .map(|result| result.term)
                            })
                            .expect("BUG: typing resolves every projected field");
                        let instance_frame = instance.frame;
                        self.eval(instance_frame, field_term)
                    }
                    Outcome::Val(other) => {
                        unreachable!("BUG: projection on {other:?}; typing rejects this")
                    }
                    Outcome::Veto(_) => record.clone(),
                };
                dependent(&record, rest)
            }
            Term::Apply {
                def,
                name,
                args,
                provides,
            } => {
                let path = join(&self.frames[frame.0].path, name);
                let args = args
                    .iter()
                    .map(|(index, arg)| (*index, Thunk::Eval { frame, term: *arg }))
                    .collect();
                let mut env = self.frames[frame.0].env.clone();
                if !provides.is_empty() {
                    let mut bound = (*env).clone();
                    for (implicit, binding) in provides {
                        bound.insert(
                            *implicit,
                            Thunk::Eval {
                                frame,
                                term: *binding,
                            },
                        );
                    }
                    env = Rc::new(bound);
                }
                let instance = self.new_instance(*def, path, args, env);
                Analysis::settled_value(Value::Instance(instance))
            }
            Term::Select { key, candidates } => {
                let key = self.eval(frame, *key);
                let rest = match &key.outcome {
                    Outcome::Val(Value::Date(instant)) => {
                        match self.selected(instant, candidates) {
                            Ok(Some(candidate)) => self.eval(frame, candidate),
                            Ok(None) => Analysis::new(
                                Outcome::computation(
                                    "no version of the spec is in force at that date",
                                ),
                                BTreeSet::new(),
                                BTreeSet::new(),
                            ),
                            Err(message) => Analysis::new(
                                Outcome::computation(message),
                                BTreeSet::new(),
                                BTreeSet::new(),
                            ),
                        }
                    }
                    Outcome::Val(other) => {
                        unreachable!("BUG: a version key is a date, not {other:?}")
                    }
                    Outcome::Veto(_) => key.clone(),
                };
                dependent(&key, rest)
            }
            Term::Rows { def, param } => self.rows(frame, *def, *param),
            Term::Op { op, operands } => {
                let analyses: Vec<Analysis> = operands
                    .iter()
                    .map(|operand| self.eval(frame, *operand))
                    .collect();
                self.op(term, *op, &analyses)
            }
            Term::And(operands) | Term::Or(operands) => {
                let absorbing = matches!(program.term(term), Term::Or(_));
                let analyses: Vec<Analysis> = operands
                    .iter()
                    .map(|operand| self.eval(frame, *operand))
                    .collect();
                junction(&analyses, absorbing)
            }
            Term::Choose { default, branches } => self.scan(frame, *default, branches),
            Term::IsVeto(operand) => {
                let operand = self.eval(frame, *operand);
                let is_veto = !operand.outcome.is_value();
                Analysis::new(
                    Outcome::Val(Value::Bool(is_veto)),
                    operand.open,
                    BTreeSet::new(),
                )
            }
            Term::MeasureLiteral {
                magnitude,
                family,
                unit,
                owner,
            } => {
                let owner_analysis = match owner {
                    Some(owner) => self.eval(frame, *owner),
                    None => Analysis::settled_value(Value::Instance(self.frames[frame.0].instance)),
                };
                let rest = match &owner_analysis.outcome {
                    Outcome::Val(Value::Instance(instance)) => {
                        let scales = self.scale_env(*family, *instance);
                        let scale = self.scale(&scales[unit]);
                        let parts = strict(std::slice::from_ref(&scale));
                        let outcome = match parts.veto {
                            Some(reason) => Outcome::Veto(reason),
                            None => match positive(&parts.values[0]) {
                                Err(outcome) => outcome,
                                Ok(factor) => match prim::rational(
                                    magnitude,
                                    NumericOperation::Multiply,
                                    factor,
                                ) {
                                    Ok(base) => Outcome::Val(Value::Measure(Measure {
                                        base,
                                        family: *family,
                                        unit: *unit,
                                        scales: Rc::new(scales),
                                    })),
                                    Err(message) => Outcome::computation(message),
                                },
                            },
                        };
                        Analysis::new(outcome, parts.open, parts.ask)
                    }
                    Outcome::Val(other) => unreachable!("BUG: unit owner {other:?}"),
                    Outcome::Veto(_) => owner_analysis.clone(),
                };
                dependent(&owner_analysis, rest)
            }
            Term::As {
                operand,
                family,
                unit,
            }
            | Term::InUnit {
                operand,
                family,
                unit,
            } => {
                let convert = matches!(program.term(term), Term::As { .. });
                let operand = self.eval(frame, *operand);
                let measure = match &operand.outcome {
                    Outcome::Val(Value::Measure(measure)) => Ok(measure.clone()),
                    Outcome::Val(Value::Range(low, high)) => self.span(low, high, *family),
                    Outcome::Val(other) => unreachable!("BUG: conversion of {other:?}"),
                    Outcome::Veto(reason) => Err(Outcome::Veto(reason.clone())),
                };
                let rest = match &measure {
                    Err(outcome) => {
                        Analysis::new(outcome.clone(), operand.open.clone(), operand.ask.clone())
                    }
                    Ok(measure) => match measure.scales.get(unit) {
                        None => Analysis::new(
                            Outcome::computation(
                                "the values combined disagree on this unit's scale",
                            ),
                            BTreeSet::new(),
                            BTreeSet::new(),
                        ),
                        Some(source) => {
                            let source = source.clone();
                            let scale = self.scale(&source);
                            let parts = strict(std::slice::from_ref(&scale));
                            let outcome = match parts.veto {
                                Some(reason) => Outcome::Veto(reason),
                                None => match positive(&parts.values[0]) {
                                    Err(outcome) => outcome,
                                    Ok(factor) => {
                                        if convert {
                                            Outcome::Val(Value::Measure(Measure {
                                                unit: *unit,
                                                ..measure.clone()
                                            }))
                                        } else {
                                            match prim::rational(
                                                &measure.base,
                                                NumericOperation::Divide,
                                                factor,
                                            ) {
                                                Ok(magnitude) => {
                                                    Outcome::Val(Value::Number(magnitude))
                                                }
                                                Err(message) => Outcome::computation(message),
                                            }
                                        }
                                    }
                                },
                            };
                            Analysis::new(outcome, parts.open, parts.ask)
                        }
                    },
                };
                dependent(&operand, rest)
            }
            Term::EmptyList(_) => Analysis::settled_value(Value::List(Rc::new(Vec::new()))),
            Term::ListLiteral(elements) => Analysis::settled_value(Value::List(Rc::new(
                elements
                    .iter()
                    .map(|element| Thunk::Eval {
                        frame,
                        term: *element,
                    })
                    .collect(),
            ))),
            Term::Map { list, binder, body } => {
                let list = self.eval(frame, *list);
                let rest = match &list.outcome {
                    Outcome::Val(Value::List(elements)) => {
                        let frames = self.element_frames_for(frame, term, *binder, elements);
                        Analysis::settled_value(Value::List(Rc::new(
                            frames
                                .into_iter()
                                .map(|element_frame| Thunk::Eval {
                                    frame: element_frame,
                                    term: *body,
                                })
                                .collect(),
                        )))
                    }
                    Outcome::Val(other) => unreachable!("BUG: map over {other:?}"),
                    Outcome::Veto(_) => list.clone(),
                };
                dependent(&list, rest)
            }
            Term::Fold {
                kind,
                list,
                binder,
                body,
            } => {
                let list = self.eval(frame, *list);
                let rest = match &list.outcome {
                    Outcome::Val(Value::List(elements)) => {
                        let count = elements.len();
                        if *kind == FoldKind::Count {
                            Analysis::settled_value(Value::Number(rational_new(
                                i64::try_from(count).expect("BUG: list length fits i64"),
                                1,
                            )))
                        } else {
                            let frames = self.element_frames_for(frame, term, *binder, elements);
                            let bodies: Vec<Analysis> = frames
                                .into_iter()
                                .map(|element_frame| self.eval(element_frame, *body))
                                .collect();
                            let ty = self
                                .types
                                .get(&term)
                                .cloned()
                                .expect("BUG: every fold is typed");
                            self.fold(*kind, &bodies, &ty)
                        }
                    }
                    Outcome::Val(other) => unreachable!("BUG: fold over {other:?}"),
                    Outcome::Veto(_) => list.clone(),
                };
                dependent(&list, rest)
            }
            Term::Sort {
                list,
                binder,
                body,
                descending,
            } => {
                let list = self.eval(frame, *list);
                let rest = match &list.outcome {
                    Outcome::Val(Value::List(elements)) => {
                        let elements = elements.clone();
                        let frames = self.element_frames_for(frame, term, *binder, &elements);
                        let keys: Vec<Analysis> = frames
                            .into_iter()
                            .map(|element_frame| self.eval(element_frame, *body))
                            .collect();
                        let parts = strict(&keys);
                        let outcome = match parts.veto {
                            Some(reason) => Outcome::Veto(reason),
                            None => {
                                let mut order: Vec<usize> = (0..elements.len()).collect();
                                let mut failure = None;
                                order.sort_by(|a, b| {
                                    match prim::compare(&parts.values[*a], &parts.values[*b]) {
                                        Ok(ordering) if *descending => ordering.reverse(),
                                        Ok(ordering) => ordering,
                                        Err(message) => {
                                            failure.get_or_insert(message);
                                            std::cmp::Ordering::Equal
                                        }
                                    }
                                });
                                match failure {
                                    Some(message) => Outcome::computation(message),
                                    None => Outcome::Val(Value::List(Rc::new(
                                        order
                                            .into_iter()
                                            .map(|index| elements[index].clone())
                                            .collect(),
                                    ))),
                                }
                            }
                        };
                        Analysis::new(outcome, parts.open, parts.ask)
                    }
                    Outcome::Val(other) => unreachable!("BUG: sort of {other:?}"),
                    Outcome::Veto(_) => list.clone(),
                };
                dependent(&list, rest)
            }
            Term::Top { list, count } => {
                let operands = [self.eval(frame, *list), self.eval(frame, *count)];
                let parts = strict(&operands);
                let outcome = match parts.veto {
                    Some(reason) => Outcome::Veto(reason),
                    None => match (&parts.values[0], &parts.values[1]) {
                        (Value::List(elements), Value::Number(count)) => {
                            match count.numer_to_usize().filter(|_| count.is_integer()) {
                                Some(count) => Outcome::Val(Value::List(Rc::new(
                                    elements.iter().take(count).cloned().collect(),
                                ))),
                                None => {
                                    Outcome::computation("top takes a whole number of at least 0")
                                }
                            }
                        }
                        other => unreachable!("BUG: top on {other:?}"),
                    },
                };
                Analysis::new(outcome, parts.open, parts.ask)
            }
            Term::Find { list, binder, body } => {
                let list = self.eval(frame, *list);
                let rest = match &list.outcome {
                    Outcome::Val(Value::List(elements)) => {
                        let elements = elements.clone();
                        let frames = self.element_frames_for(frame, term, *binder, &elements);
                        self.find(&frames, &elements, *body)
                    }
                    Outcome::Val(other) => unreachable!("BUG: find in {other:?}"),
                    Outcome::Veto(_) => list.clone(),
                };
                dependent(&list, rest)
            }
            Term::Append { left, right } => {
                let operands = [self.eval(frame, *left), self.eval(frame, *right)];
                let parts = strict(&operands);
                let outcome = match parts.veto {
                    Some(reason) => Outcome::Veto(reason),
                    None => match (&parts.values[0], &parts.values[1]) {
                        (Value::List(left), Value::List(right)) => Outcome::Val(Value::List(
                            Rc::new(left.iter().chain(right.iter()).cloned().collect()),
                        )),
                        other => unreachable!("BUG: appending {other:?}"),
                    },
                };
                Analysis::new(outcome, parts.open, parts.ask)
            }
            Term::Filter { list, binder, body } => {
                let list = self.eval(frame, *list);
                let rest = match &list.outcome {
                    Outcome::Val(Value::List(elements)) => {
                        let elements = elements.clone();
                        let frames = self.element_frames_for(frame, term, *binder, &elements);
                        let conditions: Vec<Analysis> = frames
                            .into_iter()
                            .map(|element_frame| self.eval(element_frame, *body))
                            .collect();
                        let parts = strict(&conditions);
                        let outcome = match parts.veto {
                            Some(reason) => Outcome::Veto(reason),
                            None => Outcome::Val(Value::List(Rc::new(
                                elements
                                    .iter()
                                    .zip(&parts.values)
                                    .filter(|(_, keep)| **keep == Value::Bool(true))
                                    .map(|(element, _)| element.clone())
                                    .collect(),
                            ))),
                        };
                        Analysis::new(outcome, parts.open, parts.ask)
                    }
                    Outcome::Val(other) => unreachable!("BUG: filter over {other:?}"),
                    Outcome::Veto(_) => list.clone(),
                };
                dependent(&list, rest)
            }
            Term::Round {
                mode,
                operand,
                step,
            } => {
                let mut operands = vec![self.eval(frame, *operand)];
                if let Some(step) = step {
                    operands.push(self.eval(frame, *step));
                }
                let parts = strict(&operands);
                let outcome = match parts.veto {
                    Some(reason) => Outcome::Veto(reason),
                    None => prim::round(*mode, &parts.values[0], parts.values.get(1)),
                };
                Analysis::new(outcome, parts.open, parts.ask)
            }
            Term::First(list) | Term::Last(list) => {
                let first = matches!(program.term(term), Term::First(_));
                let list = self.eval(frame, *list);
                let rest = match &list.outcome {
                    Outcome::Val(Value::List(elements)) => {
                        let selected = if first {
                            elements.first()
                        } else {
                            elements.last()
                        };
                        match selected {
                            Some(element) => {
                                let element = element.clone();
                                self.force(&element)
                            }
                            None => Analysis::new(
                                Outcome::computation("the list is empty"),
                                BTreeSet::new(),
                                BTreeSet::new(),
                            ),
                        }
                    }
                    Outcome::Val(other) => unreachable!("BUG: first or last of {other:?}"),
                    Outcome::Veto(_) => list.clone(),
                };
                dependent(&list, rest)
            }
        }
    }

    fn element_frames_for(
        &mut self,
        frame: FrameId,
        term: TermId,
        binder: BinderId,
        elements: &Rc<Vec<Thunk>>,
    ) -> Vec<FrameId> {
        if let Some(frames) = self.element_frames.get(&(frame, term)) {
            return frames.clone();
        }
        let parent = &self.frames[frame.0];
        let instance = parent.instance;
        let env = parent.env.clone();
        let parent_binders = parent.binders.clone();
        let base = join(&parent.path, &self.program.binders[binder.0]);
        let mut frames = Vec::new();
        for (index, element) in elements.iter().enumerate() {
            let mut binders = (*parent_binders).clone();
            binders.push((binder, element.clone()));
            frames.push(self.push_frame(Frame {
                instance,
                binders: Rc::new(binders),
                env: env.clone(),
                path: join(&base, &(index + 1).to_string()),
            }));
        }
        self.element_frames.insert((frame, term), frames.clone());
        frames
    }

    fn param(&mut self, frame: FrameId, def: DefId, index: usize) -> Analysis {
        let program = self.program;
        let instance = self.instance_of(frame);
        assert_eq!(
            instance.def, def,
            "BUG: a parameter is read in its own definition"
        );
        let decl = &program.def(def).params[index];
        let key = join(&instance.path, &decl.name);
        let arg = instance.args.get(&index).cloned();
        if let Type::List(element) = &decl.ty {
            if matches!(element.as_ref(), Type::Instance(_)) {
                return self.rows(frame, def, index);
            }
        }
        if let Some(arg) = arg {
            let value = self.force(&arg);
            return self.refine(frame, def, index, value, None);
        }
        match self.request.data.get(&key) {
            Some(RequestValue::Value(value)) => {
                let value = Analysis::settled_value(place(value, self.request_zone));
                self.refine(frame, def, index, value, Some(key))
            }
            Some(RequestValue::Measure { magnitude, unit }) => {
                let Type::Measure(family) = decl.ty else {
                    unreachable!("BUG: request measure for '{key}', which is not a measure");
                };
                let family_decl = &self.program.families[family.0];
                if family_decl.owner != def
                    && family_decl
                        .units
                        .iter()
                        .any(|(_, scale)| matches!(scale, Scale::Term(_)))
                {
                    todo!("request measures for a family with a dynamic scale declared by another definition");
                }
                let (magnitude, unit) = (magnitude.clone(), *unit);
                let owner = self.frames[frame.0].instance;
                let scales = self.scale_env(family, owner);
                let scale = self.scale(&scales[&unit]);
                let parts = strict(std::slice::from_ref(&scale));
                let outcome = match parts.veto {
                    Some(reason) => Outcome::Veto(reason),
                    None => match positive(&parts.values[0]) {
                        Err(outcome) => outcome,
                        Ok(factor) => {
                            match prim::rational(&magnitude, NumericOperation::Multiply, factor) {
                                Ok(base) => Outcome::Val(Value::Measure(Measure {
                                    base,
                                    family,
                                    unit,
                                    scales: Rc::new(scales),
                                })),
                                Err(message) => Outcome::computation(message),
                            }
                        }
                    },
                };
                let value = Analysis::new(outcome, parts.open, parts.ask);
                self.refine(frame, def, index, value, Some(key))
            }
            Some(RequestValue::Rows(_)) => {
                unreachable!("BUG: request rows for '{key}', which is not an instance list")
            }
            None => match decl.default {
                Some(default) => {
                    let value = self.eval(frame, default);
                    self.refine(frame, def, index, value, None)
                }
                None if matches!(decl.ty, Type::List(_)) => {
                    Analysis::settled_value(Value::List(Rc::new(Vec::new())))
                }
                None => {
                    let keys = BTreeSet::from([key]);
                    Analysis::new(
                        Outcome::Veto(VetoReason::Missing(keys.clone())),
                        keys.clone(),
                        keys,
                    )
                }
            },
        }
    }

    fn rows(&mut self, frame: FrameId, def: DefId, index: usize) -> Analysis {
        let instance_frame = self.instance_of(frame).frame;
        let decl = &self.program.def(def).params[index];
        let key = join(&self.instance_of(frame).path, &decl.name);
        let Type::List(element) = &decl.ty else {
            unreachable!("BUG: rows of a non-list parameter");
        };
        let Type::Instance(row_def) = element.as_ref() else {
            unreachable!("BUG: rows of a list that does not hold instances");
        };
        let row_def = *row_def;
        match self.request.data.get(&key) {
            Some(RequestValue::Rows(count)) => {
                let env = self.frames[instance_frame.0].env.clone();
                let rows = (1..=*count)
                    .map(|row| {
                        let instance = self.new_instance(
                            row_def,
                            join(&key, &row.to_string()),
                            BTreeMap::new(),
                            env.clone(),
                        );
                        Thunk::Ready(Box::new(Outcome::Val(Value::Instance(instance))))
                    })
                    .collect();
                Analysis::settled_value(Value::List(Rc::new(rows)))
            }
            Some(RequestValue::Value(_) | RequestValue::Measure { .. }) => {
                unreachable!("BUG: request value for instance list '{key}' is not rows")
            }
            None => match decl.default {
                Some(default) => self.eval(instance_frame, default),
                None => Analysis::settled_value(Value::List(Rc::new(Vec::new()))),
            },
        }
    }

    fn refine(
        &mut self,
        frame: FrameId,
        def: DefId,
        index: usize,
        value: Analysis,
        provided: Option<Key>,
    ) -> Analysis {
        let predicates = self.program.def(def).params[index].predicates.clone();
        if predicates.is_empty() || !value.outcome.is_value() {
            return value;
        }
        let mut operands = vec![value];
        let mut shape = Vec::new();
        for predicate in &predicates {
            match predicate {
                Predicate::Minimum(term) | Predicate::Maximum(term) => {
                    operands.push(self.eval(frame, *term));
                    shape.push(1);
                }
                Predicate::Options(terms) => {
                    for term in terms {
                        operands.push(self.eval(frame, *term));
                    }
                    shape.push(terms.len());
                }
            }
        }
        let parts = strict(&operands);
        let outcome = match parts.veto {
            Some(reason) => Outcome::Veto(reason),
            None => {
                let value = &parts.values[0];
                let mut position = 1;
                let mut failure = None;
                for (predicate, width) in predicates.iter().zip(&shape) {
                    let bounds = &parts.values[position..position + width];
                    position += width;
                    let holds = match predicate {
                        Predicate::Minimum(_) => {
                            prim::compare(value, &bounds[0]).map(|o| o != std::cmp::Ordering::Less)
                        }
                        Predicate::Maximum(_) => prim::compare(value, &bounds[0])
                            .map(|o| o != std::cmp::Ordering::Greater),
                        Predicate::Options(_) => bounds.iter().try_fold(false, |any, option| {
                            prim::equal(value, option).map(|same| any || same)
                        }),
                    };
                    match holds {
                        Ok(true) => {}
                        Ok(false) => {
                            failure = Some(format!("the value fails its {predicate:?} refinement"));
                            break;
                        }
                        Err(message) => {
                            failure = Some(message);
                            break;
                        }
                    }
                }
                match (failure, &provided) {
                    (None, _) => Outcome::Val(value.clone()),
                    (Some(message), Some(key)) => Outcome::Veto(VetoReason::InvalidData {
                        key: key.clone(),
                        message,
                    }),
                    (Some(message), None) => Outcome::computation(message),
                }
            }
        };
        Analysis::new(outcome, parts.open, parts.ask)
    }

    fn scale_env(
        &self,
        family: super::term::FamilyId,
        owner: InstanceId,
    ) -> BTreeMap<usize, ScaleSource> {
        let family_decl = &self.program.families[family.0];
        let owner = &self.instances[owner.0];
        if owner.def != family_decl.owner {
            return family_decl
                .units
                .iter()
                .enumerate()
                .map(|(index, (_, scale))| match scale {
                    Scale::Literal(factor) => (index, ScaleSource::Literal(factor.clone())),
                    Scale::Term(_) => unreachable!(
                        "BUG: a measure literal of a family with a dynamic scale names its owner instance"
                    ),
                })
                .collect();
        }
        family_decl
            .units
            .iter()
            .enumerate()
            .map(|(index, (_, scale))| {
                let source = match scale {
                    Scale::Literal(factor) => ScaleSource::Literal(factor.clone()),
                    Scale::Term(term) => ScaleSource::Dynamic(Thunk::Eval {
                        frame: owner.frame,
                        term: *term,
                    }),
                };
                (index, source)
            })
            .collect()
    }

    fn scale(&mut self, source: &ScaleSource) -> Analysis {
        match source {
            ScaleSource::Literal(factor) => Analysis::settled_value(Value::Number(factor.clone())),
            ScaleSource::Dynamic(thunk) => self.force(thunk),
        }
    }

    /// Keeps the units on which both scale environments agree (`CORE.md` 3.3).
    fn merge_scales(
        &mut self,
        left: &Measure,
        right: &Measure,
    ) -> (Rc<BTreeMap<usize, ScaleSource>>, BTreeSet<Key>) {
        if Rc::ptr_eq(&left.scales, &right.scales) || left.scales == right.scales {
            return (left.scales.clone(), BTreeSet::new());
        }
        let mut merged = BTreeMap::new();
        let mut open = BTreeSet::new();
        for (unit, source) in left.scales.iter() {
            let Some(other) = right.scales.get(unit) else {
                continue;
            };
            if source == other {
                merged.insert(*unit, source.clone());
                continue;
            }
            let a = self.scale(source);
            let b = self.scale(other);
            open.extend(a.open.iter().cloned());
            open.extend(b.open.iter().cloned());
            if let (Outcome::Val(x), Outcome::Val(y)) = (&a.outcome, &b.outcome) {
                if x == y {
                    merged.insert(*unit, source.clone());
                }
            }
        }
        (Rc::new(merged), open)
    }

    /// The scale environment of a family whose scales are all literals.
    fn literal_scales(&self, family: FamilyId) -> Rc<BTreeMap<usize, ScaleSource>> {
        Rc::new(
            self.program.families[family.0]
                .units
                .iter()
                .enumerate()
                .map(|(index, (_, scale))| match scale {
                    Scale::Literal(factor) => (index, ScaleSource::Literal(factor.clone())),
                    Scale::Term(_) => todo!("a duration or calendar family with a dynamic scale"),
                })
                .collect(),
        )
    }

    /// The width of a range as a measure: a measure range in its own family, a date
    /// range as a duration (exact seconds) or a calendar span (whole months), as the
    /// engine does.
    fn span(&self, low: &Value, high: &Value, family: FamilyId) -> Result<Measure, Outcome> {
        match (low, high) {
            (Value::Measure(low), Value::Measure(high)) => {
                match prim::rational(&high.base, NumericOperation::Subtract, &low.base) {
                    Ok(base) => Ok(Measure {
                        base,
                        ..low.clone()
                    }),
                    Err(message) => Err(Outcome::computation(message)),
                }
            }
            (Value::Date(low), Value::Date(high)) => {
                let base = match self.program.families[family.0].kind {
                    Some(FamilyKind::Duration) => low.microseconds_until(high).map(|micros| {
                        rational_new(
                            i64::try_from(micros).expect("BUG: a date span fits i64 microseconds"),
                            1_000_000,
                        )
                    }),
                    Some(FamilyKind::Calendar) => low
                        .full_months_until(high)
                        .map(|months| rational_new(months.abs(), 1)),
                    None => unreachable!(
                        "BUG: typing allows a date span only in a duration or calendar family"
                    ),
                }
                .map_err(Outcome::computation)?;
                Ok(Measure {
                    base,
                    family,
                    unit: 0,
                    scales: self.literal_scales(family),
                })
            }
            other => unreachable!("BUG: the width of a range of {other:?}; typing rejects this"),
        }
    }

    /// A date or a time moved by a duration (exact microseconds) or a calendar
    /// period (whole months, clamped), as the engine does.
    fn shift(&self, moved: &Value, by: &Measure, subtract: bool) -> Outcome {
        let kind = self.program.families[by.family.0].kind;
        let sign = if subtract { -1 } else { 1 };
        let micros = || {
            let micros = prim::rational(
                &by.base,
                NumericOperation::Multiply,
                &rational_new(1_000_000, 1),
            )?;
            if !micros.is_integer() {
                return Err("Duration conversion requires microsecond precision.".to_string());
            }
            micros
                .numer_to_i128()
                .ok_or_else(|| "The duration is too large.".to_string())
        };
        let result = match (moved, kind) {
            (Value::Date(date), Some(FamilyKind::Duration)) => micros()
                .and_then(|micros| date.plus_microseconds(sign * micros))
                .map(Value::Date),
            (Value::Time(time), Some(FamilyKind::Duration)) => micros()
                .and_then(|micros| time.plus_microseconds(sign * micros))
                .map(Value::Time),
            (Value::Date(date), Some(FamilyKind::Calendar)) => {
                if !by.base.is_integer() {
                    Err("Cannot apply a fractional calendar offset to a date.".to_string())
                } else {
                    by.base
                        .numer_to_i128()
                        .and_then(|months| i64::try_from(months).ok())
                        .ok_or_else(|| "The calendar offset is too large.".to_string())
                        .and_then(|months| {
                            date.plus_months(if subtract { -months } else { months })
                        })
                        .map(Value::Date)
                }
            }
            other => unreachable!("BUG: shifting {other:?}; typing rejects this"),
        };
        match result {
            Ok(value) => Outcome::Val(value),
            Err(message) => Outcome::computation(message),
        }
    }

    fn op(&mut self, term: TermId, op: Op, analyses: &[Analysis]) -> Analysis {
        let parts = strict(analyses);
        if let Some(reason) = parts.veto {
            return Analysis::new(Outcome::Veto(reason), parts.open, parts.ask);
        }
        match (op, parts.values.as_slice()) {
            (Op::Mul | Op::Div, [Value::Measure(left), Value::Measure(right)])
                if !(op == Op::Div && left.family == right.family) =>
            {
                let operation = if op == Op::Mul {
                    NumericOperation::Multiply
                } else {
                    NumericOperation::Divide
                };
                let outcome = match prim::rational(&left.base, operation, &right.base) {
                    Err(message) => Outcome::computation(message),
                    Ok(base) => match self
                        .types
                        .get(&term)
                        .expect("BUG: every operation is typed")
                    {
                        Type::Number => Outcome::Val(Value::Number(base)),
                        Type::Measure(family) => {
                            let scales = self.literal_scales(*family);
                            // Shown in the family's base unit (scale 1) when it has one.
                            let unit = self.program.families[family.0]
                                .units
                                .iter()
                                .position(|(_, scale)| matches!(scale, Scale::Literal(factor) if *factor == rational_new(1, 1)))
                                .unwrap_or(0);
                            Outcome::Val(Value::Measure(Measure {
                                base,
                                family: *family,
                                unit,
                                scales,
                            }))
                        }
                        other => unreachable!("BUG: a product of measures has type {other}"),
                    },
                };
                Analysis::new(outcome, parts.open, parts.ask)
            }
            (
                Op::Add | Op::Sub,
                [moved @ (Value::Date(_) | Value::Time(_)), Value::Measure(by)],
            ) => Analysis::new(self.shift(moved, by, op == Op::Sub), parts.open, parts.ask),
            (Op::Add, [Value::Measure(by), moved @ (Value::Date(_) | Value::Time(_))]) => {
                Analysis::new(self.shift(moved, by, false), parts.open, parts.ask)
            }
            (Op::Add | Op::Sub, [Value::Measure(left), Value::Measure(right)]) => {
                let (scales, merge_open) = self.merge_scales(left, right);
                let operation = if op == Op::Add {
                    NumericOperation::Add
                } else {
                    NumericOperation::Subtract
                };
                let outcome = match prim::rational(&left.base, operation, &right.base) {
                    Ok(base) => Outcome::Val(Value::Measure(Measure {
                        base,
                        family: left.family,
                        unit: left.unit,
                        scales,
                    })),
                    Err(message) => Outcome::computation(message),
                };
                Analysis::new(outcome, union([&parts.open, &merge_open]), parts.ask)
            }
            (_, values) => Analysis::new(prim::apply(op, values), parts.open, parts.ask),
        }
    }

    fn fold(&mut self, kind: FoldKind, bodies: &[Analysis], ty: &Type) -> Analysis {
        match kind {
            FoldKind::Any => return junction(bodies, true),
            FoldKind::All => return junction(bodies, false),
            FoldKind::Count => unreachable!("BUG: count is handled without bodies"),
            _ => {}
        }
        let parts = strict(bodies);
        if let Some(reason) = parts.veto {
            return Analysis::new(Outcome::Veto(reason), parts.open, parts.ask);
        }
        let values = parts.values;
        let Some((first, rest)) = values.split_first() else {
            return match kind {
                FoldKind::Sum => match ty {
                    Type::Number => Analysis::settled_value(Value::Number(rational_new(0, 1))),
                    Type::Ratio => Analysis::settled_value(Value::Ratio(rational_new(0, 1))),
                    Type::Measure(_) => todo!(
                        "CORE.md 7.10 does not define the display unit and scales of an empty measure sum"
                    ),
                    other => unreachable!("BUG: sum of type {other}; typing rejects this"),
                },
                _ => Analysis::new(
                    Outcome::computation(format!("{kind:?} of an empty list")),
                    parts.open,
                    parts.ask,
                ),
            };
        };
        let mut accumulator = first.clone();
        let mut merge_open = BTreeSet::new();
        for value in rest {
            let outcome = match kind {
                FoldKind::Sum | FoldKind::Avg => {
                    self.add_values(&accumulator, value, &mut merge_open)
                }
                FoldKind::Product => prim::apply(Op::Mul, &[accumulator.clone(), value.clone()]),
                FoldKind::Min | FoldKind::Max => match prim::compare(value, &accumulator) {
                    Ok(ordering) => {
                        let replace = if kind == FoldKind::Min {
                            ordering == std::cmp::Ordering::Less
                        } else {
                            ordering == std::cmp::Ordering::Greater
                        };
                        Outcome::Val(if replace {
                            value.clone()
                        } else {
                            accumulator.clone()
                        })
                    }
                    Err(message) => Outcome::computation(message),
                },
                FoldKind::Count | FoldKind::Any | FoldKind::All => {
                    unreachable!("BUG: handled before the fold loop")
                }
            };
            match outcome {
                Outcome::Val(next) => accumulator = next,
                Outcome::Veto(reason) => {
                    return Analysis::new(
                        Outcome::Veto(reason),
                        union([&parts.open, &merge_open]),
                        parts.ask,
                    )
                }
            }
        }
        if kind == FoldKind::Avg {
            let count = rational_new(
                i64::try_from(values.len()).expect("BUG: list length fits i64"),
                1,
            );
            let outcome = prim::apply(Op::Div, &[accumulator, Value::Number(count)]);
            return Analysis::new(outcome, union([&parts.open, &merge_open]), parts.ask);
        }
        Analysis::new(
            Outcome::Val(accumulator),
            union([&parts.open, &merge_open]),
            parts.ask,
        )
    }

    fn add_values(
        &mut self,
        left: &Value,
        right: &Value,
        merge_open: &mut BTreeSet<Key>,
    ) -> Outcome {
        match (left, right) {
            (Value::Measure(a), Value::Measure(b)) => {
                let (scales, open) = self.merge_scales(a, b);
                merge_open.extend(open);
                match prim::rational(&a.base, NumericOperation::Add, &b.base) {
                    Ok(base) => Outcome::Val(Value::Measure(Measure {
                        base,
                        family: a.family,
                        unit: a.unit,
                        scales,
                    })),
                    Err(message) => Outcome::computation(message),
                }
            }
            _ => prim::apply(Op::Add, &[left.clone(), right.clone()]),
        }
    }

    fn scan(&mut self, frame: FrameId, default: TermId, branches: &[(TermId, TermId)]) -> Analysis {
        let Some(((condition, body), lower_branches)) = branches.split_last() else {
            return self.eval(frame, default);
        };
        let condition = self.eval(frame, *condition);
        if condition.settled() {
            return match &condition.outcome {
                Outcome::Val(Value::Bool(true)) => self.eval(frame, *body),
                Outcome::Val(Value::Bool(false)) => self.scan(frame, default, lower_branches),
                Outcome::Veto(reason) => Analysis::new(
                    Outcome::Veto(reason.clone()),
                    BTreeSet::new(),
                    BTreeSet::new(),
                ),
                Outcome::Val(other) => unreachable!("BUG: condition {other:?}"),
            };
        }
        let then = self.eval(frame, *body);
        let lower = self.scan(frame, default, lower_branches);
        choose_unsettled(&condition, then, lower)
    }

    /// `find` is `choose` from the first element (`CORE.md` 7.10, `findA` in
    /// `core/lean/LemmaCore/Analysis.lean`): the first element whose condition is true.
    /// A condition that vetoes, missing data included, vetoes the result, because an
    /// element further on is not the first match while an earlier condition is unknown.
    fn find(&mut self, frames: &[FrameId], elements: &[Thunk], body: TermId) -> Analysis {
        let mut unsettled = Vec::new();
        let mut base = Analysis::new(
            Outcome::computation("no row matches"),
            BTreeSet::new(),
            BTreeSet::new(),
        );
        for (element_frame, element) in frames.iter().zip(elements) {
            let condition = self.eval(*element_frame, body);
            if !condition.settled() {
                let then = self.force(element);
                unsettled.push((condition, then));
                continue;
            }
            match &condition.outcome {
                Outcome::Val(Value::Bool(true)) => {
                    base = self.force(element);
                    break;
                }
                Outcome::Val(Value::Bool(false)) => {}
                Outcome::Veto(reason) => {
                    base = Analysis::new(
                        Outcome::Veto(reason.clone()),
                        BTreeSet::new(),
                        BTreeSet::new(),
                    );
                    break;
                }
                Outcome::Val(other) => unreachable!("BUG: find condition {other:?}"),
            }
        }
        unsettled
            .into_iter()
            .rev()
            .fold(base, |lower, (condition, then)| {
                choose_unsettled(&condition, then, lower)
            })
    }

    fn render(&mut self, outcome: &Outcome) -> Rendered {
        match outcome {
            Outcome::Veto(reason) => Rendered::Veto(reason.clone()),
            Outcome::Val(Value::Instance(instance)) => {
                Rendered::Instance(self.instances[instance.0].path.clone())
            }
            Outcome::Val(Value::List(elements)) => Rendered::List(
                elements
                    .iter()
                    .map(|element| {
                        let element = self.force(element);
                        self.render(&element.outcome)
                    })
                    .collect(),
            ),
            Outcome::Val(value) => Rendered::Value(value.clone()),
        }
    }

    fn time_reads(&self) -> Vec<TimeRead> {
        let program = self.program;
        let Some(now) = program
            .implicits
            .iter()
            .position(|implicit| matches!(implicit.root, RootBinding::Effective))
            .map(ImplicitId)
        else {
            return Vec::new();
        };
        let mut reads = Vec::new();
        for ((frame, term), analysis) in &self.memo {
            let Term::Op { op, operands } = program.term(*term) else {
                continue;
            };
            let [left, right] = operands.as_slice() else {
                continue;
            };
            let reads_now =
                |side: &TermId| matches!(program.term(*side), Term::Implicit(id) if *id == now);
            let (other, op) = if reads_now(left) {
                (*right, *op)
            } else if reads_now(right) {
                let flipped = match op {
                    Op::Gt => Op::Lt,
                    Op::Lt => Op::Gt,
                    Op::Ge => Op::Le,
                    Op::Le => Op::Ge,
                    other => *other,
                };
                (*left, flipped)
            } else {
                continue;
            };
            if !analysis.outcome.is_value() {
                continue;
            }
            let Some(other) = self.memo.get(&(*frame, other)) else {
                unreachable!("BUG: a strict comparison evaluates both operands");
            };
            let Outcome::Val(Value::Date(at)) = &other.outcome else {
                continue;
            };
            match op {
                Op::Ge | Op::Lt => reads.push(TimeRead {
                    at: at.clone(),
                    after: false,
                }),
                Op::Gt | Op::Le => reads.push(TimeRead {
                    at: at.clone(),
                    after: true,
                }),
                Op::Is | Op::IsNot => {
                    reads.push(TimeRead {
                        at: at.clone(),
                        after: false,
                    });
                    reads.push(TimeRead {
                        at: at.clone(),
                        after: true,
                    });
                }
                _ => unreachable!("BUG: {op:?} with a date operand"),
            }
        }
        // Reads of one instant written in different offsets or granularities are one
        // read. The memo's order is arbitrary, so the kept spelling is the least by
        // offset and granularity, not the first one met (`AGENTS.md` rule 7).
        let instant = |read: &TimeRead| {
            read.at
                .utc_microseconds()
                .expect("BUG: a date that compared as a value converts to UTC")
        };
        let spelling = |read: &TimeRead| {
            (
                read.at.offset_minutes,
                matches!(read.at.granularity, Granularity::DateTime),
            )
        };
        reads.sort_by(|a, b| {
            instant(a)
                .cmp(&instant(b))
                .then(a.after.cmp(&b.after))
                .then(spelling(a).cmp(&spelling(b)))
        });
        reads.dedup_by(|later, kept| instant(later) == instant(kept) && later.after == kept.after);
        reads
    }

    fn analysis(&self, frame: FrameId, term: TermId) -> &Analysis {
        let frame = self.canonical(frame, term);
        self.memo
            .get(&(frame, term))
            .expect("BUG: every demanded term was evaluated")
    }

    fn demand_thunk(
        &self,
        thunk: &Thunk,
        out: &mut Vec<Demand>,
        seen: &mut HashSet<(FrameId, TermId)>,
    ) {
        if let Thunk::Eval { frame, term } = thunk {
            self.demand(*frame, *term, out, seen);
        }
    }

    /// Replays the demand order of `CORE.md` 7.3 to 7.11 (the demanded set, 10.1).
    fn demand(
        &self,
        frame: FrameId,
        term: TermId,
        out: &mut Vec<Demand>,
        seen: &mut HashSet<(FrameId, TermId)>,
    ) {
        let frame = self.canonical(frame, term);
        if !seen.insert((frame, term)) {
            return;
        }
        let analysis = self.analysis(frame, term);
        out.push(Demand {
            path: self.frames[frame.0].path.clone(),
            term,
            outcome: analysis.outcome.clone(),
        });
        let program = self.program;
        match program.term(term) {
            Term::Literal(_)
            | Term::Veto(_)
            | Term::Apply { .. }
            | Term::ListLiteral(_)
            | Term::EmptyList(_) => {}
            Term::Select { key, candidates } => {
                self.demand(frame, *key, out, seen);
                if let Outcome::Val(Value::Date(instant)) = &self.analysis(frame, *key).outcome {
                    if let Ok(Some(candidate)) = self.selected(instant, candidates) {
                        self.demand(frame, candidate, out, seen);
                    }
                }
            }
            Term::Rows { def, param } => {
                let instance = self.instance_of(frame);
                let decl = &program.def(*def).params[*param];
                let key = join(&instance.path, &decl.name);
                if !self.request.data.contains_key(&key) {
                    if let Some(default) = decl.default {
                        self.demand(instance.frame, default, out, seen);
                    }
                }
            }
            Term::Param { def, index } => {
                let instance = self.instance_of(frame);
                let decl = &program.def(*def).params[*index];
                let key = join(&instance.path, &decl.name);
                if let Type::List(element) = &decl.ty {
                    if matches!(element.as_ref(), Type::Instance(_)) {
                        if !self.request.data.contains_key(&key) {
                            if let Some(default) = decl.default {
                                self.demand(instance.frame, default, out, seen);
                            }
                        }
                        return;
                    }
                }
                let base_is_value = if let Some(arg) = instance.args.get(index) {
                    self.demand_thunk(arg, out, seen);
                    self.thunk_is_value(arg)
                } else if self.request.data.contains_key(&key) {
                    true
                } else if let Some(default) = decl.default {
                    self.demand(instance.frame, default, out, seen);
                    self.analysis(instance.frame, default).outcome.is_value()
                } else {
                    false
                };
                if base_is_value {
                    let terms: Vec<TermId> = decl
                        .predicates
                        .iter()
                        .flat_map(|predicate| match predicate {
                            Predicate::Minimum(term) | Predicate::Maximum(term) => vec![*term],
                            Predicate::Options(terms) => terms.clone(),
                        })
                        .collect();
                    self.demand_strict(instance.frame, &terms, out, seen);
                }
            }
            Term::Result { def, index } => {
                self.demand(frame, program.result_body(*def, *index), out, seen);
            }
            Term::Bound(binder) => {
                let thunk = self.frames[frame.0]
                    .binders
                    .iter()
                    .rev()
                    .find(|(bound, _)| bound == binder)
                    .map(|(_, thunk)| thunk.clone())
                    .expect("BUG: a bound term was evaluated inside its list operator");
                self.demand_thunk(&thunk, out, seen);
            }
            Term::Implicit(implicit) => {
                let thunk = self.frames[frame.0].env[implicit].clone();
                self.demand_thunk(&thunk, out, seen);
            }
            Term::Project { record, field } => {
                self.demand(frame, *record, out, seen);
                if let Outcome::Val(Value::Instance(instance)) =
                    &self.analysis(frame, *record).outcome
                {
                    let instance = &self.instances[instance.0];
                    let def = program.def(instance.def);
                    let field_term = def
                        .params
                        .iter()
                        .find(|param| &param.name == field)
                        .map(|param| param.term)
                        .or_else(|| {
                            def.results
                                .iter()
                                .find(|r| &r.name == field)
                                .map(|r| r.term)
                        })
                        .expect("BUG: typing resolves every projected field");
                    self.demand(instance.frame, field_term, out, seen);
                }
            }
            Term::Op { operands, .. } => self.demand_strict(frame, operands, out, seen),
            Term::And(operands) | Term::Or(operands) => {
                let absorbing = matches!(program.term(term), Term::Or(_));
                for operand in operands {
                    self.demand(frame, *operand, out, seen);
                    if self.analysis(frame, *operand).outcome
                        == Outcome::Val(Value::Bool(absorbing))
                    {
                        break;
                    }
                }
            }
            Term::Choose { default, branches } => {
                for (condition, body) in branches.iter().rev() {
                    self.demand(frame, *condition, out, seen);
                    match &self.analysis(frame, *condition).outcome {
                        Outcome::Val(Value::Bool(true)) => {
                            self.demand(frame, *body, out, seen);
                            return;
                        }
                        Outcome::Val(Value::Bool(false)) => {}
                        Outcome::Veto(_) => return,
                        Outcome::Val(other) => unreachable!("BUG: condition {other:?}"),
                    }
                }
                self.demand(frame, *default, out, seen);
            }
            Term::IsVeto(operand) => self.demand(frame, *operand, out, seen),
            Term::MeasureLiteral {
                family,
                unit,
                owner,
                ..
            } => {
                let owner_instance = match owner {
                    Some(owner) => {
                        self.demand(frame, *owner, out, seen);
                        match &self.analysis(frame, *owner).outcome {
                            Outcome::Val(Value::Instance(instance)) => Some(*instance),
                            _ => None,
                        }
                    }
                    None => Some(self.frames[frame.0].instance),
                };
                if let Some(instance) = owner_instance {
                    if let Scale::Term(scale) = &program.families[family.0].units[*unit].1 {
                        self.demand(self.instances[instance.0].frame, *scale, out, seen);
                    }
                }
            }
            Term::As { operand, unit, .. } | Term::InUnit { operand, unit, .. } => {
                self.demand(frame, *operand, out, seen);
                if let Outcome::Val(Value::Measure(measure)) =
                    &self.analysis(frame, *operand).outcome
                {
                    if let Some(ScaleSource::Dynamic(thunk)) = measure.scales.get(unit) {
                        self.demand_thunk(thunk, out, seen);
                    }
                }
            }
            Term::Map { list, .. } => self.demand(frame, *list, out, seen),
            Term::Sort { list, body, .. } => {
                self.demand(frame, *list, out, seen);
                if self.analysis(frame, *list).outcome.is_value() {
                    let frames = self
                        .element_frames
                        .get(&(frame, term))
                        .cloned()
                        .expect("BUG: element frames exist for an evaluated sort");
                    for element_frame in frames {
                        self.demand(element_frame, *body, out, seen);
                        if matches!(&self.analysis(element_frame, *body).outcome, Outcome::Veto(reason) if !reason.is_missing())
                        {
                            break;
                        }
                    }
                }
            }
            Term::Top { list, count } => self.demand_strict(frame, &[*list, *count], out, seen),
            Term::Append { left, right } => self.demand_strict(frame, &[*left, *right], out, seen),
            Term::Find { list, body, .. } => {
                self.demand(frame, *list, out, seen);
                if let Outcome::Val(Value::List(elements)) = &self.analysis(frame, *list).outcome {
                    let frames = self
                        .element_frames
                        .get(&(frame, term))
                        .cloned()
                        .expect("BUG: element frames exist for an evaluated find");
                    for (index, element_frame) in frames.into_iter().enumerate() {
                        let Some(condition) = self.memo.get(&(element_frame, *body)) else {
                            break;
                        };
                        let condition = condition.outcome.clone();
                        self.demand(element_frame, *body, out, seen);
                        if condition == Outcome::Val(Value::Bool(true)) {
                            self.demand_thunk(&elements[index], out, seen);
                            break;
                        }
                        if matches!(&condition, Outcome::Veto(reason) if !reason.is_missing()) {
                            break;
                        }
                    }
                }
            }
            Term::Fold { list, body, .. } | Term::Filter { list, body, .. } => {
                let kind = match program.term(term) {
                    Term::Fold { kind, .. } => Some(*kind),
                    _ => None,
                };
                self.demand(frame, *list, out, seen);
                if !self.analysis(frame, *list).outcome.is_value() || kind == Some(FoldKind::Count)
                {
                    return;
                }
                let frames = self
                    .element_frames
                    .get(&(frame, term))
                    .cloned()
                    .expect("BUG: element frames exist for an evaluated list operator");
                match kind {
                    Some(FoldKind::Any) | Some(FoldKind::All) => {
                        let absorbing = kind == Some(FoldKind::Any);
                        for element_frame in frames {
                            self.demand(element_frame, *body, out, seen);
                            if self.analysis(element_frame, *body).outcome
                                == Outcome::Val(Value::Bool(absorbing))
                            {
                                break;
                            }
                        }
                    }
                    _ => {
                        for element_frame in frames {
                            self.demand(element_frame, *body, out, seen);
                            if matches!(
                                &self.analysis(element_frame, *body).outcome,
                                Outcome::Veto(reason) if !reason.is_missing()
                            ) {
                                break;
                            }
                        }
                    }
                }
            }
            Term::Round { operand, step, .. } => {
                let mut operands = vec![*operand];
                operands.extend(step.iter().copied());
                self.demand_strict(frame, &operands, out, seen);
            }
            Term::First(list) | Term::Last(list) => {
                let first = matches!(program.term(term), Term::First(_));
                self.demand(frame, *list, out, seen);
                if let Outcome::Val(Value::List(elements)) = &self.analysis(frame, *list).outcome {
                    let selected = if first {
                        elements.first()
                    } else {
                        elements.last()
                    };
                    if let Some(element) = selected {
                        self.demand_thunk(element, out, seen);
                    }
                }
            }
        }
    }

    fn demand_strict(
        &self,
        frame: FrameId,
        operands: &[TermId],
        out: &mut Vec<Demand>,
        seen: &mut HashSet<(FrameId, TermId)>,
    ) {
        for operand in operands {
            self.demand(frame, *operand, out, seen);
            if matches!(
                &self.analysis(frame, *operand).outcome,
                Outcome::Veto(reason) if !reason.is_missing()
            ) {
                break;
            }
        }
    }

    fn thunk_is_value(&self, thunk: &Thunk) -> bool {
        match thunk {
            Thunk::Ready(outcome) => outcome.is_value(),
            Thunk::Eval { frame, term } => self.analysis(*frame, *term).outcome.is_value(),
        }
    }
}

/// Places the local dates of a provided value in `zone`.
fn place(value: &Value, zone: i32) -> Value {
    match value {
        Value::Date(date) => Value::Date(date.in_zone(zone)),
        Value::Time(time) => Value::Time(time.in_zone(zone)),
        Value::Range(low, high) => {
            Value::Range(Box::new(place(low, zone)), Box::new(place(high, zone)))
        }
        Value::List(elements) => Value::List(Rc::new(
            elements
                .iter()
                .map(|element| match element {
                    Thunk::Ready(outcome) => match outcome.as_ref() {
                        Outcome::Val(value) => {
                            Thunk::Ready(Box::new(Outcome::Val(place(value, zone))))
                        }
                        Outcome::Veto(_) => element.clone(),
                    },
                    Thunk::Eval { .. } => unreachable!("BUG: a provided list holds values"),
                })
                .collect(),
        )),
        other => other.clone(),
    }
}

fn positive(value: &Value) -> Result<&RationalInteger, Outcome> {
    let Value::Number(factor) = value else {
        unreachable!("BUG: a scale is a number; typing checks scale terms");
    };
    if factor.numer_is_positive() {
        Ok(factor)
    } else {
        Err(Outcome::computation(
            "a unit scale must be greater than zero",
        ))
    }
}

/// `choose` on a condition that is not settled (`CORE.md` 7.6, 10.2,
/// 10.3): the outcome follows the condition; the open keys are those of the condition,
/// the branch and what lies below it; the asked keys are those that can still yield.
fn choose_unsettled(condition: &Analysis, then: Analysis, lower: Analysis) -> Analysis {
    let outcome = match &condition.outcome {
        Outcome::Val(Value::Bool(true)) => then.outcome.clone(),
        Outcome::Val(Value::Bool(false)) => lower.outcome.clone(),
        Outcome::Veto(reason) => Outcome::Veto(reason.clone()),
        Outcome::Val(other) => unreachable!("BUG: condition {other:?}"),
    };
    let open = union([&condition.open, &then.open, &lower.open]);
    let ask = if then.can_yield() || lower.can_yield() {
        let mut ask = condition.open.clone();
        if then.can_yield() {
            ask.extend(then.ask.iter().cloned());
        }
        if lower.can_yield() {
            ask.extend(lower.ask.iter().cloned());
        }
        ask
    } else {
        BTreeSet::new()
    };
    Analysis::new(outcome, open, ask)
}

/// `and` (absorbing `false`) and `or` (absorbing `true`) (`CORE.md` 7.5).
fn junction(operands: &[Analysis], absorbing: bool) -> Analysis {
    let absorbing_value = Outcome::Val(Value::Bool(absorbing));
    let identity_value = Outcome::Val(Value::Bool(!absorbing));
    let outcome = if operands
        .iter()
        .any(|operand| operand.outcome == absorbing_value)
    {
        absorbing_value.clone()
    } else {
        operands
            .iter()
            .find(|operand| operand.outcome != identity_value)
            .map(|operand| operand.outcome.clone())
            .unwrap_or(identity_value)
    };
    if operands
        .iter()
        .any(|operand| operand.settled() && operand.outcome == absorbing_value)
    {
        return Analysis::new(outcome, BTreeSet::new(), BTreeSet::new());
    }
    let open = union(operands.iter().map(|operand| &operand.open));
    Analysis::new(outcome, open.clone(), open)
}
