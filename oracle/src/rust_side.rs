//! The intermediate program as a Rust core program, and its evaluation.

use std::collections::BTreeSet;

use lemma_core::check::{check, Checked};
use lemma_core::eval::{self, Rendered, RequestValue};
use lemma_core::rational::{rational_new, RationalInteger};
use lemma_core::term::{self, BinderId, DefId, Predicate, ProgramBuilder, Term, TermId, Type};
use lemma_core::value::{Outcome, Value, VetoReason};
use serde_json::{json, Value as Json};

use crate::gen::ROOT;
use crate::ir::{Expr, FoldKind, ListOp, OpKind, Program, Ty, INNER};
use crate::Datum;

fn core_type(ty: Ty) -> Type {
    match ty {
        Ty::Num => Type::Number,
        Ty::Bool => Type::Bool,
        Ty::Inner => Type::Instance(DefId(INNER)),
    }
}

fn core_op(op: OpKind) -> term::Op {
    match op {
        OpKind::Add => term::Op::Add,
        OpKind::Sub => term::Op::Sub,
        OpKind::Mul => term::Op::Mul,
        OpKind::Div => term::Op::Div,
        OpKind::Gt => term::Op::Gt,
        OpKind::Lt => term::Op::Lt,
        OpKind::Ge => term::Op::Ge,
        OpKind::Le => term::Op::Le,
        OpKind::Is => term::Op::Is,
        OpKind::IsNot => term::Op::IsNot,
        OpKind::Not => term::Op::Not,
    }
}

fn core_fold(kind: FoldKind) -> term::FoldKind {
    match kind {
        FoldKind::Sum => term::FoldKind::Sum,
        FoldKind::Avg => term::FoldKind::Avg,
        FoldKind::Product => term::FoldKind::Product,
        FoldKind::Min => term::FoldKind::Min,
        FoldKind::Max => term::FoldKind::Max,
        FoldKind::Count => term::FoldKind::Count,
        FoldKind::Any => term::FoldKind::Any,
        FoldKind::All => term::FoldKind::All,
    }
}

fn build_term(b: &mut ProgramBuilder, expr: &Expr) -> TermId {
    match expr {
        Expr::Num(numer, denom) => b.number(*numer, *denom),
        Expr::Bool(value) => b.boolean(*value),
        Expr::Veto(message) => b.veto(message.as_deref()),
        Expr::Param { def, index } => b.term(Term::Param {
            def: DefId(*def),
            index: *index,
        }),
        Expr::Result { def, index } => b.term(Term::Result {
            def: DefId(*def),
            index: *index,
        }),
        Expr::Bound(binder) => b.bound(BinderId(*binder)),
        Expr::Op(op, operands) => {
            let operands = operands.iter().map(|o| build_term(b, o)).collect();
            b.op(core_op(*op), operands)
        }
        Expr::And(operands) => {
            let operands = operands.iter().map(|o| build_term(b, o)).collect();
            b.and(operands)
        }
        Expr::Or(operands) => {
            let operands = operands.iter().map(|o| build_term(b, o)).collect();
            b.or(operands)
        }
        Expr::Choose(default, branches) => {
            let default = build_term(b, default);
            let branches = branches
                .iter()
                .map(|(condition, body)| (build_term(b, condition), build_term(b, body)))
                .collect();
            b.choose(default, branches)
        }
        Expr::IsVeto(operand) => {
            let operand = build_term(b, operand);
            b.is_veto(operand)
        }
        Expr::Apply { def, name, args } => {
            let args = args
                .iter()
                .map(|(index, arg)| (*index, build_term(b, arg)))
                .collect();
            b.apply(DefId(*def), name, args)
        }
        Expr::Project(record, field) => {
            let record = build_term(b, record);
            b.project(record, field)
        }
        Expr::List(elements, ty) if elements.is_empty() => b.empty_list(core_type(*ty)),
        Expr::List(elements, _) => {
            let elements = elements.iter().map(|e| build_term(b, e)).collect();
            b.list(elements)
        }
        Expr::Binding {
            op,
            list,
            binder,
            body,
        } => {
            let list = build_term(b, list);
            let body = build_term(b, body);
            let binder = BinderId(*binder);
            match op {
                ListOp::Map => b.map(list, binder, body),
                ListOp::Fold(kind) => b.fold(core_fold(*kind), list, binder, body),
                ListOp::Filter => b.filter(list, binder, body),
                ListOp::Find => b.find(list, binder, body),
            }
        }
        Expr::First(list) => {
            let list = build_term(b, list);
            b.first(list)
        }
        Expr::Last(list) => {
            let list = build_term(b, list);
            b.last(list)
        }
    }
}

/// Builds and checks the program. A program the static semantics rejects is a
/// generator bug.
pub fn build(program: &Program) -> Checked {
    let mut b = ProgramBuilder::new();
    let defs: Vec<DefId> = program.defs.iter().map(|def| b.def(&def.name)).collect();
    for name in &program.binders {
        b.binder(name);
    }
    for (def, decl) in defs.iter().zip(&program.defs) {
        for param in &decl.params {
            let default = param.default.as_ref().map(|d| build_term(&mut b, d));
            let mut predicates = Vec::new();
            if let Some(minimum) = param.minimum {
                predicates.push(Predicate::Minimum(b.number(minimum, 1)));
            }
            if let Some(maximum) = param.maximum {
                predicates.push(Predicate::Maximum(b.number(maximum, 1)));
            }
            b.param(*def, &param.name, core_type(param.ty), default, predicates);
        }
    }
    let results: Vec<Vec<TermId>> = defs
        .iter()
        .zip(&program.defs)
        .map(|(def, decl)| {
            decl.results
                .iter()
                .map(|result| b.result(*def, &result.name))
                .collect()
        })
        .collect();
    for (ids, decl) in results.iter().zip(&program.defs) {
        for (id, result) in ids.iter().zip(&decl.results) {
            let body = build_term(&mut b, &result.body);
            b.define(*id, body);
        }
    }
    match check(b.finish()) {
        Ok(checked) => checked,
        Err(errors) => panic!(
            "BUG: the generator built a program the static semantics rejects: {}\n{}",
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; "),
            program.render()
        ),
    }
}

pub fn request(data: &[(String, Datum)]) -> eval::Request {
    eval::Request {
        now: term::parse_date("2025-01-01"),
        data: data
            .iter()
            .map(|(key, datum)| {
                let value = match datum {
                    Datum::Num(n) => Value::Number(rational_new(*n, 1)),
                    Datum::Bool(b) => Value::Bool(*b),
                };
                (key.clone(), RequestValue::Value(value))
            })
            .collect(),
    }
}

fn rational(value: &RationalInteger) -> String {
    let reduced = RationalInteger::try_reduce_ref(value).expect("BUG: small rationals reduce");
    format!(
        "{}/{}",
        reduced.numer_to_string(),
        reduced.denom_to_string()
    )
}

fn keys(set: &BTreeSet<String>) -> Json {
    Json::Array(set.iter().cloned().map(Json::String).collect())
}

fn outcome(outcome: &Outcome, rendered: &Rendered) -> Json {
    match outcome {
        Outcome::Val(Value::Number(value)) => json!({ "value": rational(value) }),
        Outcome::Val(Value::Bool(value)) => json!({ "value": value }),
        Outcome::Val(Value::Instance(_)) => match rendered {
            Rendered::Instance(path) => json!({ "instance": path }),
            other => panic!("BUG: an instance renders as its path, not {other:?}"),
        },
        Outcome::Val(other) => panic!("BUG: a root result of a generated program is {other:?}"),
        Outcome::Veto(VetoReason::Missing(missing)) => {
            json!({ "veto": "missing", "keys": keys(missing) })
        }
        Outcome::Veto(VetoReason::Computation(_)) => json!({ "veto": "computation" }),
        Outcome::Veto(VetoReason::InvalidData { key, .. }) => {
            json!({ "veto": "invalid_data", "key": key })
        }
        Outcome::Veto(VetoReason::User(message)) => json!({ "veto": "user", "message": message }),
    }
}

/// Evaluates the root; per result its name, outcome, open keys and asked keys, in
/// the format of the Lean oracle.
pub fn evaluate(checked: &Checked, data: &[(String, Datum)]) -> Vec<Json> {
    let evaluation = eval::evaluate(checked, DefId(ROOT), &request(data));
    evaluation
        .results
        .iter()
        .map(|report| {
            json!({
                "name": report.name,
                "outcome": outcome(&report.outcome, &report.rendered),
                "open": keys(&report.open),
                "ask": keys(&report.missing),
            })
        })
        .collect()
}
