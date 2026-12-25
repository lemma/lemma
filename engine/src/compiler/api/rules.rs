//! Authored rule branches with their planned dependencies and result types.
use super::schema::Schema;
use crate::compiler::lower::display::Format;
use crate::compiler::parsing::{
    ConversionTarget, ExprId, Expression, ExpressionKind as Kind, ListCommand, ListWithRows,
    ParsedValue, Reference,
};
use serde_json::{json, Value};
use std::collections::BTreeSet;

pub(super) fn rules(plan: &Schema) -> Value {
    // The same spelling can occur in an imported ratio or measure table.
    // Reuse the unit resolution of the written occurrence.
    let ratios = plan
        .formats
        .step_styles
        .get(&plan.spec_at_site(plan.public).location.file)
        .into_iter()
        .flatten()
        .filter_map(|(&(_, start, end), style)| {
            matches!(style.format.as_deref(), Some(Format::Ratio(..))).then_some((start, end))
        })
        .collect::<BTreeSet<_>>();
    let mut index = plan.direct_dependencies(plan.public);
    let mut rules = serde_json::Map::new();
    for rule in &plan.spec_at_site(plan.public).declaration.rules {
        let name = &rule.name;
        let mut branches = Vec::with_capacity(rule.unless_clauses.len() + 1);
        let mut default = json!({});
        default["result"] = expression(plan, &ratios, &rule.expression);
        branches.push(default);
        for clause in &rule.unless_clauses {
            let mut arm = json!({});
            arm["condition"] = expression(plan, &ratios, &clause.condition);
            arm["result"] = expression(plan, &ratios, &clause.result);
            branches.push(arm);
        }
        let dependencies = index
            .of(name)
            .expect("BUG: every planned local rule is indexed");
        let mut body = json!({"path": [], "depends_on_rules": dependencies});
        body["type"] = super::schema::member_type(plan, name);
        body["branches"] = Value::Array(branches);
        rules.insert(name.clone(), body);
    }
    Value::Object(rules)
}

fn scalar(ratio: bool, value: &ParsedValue) -> Value {
    let mut out = json!({"result":value.to_string()});
    match value {
        ParsedValue::Number(n) => out["number"] = n.to_string().into(),
        ParsedValue::NumberWithUnit(n, unit) => {
            let family = if ratio { "ratio" } else { "measure" };
            out[family] = json!({(unit):n.to_string()});
            out["unit"] = unit.clone().into();
        }
        ParsedValue::Text(t) => out["text"] = t.clone().into(),
        ParsedValue::Boolean(b) => out["boolean"] = bool::from(b).into(),
        ParsedValue::Date(d) => out["date"] = d.to_string().into(),
        ParsedValue::Time(t) => out["time"] = t.to_string().into(),
        ParsedValue::Range(..) => unreachable!("BUG: a range endpoint is scalar"),
    }
    out
}

fn reference(plan: &Schema, r: &Reference, qualifier: Option<usize>) -> Value {
    if let Some(len) = qualifier {
        let path = r.full_path();
        let mut field = json!({"type":"row_field","field":path[len..].join(".")});
        if len > 0 {
            field["qualifier"] = json!(&path[..len]);
        }
        return field;
    }
    let is_rule = if let Some(head) = r.segments.first() {
        if plan.formats.references.rules[&plan.public].contains_key(head) {
            let path = r.full_path();
            return json!({"type":"spec_member","base":head,"member":path[1..].join(".")});
        }
        let path = r
            .segments
            .iter()
            .cloned()
            .map(crate::runtime::Segment::Application)
            .collect::<Vec<_>>();
        let execution = &plan.execution;
        execution
            .key_at(plan.instant, &path)
            .and_then(|key| execution.site_at(&key))
            .is_some_and(|d| {
                execution.sources().definitions[d]
                    .label(&r.name)
                    .is_some_and(|l| plan.formats.formulas.is_rule(d, l))
            })
    } else {
        plan.formats.references.rules[&plan.public].contains_key(&r.name)
    };
    json!({"type":if is_rule {"rule"} else {"data"},"name":r.to_string()})
}

fn command(list: Value, command: &ListCommand, mut take: impl FnMut(ExprId) -> Value) -> Value {
    let mut node = json!({"type":"list_command","command":command.keyword()});
    node["list"] = list;
    let mut args = Vec::new();
    if let ListCommand::Sort { descending, .. } = command {
        node["direction"] = if *descending { "desc" } else { "asc" }.into();
    }
    match command {
        ListCommand::With {
            rows: ListWithRows::FieldPairs(fields),
        } => {
            for (field, id) in fields {
                let mut pair = json!({"type":"row_field_value","field":field.to_string()});
                pair["value"] = take(*id);
                args.push(pair);
            }
        }
        ListCommand::Key { fields } => {
            args.extend(
                fields
                    .iter()
                    .map(|field| json!({"type":"data","name":field.to_string()})),
            );
        }
        _ => command.for_each_child(|id| args.push(take(id))),
    }
    node["args"] = Value::Array(args);
    node
}

// The parser stores one tree in postorder. Move children into each new JSON
// object. Passing a whole subtree to json! would serialize it again per level.
fn expression(plan: &Schema, ratios: &BTreeSet<(usize, usize)>, expr: &Expression) -> Value {
    let mut nodes: Vec<Option<Value>> = Vec::with_capacity(expr.table.len());
    for id in expr.table.ids() {
        let mut take = |i: ExprId| {
            nodes[i.index()]
                .take()
                .expect("BUG: each expression has a single parent")
        };
        let kind = expr.table.kind(id);
        let node = match kind {
            Kind::Literal(v) => {
                let at = expr
                    .table
                    .source(id)
                    .expect("BUG: an authored literal has a source")
                    .span;
                let ratio = ratios.contains(&(at.start, at.end));
                let mut out = match v {
                    ParsedValue::Range(a, b) => {
                        json!({"result":v.to_string(),"range":{"from":scalar(ratio,a),"to":scalar(ratio,b)}})
                    }
                    _ => scalar(ratio, v),
                };
                out["type"] = "literal".into();
                out
            }
            Kind::Reference(r) => {
                let at = expr
                    .table
                    .source(id)
                    .expect("BUG: an authored reference has a source")
                    .span;
                reference(
                    plan,
                    r,
                    plan.formats
                        .formulas
                        .row_qualifier(plan.public, at.start, at.end),
                )
            }
            Kind::ImplicitRowValue => json!({"type":"row_value"}),
            Kind::Veto(v) => {
                let mut out = json!({"type":"veto"});
                if let Some(message) = &v.message {
                    out["message"] = message.clone().into();
                }
                out
            }
            Kind::ListType { element } => {
                json!({"type":"literal","list":[],"result":element.to_string()})
            }
            Kind::List => json!({"type":"literal","list":[],"result":"list"}),
            Kind::ListCommand { list, command: cmd } => command(take(*list), cmd, take),
            Kind::Logical {
                connective,
                first,
                steps,
            } => {
                let mut out = json!({"type":connective.keyword()});
                let children =
                    std::iter::once(take(*first)).chain(steps.iter().map(|s| take(s.operand)));
                out["operands"] = Value::Array(children.collect());
                out
            }
            Kind::Arithmetic { first, steps } => {
                let mut out = json!({"type":"arithmetic"});
                out["first"] = take(*first);
                out["steps"] = Value::Array(
                    steps
                        .iter()
                        .map(|step| {
                            let mut row = json!({"op":step.op});
                            row["operand"] = take(step.operand);
                            row
                        })
                        .collect(),
                );
                out
            }
            Kind::Comparison(a, op, b) => {
                let mut out = json!({"type":"comparison","op":op});
                out["left"] = take(*a);
                out["right"] = take(*b);
                out
            }
            Kind::UnitConversion(arg, target) => {
                let next = match target {
                    ConversionTarget::Type(ty) => json!({"type":ty}),
                    ConversionTarget::Unit { unit_name } => json!({"unit":{"unit_name":unit_name}}),
                };
                let mut out = if matches!(expr.table.kind(*arg), Kind::UnitConversion(..)) {
                    take(*arg)
                } else {
                    let mut out = json!({"type":"unit_conversion","targets":[]});
                    out["operand"] = take(*arg);
                    out
                };
                out["targets"]
                    .as_array_mut()
                    .expect("BUG: conversion has targets")
                    .push(next);
                out
            }
            Kind::RangeLiteral(lo, hi) => {
                let mut out = json!({"type":"range_literal"});
                out["from"] = take(*lo);
                out["to"] = take(*hi);
                out
            }
            Kind::RangeContainment(value, range) => {
                let mut out = json!({"type":"range_containment"});
                out["value"] = take(*value);
                out["range"] = take(*range);
                out
            }
            Kind::Member { base, path } => {
                let mut out = json!({"type":"member","member":path.to_string()});
                out["base"] = take(*base);
                out
            }
            Kind::StepRounding {
                operand,
                mode,
                step,
            } => {
                let mut out = json!({"type":"step_rounding","mode":mode});
                out["operand"] = take(*operand);
                if let Some(step) = step {
                    out["step"] = take(*step);
                }
                out
            }
            Kind::DateRelative(k, arg) => {
                unary(json!({"type":"date_relative","kind":k}), take(*arg))
            }
            Kind::DateCalendar(k, u, arg) => unary(
                json!({"type":"date_calendar","kind":k,"unit":u}),
                take(*arg),
            ),
            Kind::PastFutureRange(k, arg) => {
                unary(json!({"type":"past_future_range","kind":k}), take(*arg))
            }
            Kind::RangeBound(b, arg) => unary(
                json!({"type":"range_bound","bound":b.to_string()}),
                take(*arg),
            ),
            Kind::LogicalNegation(arg, _) => unary(json!({"type":"not"}), take(*arg)),
            Kind::MathematicalComputation(op, arg) => {
                unary(json!({"type":"math","op":op.to_string()}), take(*arg))
            }
            Kind::ResultIsVeto(arg) => unary(json!({"type":"is_veto"}), take(*arg)),
        };
        nodes.push(Some(node));
    }
    nodes[expr.root.index()]
        .take()
        .expect("BUG: expression root has a value")
}

fn unary(mut node: Value, operand: Value) -> Value {
    node["operand"] = operand;
    node
}
