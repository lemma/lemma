use lemma_engine::parsing::arena::ExprRef;
use lemma_engine::parsing::ast::{
    ComparisonComputation, DataValue, Expression, ExpressionKind, LemmaData, LemmaRule, LemmaSpec,
    ParentType, PrimitiveKind, TypeConstraintCommand,
};
use lemma_engine::parsing::source::Source;
use lemma_engine::parsing::ParsedValue as Value;
use lemma_engine::Engine;
use serde::Serialize;
use std::fmt;

#[derive(Debug, Serialize)]
pub struct Recommendation {
    /// Advisory prose only. Does not encode which temporal slice was analyzed.
    pub message: String,
    pub repository: Option<String>,
    pub spec: String,
    pub effective_from: Option<lemma_engine::parsing::ast::DateTimeValue>,
    pub source_location: Source,
}

impl fmt::Display for Recommendation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "In spec '{}'", self.spec)?;
        match &self.effective_from {
            Some(dt) => write!(f, " (effective from {dt})")?,
            None => write!(f, " (effective from beginning)")?,
        }
        write!(f, ": {}", self.message)?;
        write!(
            f,
            " at {}:{}:{}",
            self.source_location.source_type,
            self.source_location.span.line,
            self.source_location.span.col
        )
    }
}

pub fn recommendations(engine: &Engine) -> Vec<serde_json::Value> {
    quality(engine)
        .into_iter()
        .map(|r| {
            let source = r.source_location;
            serde_json::json!({
                "message": r.message,
                "spec": r.spec,
                "repository": r.repository,
                "effective_from": r.effective_from,
                "source": {
                    "attribute": source.source_type.to_string(),
                    "line": source.span.line,
                    "column": source.span.col,
                    "length": source.span.end - source.span.start
                }
            })
        })
        .collect()
}

pub fn quality(engine: &Engine) -> Vec<Recommendation> {
    let mut out = Vec::new();
    for spec in engine.specs().filter(|spec| spec.dependency.is_none()) {
        analyze_spec(spec.repository.clone(), &spec.declaration, &mut out);
    }
    out.sort_by(|a, b| {
        (
            a.repository.as_deref().unwrap_or(""),
            a.spec.as_str(),
            a.source_location.span.line,
            a.source_location.span.col,
            a.source_location.span.start,
        )
            .cmp(&(
                b.repository.as_deref().unwrap_or(""),
                b.spec.as_str(),
                b.source_location.span.line,
                b.source_location.span.col,
                b.source_location.span.start,
            ))
    });
    out
}

fn analyze_spec(repository: Option<String>, spec: &LemmaSpec, out: &mut Vec<Recommendation>) {
    for data in &spec.data {
        analyze_data(repository.clone(), spec, data, out);
    }
    for rule in &spec.rules {
        analyze_rule(repository.clone(), spec, rule, out);
    }
}

fn analyze_data(
    repository: Option<String>,
    spec: &LemmaSpec,
    data: &LemmaData,
    out: &mut Vec<Recommendation>,
) {
    if let DataValue::Import { .. } = &data.value {
        return;
    }

    let DataValue::Definition {
        base,
        constraints,
        value: _,

        list: None,
    } = &data.value
    else {
        return;
    };

    let name = data.reference.name.clone();
    let constraints = constraints.as_deref().unwrap_or(&[]);
    let has_help = constraints
        .iter()
        .any(|row| matches!(row.command, TypeConstraintCommand::Help));
    let has_option = constraints.iter().any(|row| {
        matches!(
            row.command,
            TypeConstraintCommand::Option | TypeConstraintCommand::Options
        )
    });
    let has_minimum = constraints.iter().any(|row| {
        matches!(
            row.command,
            TypeConstraintCommand::Minimum | TypeConstraintCommand::Above
        )
    });
    let has_maximum = constraints.iter().any(|row| {
        matches!(
            row.command,
            TypeConstraintCommand::Maximum | TypeConstraintCommand::Below
        )
    });

    for row in constraints {
        if !row.deprecated_without_colon {
            continue;
        }
        out.push(Recommendation {
            message: "`-> unit name value` is deprecated; use `-> unit name: value`.".to_string(),
            repository: repository.clone(),
            spec: spec.name.clone(),
            effective_from: spec.effective_from.to_option(),
            source_location: row.source_location.clone(),
        });
    }

    if !has_help {
        out.push(Recommendation {
            message: format!(
                "`{name}` has no `-> help`. Consider adding a message to help users understand this data."
            ),
            repository: repository.clone(),
            spec: spec.name.clone(),
            effective_from: spec.effective_from.to_option(),
            source_location: data.source_location.clone(),
        });
    }

    if is_primitive_bounded_quantity(base.as_ref()) && (!has_minimum || !has_maximum) {
        let gap = match (has_minimum, has_maximum) {
            (false, false) => "no `-> minimum` or `-> maximum`",
            (true, false) => "no `-> maximum`",
            (false, true) => "no `-> minimum`",
            (true, true) => unreachable!("BUG: both bounds present but entered missing-bounds arm"),
        };
        out.push(Recommendation {
            message: format!(
                "`{name}` has {gap}. Consider adding bounds so out-of-range values are rejected."
            ),
            repository: repository.clone(),
            spec: spec.name.clone(),
            effective_from: spec.effective_from.to_option(),
            source_location: data.source_location.clone(),
        });
    }

    if is_primitive_text(base.as_ref()) && !has_option {
        out.push(Recommendation {
            message: format!(
                "`{name}` accepts any text. Adding `-> option` values allows forms and APIs to offer options."
            ),
            repository,
            spec: spec.name.clone(),
            effective_from: spec.effective_from.to_option(),
            source_location: data.source_location.clone(),
        });
    }
}

fn unwrap_parent_type(base: Option<&ParentType>) -> Option<&ParentType> {
    let mut current = base;
    loop {
        match current {
            Some(ParentType::Qualified { inner, .. } | ParentType::Ranged { inner }) => {
                current = Some(inner.as_ref());
            }
            other => return other,
        }
    }
}

fn is_primitive_text(base: Option<&ParentType>) -> bool {
    matches!(
        unwrap_parent_type(base),
        Some(ParentType::Primitive {
            primitive: PrimitiveKind::Text
        })
    )
}

fn is_primitive_bounded_quantity(base: Option<&ParentType>) -> bool {
    matches!(
        unwrap_parent_type(base),
        Some(ParentType::Primitive {
            primitive: PrimitiveKind::Number | PrimitiveKind::Measure | PrimitiveKind::Ratio
        })
    )
}

fn analyze_rule(
    repository: Option<String>,
    spec: &LemmaSpec,
    rule: &LemmaRule,
    out: &mut Vec<Recommendation>,
) {
    walk_expr_for_ambiguous_and(repository.clone(), spec, rule.expression.root(), out);
    for unless in &rule.unless_clauses {
        walk_expr_for_ambiguous_and(repository.clone(), spec, unless.condition.root(), out);
        walk_expr_for_ambiguous_and(repository.clone(), spec, unless.result.root(), out);
    }

    analyze_redundant_boolean_default_unless(repository.clone(), spec, rule, out);

    if is_boolean_literal(&rule.expression)
        && !rule.unless_clauses.is_empty()
        && rule
            .unless_clauses
            .iter()
            .all(|u| matches!(u.result.root_kind(), ExpressionKind::Veto(_)))
    {
        out.push(Recommendation {
            message: format!(
                "`{}` treats a yes/no outcome as veto. Consider `false` or `no` when denying — veto means there is no answer, and it blocks every rule that depends on this one.",
                rule.name
            ),
            repository,
            spec: spec.name.clone(),
            effective_from: spec.effective_from.to_option(),
            source_location: rule.source_location.clone(),
        });
    }
}

fn boolean_literal_truth(expr: &Expression) -> Option<bool> {
    match expr.root_kind() {
        ExpressionKind::Literal(Value::Boolean(b)) => Some(bool::from(*b)),
        _ => None,
    }
}

fn analyze_redundant_boolean_default_unless(
    repository: Option<String>,
    spec: &LemmaSpec,
    rule: &LemmaRule,
    out: &mut Vec<Recommendation>,
) {
    if rule.unless_clauses.len() != 1 {
        return;
    }
    let unless = &rule.unless_clauses[0];
    if boolean_literal_truth(&rule.expression) != Some(false) {
        return;
    }
    if boolean_literal_truth(&unless.result) != Some(true) {
        return;
    }
    let condition = format!("{}", unless.condition);
    out.push(Recommendation {
        message: format!(
            "`{}` uses `no` (or `false`) with a single `unless … then yes`. Equivalent to `{condition}`; use a direct expression instead.",
            rule.name
        ),
        repository,
        spec: spec.name.clone(),
        effective_from: spec.effective_from.to_option(),
        source_location: rule.source_location.clone(),
    });
}

fn is_boolean_literal(expr: &Expression) -> bool {
    boolean_literal_truth(expr).is_some()
}

/// Conjunct shape for ambiguous `and` detection (AST only). `not` needs no probe:
/// `not x and y` does not parse, `not(x) and y` states its scope.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BoolConjunct {
    Bare,
    IsFalse,
    Other,
}

fn classify_bool_conjunct(expr: ExprRef<'_, ExpressionKind>) -> BoolConjunct {
    match expr.kind() {
        ExpressionKind::Reference(_) => BoolConjunct::Bare,
        ExpressionKind::Comparison(left, ComparisonComputation::Is, right)
            if matches!(expr.child(*left).kind(), ExpressionKind::Reference(_))
                && matches!(
                    expr.child(*right).kind(),
                    ExpressionKind::Literal(Value::Boolean(value)) if !bool::from(*value)
                ) =>
        {
            BoolConjunct::IsFalse
        }
        _ => BoolConjunct::Other,
    }
}

fn is_ambiguous_logical_and(
    left: ExprRef<'_, ExpressionKind>,
    right: ExprRef<'_, ExpressionKind>,
) -> bool {
    matches!(
        (classify_bool_conjunct(left), classify_bool_conjunct(right)),
        (BoolConjunct::Bare, BoolConjunct::IsFalse) | (BoolConjunct::IsFalse, BoolConjunct::Bare)
    )
}

const AMBIGUOUS_AND_MESSAGE: &str = "Boolean `and` mixes a bare name with `is false`. Readers misread scope. Prefer parallel probes (`x is false and y is true`) or parentheses.";

/// Pre-order walk over every node reachable from `expr`, without recursion.
///
/// A flat `and` chain is one left fold, so only its first two operands can form the ambiguous
/// pair: the fold's inner node holds them and every other step has a compound left side.
fn walk_expr_for_ambiguous_and(
    repository: Option<String>,
    spec: &LemmaSpec,
    expr: ExprRef<'_, ExpressionKind>,
    out: &mut Vec<Recommendation>,
) {
    let mut pending = vec![expr];
    while let Some(node) = pending.pop() {
        if let ExpressionKind::Logical {
            connective: lemma_engine::parsing::ast::LogicalConnective::And,
            first,
            steps,
        } = node.kind()
        {
            let first_step = steps
                .first()
                .expect("BUG: logical and chain must have at least one step");
            if is_ambiguous_logical_and(node.child(*first), node.child(first_step.operand)) {
                out.push(Recommendation {
                    message: AMBIGUOUS_AND_MESSAGE.to_string(),
                    repository: repository.clone(),
                    spec: spec.name.clone(),
                    effective_from: spec.effective_from.to_option(),
                    source_location: first_step.source_location.clone(),
                });
            }
        }
        node.push_children(&mut pending);
    }
}
