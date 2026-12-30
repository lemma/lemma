use super::{error, Elem, Error, Format, Graph, Meas, Scope};
use crate::compiler::parsing::{arena::ExprId, display_expression, Expression, RoundingMode};
use crate::DiagnosticKind as Code;
use std::sync::Arc;

// Render the operand only on failure. Nested rounding operations share one table.
pub(super) struct Bare {
    pub owner: usize,
    pub source: Arc<Expression>,
    pub operand: ExprId,
    pub mode: RoundingMode,
}

impl Bare {
    pub(super) fn error(&self, g: &Graph, scopes: &[Scope], id: usize, elem: &Elem) -> Error {
        let node = &g.nodes[id];
        let operand = display_expression(&self.source.table, self.operand);
        let mode = self.mode;
        let (kind, unit) = match elem {
            Elem::Measure(Meas::Ratio) => ("ratio", String::from("percent")),
            Elem::Measure(Meas::Dimension(factors)) => {
                let style = g.formats.get(&node.parts[0]).cloned().or_else(|| {
                    g.dimension_format(scopes, self.owner, elem, None)
                        .expect("BUG: display lookup has no boundary checks")
                });
                let Some(Format::Amount { name, receiver, .. }) = style.as_deref() else {
                    let dimensions = factors
                        .iter()
                        .map(|&(m, power)| {
                            let dimension = if m == 0 {
                                "duration"
                            } else {
                                g.measures
                                    .names
                                    .iter()
                                    .find_map(|((_, name), &id)| (id == m).then_some(name.as_str()))
                                    .expect("BUG: a measure dimension has a declaration")
                            };
                            if power == 1 {
                                dimension.to_owned()
                            } else {
                                format!("{dimension}^{power}")
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(" * ");
                    return error(Code::InvalidRounding,
                        &node.at,
                        format!("Cannot use '{mode}' on '{operand}'. Round to a step instead, in a unit with dimensions {dimensions}."),
                    );
                };
                let unit = if receiver.is_empty()
                    || name.contains('.')
                    || g.bare_unit(scopes, self.owner, name, &node.at)
                        .is_ok_and(|unit| unit.is_some())
                {
                    name.clone()
                } else {
                    format!("{}.{name}", crate::compiler::api::path_string(receiver))
                };
                ("measure", unit)
            }
            _ => unreachable!("BUG: rounding step suggestions require an amount"),
        };
        error(Code::InvalidRounding,
            &node.at,
            format!("Cannot use '{mode}' on {kind} '{operand}'. Round to a step instead, for example '{operand} -> {mode} 1 {unit}'."),
        )
    }
}
