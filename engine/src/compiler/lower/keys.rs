//! Literal keys use Core's scalar equality and half-open interval comparison.
use super::{error, Error, Form, Graph, Op, Span};
use crate::compiler::DecimalNumber;
use crate::runtime::eval::{
    cells::{value_bool, value_num},
    heap::{Cell, Draft, Heap},
    orders::{conflict, empty_part, ordered_range},
};
use crate::runtime::math::rationals::{multiply, Exact};

use std::collections::BTreeSet;

struct Part {
    id: usize,
    size: Option<Vec<usize>>,
}

fn literal(graph: &Graph, heap: &mut Heap, expr: usize) -> Result<Option<Part>, Error> {
    let node = &graph.nodes[expr];
    if !matches!(node.form, Form::Range) {
        return key_endpoint(graph, heap, expr);
    }
    let Some(a) = key_endpoint(graph, heap, node.parts[0])? else {
        return Ok(None);
    };
    let Some(b) = key_endpoint(graph, heap, node.parts[1])? else {
        return Ok(None);
    };
    if a.size != b.size {
        return Err(error(
            &node.at,
            "key endpoints require comparable unit sizes",
        ));
    }
    Ok(Some(Part {
        id: ordered_range(heap, a.id, b.id),
        size: a.size,
    }))
}

fn key_endpoint(graph: &Graph, heap: &mut Heap, expr: usize) -> Result<Option<Part>, Error> {
    let mut node = &graph.nodes[expr];
    while matches!(
        node.form,
        Form::Date | Form::Time | Form::Primitive(Op::ToRatio)
    ) {
        node = &graph.nodes[node.parts[0]];
    }
    let mut size = None;
    let id = match &node.form {
        Form::Boolean(b) => value_bool(heap, *b),
        Form::Text(s) => heap.intern(Draft::Text(s)),
        Form::Number(n) => value_num(heap, n.clone()),
        Form::Primitive(Op::Mul) => {
            let Form::Number(n) = &graph.nodes[node.parts[0]].form else {
                return Ok(None);
            };
            let Form::NamedUnit(unit) = &graph.nodes[node.parts[1]].form else {
                return Ok(None);
            };
            let receiver = graph.nodes[node.parts[1]].parts[0];
            let sizes = graph.measures.size_ids(receiver, unit);
            let constants = &graph.measures.constants;
            if let Some(scale) = constants.get(&unit.size).filter(|v| {
                sizes.iter().all(|id| {
                    constants
                        .get(id)
                        .is_some_and(|s| crate::runtime::math::rationals::same(s, v))
                })
            }) {
                let Exact::Value(amount) = multiply(n, scale) else {
                    return Err(error(
                        &node.at,
                        "literal exceeds the exact arithmetic limit",
                    ));
                };
                value_num(heap, amount)
            } else {
                size = Some(sizes.to_vec());
                value_num(heap, n.clone())
            }
        }
        _ => return Ok(None),
    };
    Ok(Some(Part { id, size }))
}

/// The expression a consumer binds to an input that has one application. The
/// inputs of a row can differ per row, so a read of those stays as it is.
fn bound(graph: &Graph, rows: &BTreeSet<super::MemberId>, mut expr: usize) -> usize {
    while let Form::Name(member) | Form::Projection(member) = &graph.nodes[expr].form {
        let Some(&source) = graph
            .bindings
            .get(member)
            .filter(|_| !rows.contains(member))
        else {
            break;
        };
        expr = source;
    }
    expr
}

#[derive(Default)]
pub(super) struct LiteralKeys {
    rows: Vec<WrittenKey>,
}

struct WrittenKey {
    at: Span,
    parts: Vec<(super::MemberId, usize)>,
    arity: usize,
}

impl LiteralKeys {
    pub(super) fn record(
        &mut self,
        row: usize,
        fields: &[usize],
        labels: &[usize],
        args: &[usize],
        at: &Span,
    ) {
        let parts = fields
            .iter()
            .filter_map(|&field| {
                let i = labels.iter().position(|l| *l == field)?;
                Some(((row, field), args[i]))
            })
            .collect();
        self.rows.push(WrittenKey {
            parts,
            arity: fields.len(),
            at: at.clone(),
        });
    }

    pub(super) fn check(
        &self,
        graph: &Graph,
        inputs: &BTreeSet<super::MemberId>,
    ) -> Result<(), Error> {
        let mut heap = Heap::new();
        let mut rows: Vec<Vec<Part>> = Vec::new();
        let mut scalars = Some(BTreeSet::new());
        for row in &self.rows {
            let mut key = Vec::new();
            for &(field, id) in &row.parts {
                let Some(part) = literal(graph, &mut heap, bound(graph, inputs, id))? else {
                    continue;
                };
                if empty_part(&heap, part.id) {
                    return Err(error(&row.at, "a literal key range must contain a value"));
                }
                if let Some(options) = graph.key_options.get(&field) {
                    let mut excluded = true;
                    for &option in options {
                        if literal(graph, &mut heap, option)?
                            .is_none_or(|c| c.size != part.size || c.id == part.id)
                        {
                            excluded = false;
                            break;
                        }
                    }
                    if excluded {
                        return Err(error(
                            &graph.nodes[id].at,
                            "literal key is outside the declared options",
                        ));
                    }
                }
                key.push(part);
            }
            if key.len() != row.arity {
                continue;
            }
            // Interned scalar literals have canonical IDs. Intervals and keys
            // with different unit scales need Core's overlap comparison.
            if let Some(index) = &mut scalars {
                if key
                    .iter()
                    .all(|p| !matches!(heap.cells[p.id], Cell::Range(..)))
                    && rows.first().is_none_or(|first| {
                        first.len() == key.len()
                            && first.iter().zip(&key).all(|(a, b)| a.size == b.size)
                    })
                {
                    if !index.insert(key.iter().map(|p| p.id).collect::<Vec<_>>()) {
                        return Err(error(&row.at, "duplicate or overlapping literal key"));
                    }
                    rows.push(key);
                    continue;
                }
                scalars = None;
            }
            for other in &rows {
                let mut uncertain = false;
                if key.iter().zip(other).all(|(a, b)| {
                    if a.size != b.size {
                        uncertain = true;
                        true
                    } else {
                        conflict(&heap, &[a.id], &[b.id])
                    }
                }) {
                    return Err(error(
                        &row.at,
                        if uncertain {
                            "literal keys may overlap for some unit sizes"
                        } else {
                            "duplicate or overlapping literal key"
                        },
                    ));
                }
            }
            rows.push(key);
        }
        Ok(())
    }
}

/// A magnitude independent of any supplied rate. Keep clock literals in
/// seconds so that their difference has the same basis as a duration.
pub(super) fn fixed(graph: &Graph, heap: &mut Heap, expr: usize) -> Result<Option<usize>, Error> {
    use crate::runtime::math::rationals::{divide, from_i64};
    let node = &graph.nodes[expr];
    if let Some(part) = literal(graph, heap, expr)? {
        if matches!(node.form, Form::Time) {
            let micros = crate::runtime::eval::cells::num_of(heap, part.id)
                .expect("BUG: time literal has a numeric value");
            let Exact::Value(seconds) = divide(&micros, &from_i64(1_000_000)) else {
                unreachable!("BUG: a time in microseconds fits the exact limit")
            };
            return Ok(Some(value_num(heap, seconds)));
        }
        return Ok(part.size.is_none().then_some(part.id));
    }
    // Calendar shorthand can produce a multiplier and a built-in unit
    // without an authored unit declaration.
    let Form::Primitive(Op::Mul) = node.form else {
        return Ok(None);
    };
    let Form::Number(amount) = &graph.nodes[node.parts[0]].form else {
        return Ok(None);
    };
    let unit = &graph.nodes[node.parts[1]];
    let base = |form: &Form| match form {
        Form::Unit(0) => Some(from_i64(1)),
        Form::Unit(1) => DecimalNumber::step(6).map(|step| step.rational()),
        Form::NamedUnit(u) if Some(u.measure) == graph.measures.month => {
            graph.measures.constants.get(&u.size).cloned()
        }
        _ => None,
    };
    let value = if let Some(scale) = base(&unit.form) {
        multiply(amount, &scale)
    } else if matches!(unit.form, Form::Primitive(Op::Mul)) {
        let (Form::Number(scale), Some(unit_size)) = (
            &graph.nodes[unit.parts[0]].form,
            base(&graph.nodes[unit.parts[1]].form),
        ) else {
            return Ok(None);
        };
        let Exact::Value(size) = multiply(scale, &unit_size) else {
            return Err(error(&node.at, "unit exceeds the exact arithmetic limit"));
        };
        multiply(amount, &size)
    } else {
        return Ok(None);
    };
    let Exact::Value(amount) = value else {
        return Err(error(
            &node.at,
            "literal exceeds the exact arithmetic limit",
        ));
    };
    Ok(Some(value_num(heap, amount)))
}

pub(super) fn greater(heap: &mut Heap, a: usize, b: usize) -> bool {
    use crate::runtime::eval::{
        cells::is_bool_value,
        outcomes::{apply_primitive, Primitive},
    };
    let Primitive::Value(v) = apply_primitive(heap, Op::Gt, &[a, b]) else {
        unreachable!("BUG: comparing two fixed magnitudes")
    };
    is_bool_value(heap, v, true)
}
