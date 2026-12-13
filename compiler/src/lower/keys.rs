//! Literal keys use Core's scalar equality and half-open interval comparison.
use super::{error, Error, Form, Graph, Op, Span};
use lemma_core::eval::{
    cells::{value_bool, value_num},
    heap::{Cell, Draft, Heap},
    orders::{conflict, empty_part, ordered_range},
};
use lemma_core::math::rationals::{multiply, Exact};

use std::collections::BTreeSet;

struct Part {
    id: usize,
    size: Option<Vec<usize>>,
}

fn literal(graph: &Graph, heap: &mut Heap, expr: usize) -> Result<Option<Part>, Error> {
    let node = &graph.nodes[expr];
    let mut size = None;
    let id = match &node.form {
        Form::Boolean(b) => value_bool(heap, *b),
        Form::Text(s) => heap.intern(Draft::Text(s)),
        Form::Number(n) => value_num(heap, n.clone()),
        Form::Date | Form::Time | Form::Primitive(Op::ToRatio) => {
            return literal(graph, heap, node.parts[0])
        }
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
                        .is_some_and(|s| lemma_core::math::rationals::same(s, v))
                })
            }) {
                let Exact::Value(amount) = multiply(n, scale) else {
                    return Err(error(
                        &node.at,
                        "literal key exceeds the exact arithmetic limit",
                    ));
                };
                value_num(heap, amount)
            } else {
                size = Some(sizes.to_vec());
                value_num(heap, n.clone())
            }
        }
        Form::Range => {
            let Some(a) = literal(graph, heap, node.parts[0])? else {
                return Ok(None);
            };
            let Some(b) = literal(graph, heap, node.parts[1])? else {
                return Ok(None);
            };
            if a.size != b.size {
                return Err(error(
                    &node.at,
                    "key endpoints require comparable unit sizes",
                ));
            }
            size = a.size;
            ordered_range(heap, a.id, b.id)
        }
        _ => return Ok(None),
    };
    Ok(Some(Part { id, size }))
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

    pub(super) fn check(&self, graph: &Graph) -> Result<(), Error> {
        let mut heap = Heap::new();
        let mut rows: Vec<Vec<Part>> = Vec::new();
        let mut scalars = Some(BTreeSet::new());
        for row in &self.rows {
            let mut key = Vec::new();
            for &(field, id) in &row.parts {
                let Some(part) = literal(graph, &mut heap, id)? else {
                    continue;
                };
                if empty_part(&heap, part.id) {
                    return Err(error(&row.at, "a literal key range must contain a value"));
                }
                for options in graph.key_options.get(&field).into_iter().flatten() {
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
