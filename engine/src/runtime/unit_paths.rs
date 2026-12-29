//! Share literal unit sizes across nested rows when asking for dependencies.
//! Evaluation and explanation always use the supplied paths.

use super::{
    eval, Ctx, ExecutionPlan, Heap, KeyGraph, Memo, Place, Request, RequestError, Response,
};
use crate::verified::{ir::program::Node, math::rationals};
use eval::{
    given::PathClass,
    heap::{Cell, Seg},
    paths::{PathBuffer, PathIndex, Paths},
    query::graph::Spelling,
    request::ReqVal,
    storage::{append, Storage},
};

struct Binding {
    value: usize,
    factor: usize,
    path: usize,
}

impl Binding {
    fn set(&self, request: &mut Request, path: usize) {
        let ReqVal::Amount(_, factors) = &mut request.values[self.value] else {
            unreachable!("BUG: unit binding must belong to an amount")
        };
        factors[self.factor].path = path;
    }
}

/// A positive numeric literal has no dependencies and cannot raise a size
/// violation at its instance. Only share it within its own definition.
fn bindings(ctx: Ctx, heap: &Heap, host: &mut impl Storage) -> Result<Vec<Binding>, RequestError> {
    let root = ctx.program.root;
    let mut paths = Paths::new(root);
    let mut bindings = Vec::new();
    for (value, rv) in ctx.request.values.iter().enumerate() {
        let ReqVal::Amount(_, factors) = rv else {
            continue;
        };
        for (factor, f) in factors.iter().enumerate() {
            let Cell::PathPush(list, Seg::Position(_)) = heap.cells[f.path] else {
                continue;
            };
            // A single row directly under the root shares no list traversal.
            if matches!(heap.cells[list], Cell::PathPush(0, Seg::Label(_)))
                && !matches!(ctx.request.lookup(list).map(|id| &ctx.request.values[id]), Some(ReqVal::Rows(n)) if *n > 1)
            {
                continue;
            }
            let Some(size) = ctx.size_row(root, f.measure, f.unit) else {
                continue;
            };
            let Node::Number(n) = &ctx.program.exprs.nodes[size] else {
                continue;
            };
            if rationals::is_negative(n) || rationals::is_zero(n) {
                continue;
            }
            let facts = paths.read_path(ctx, heap, f.path, host)?;
            if facts.site == Some(root) && !facts.zero && matches!(facts.class, PathClass::Made) {
                append(
                    host,
                    &mut bindings,
                    Binding {
                        value,
                        factor,
                        path: f.path,
                    },
                )?;
            }
        }
    }
    Ok(bindings)
}

/// A row consults its list and all the lists above it. Collect each prefix
/// once. Applications can introduce other reads, so leave those paths intact.
fn list_keys(
    heap: &Heap,
    bindings: &[Binding],
    host: &mut impl Storage,
) -> Result<Option<Vec<usize>>, RequestError> {
    let mut keys = Vec::new();
    let mut seen = PathIndex::new();
    for binding in bindings {
        let mut path = binding.path;
        while path != 0 {
            let Cell::PathPush(list, Seg::Position(_)) = heap.cells[path] else {
                return Ok(None);
            };
            let Cell::PathPush(parent, Seg::Label(_)) = heap.cells[list] else {
                unreachable!("BUG: a row site has a list label")
            };
            // Siblings share the list and its entire chain of ancestors.
            if !host.register(&mut seen, list, 0)? {
                break;
            }
            append(host, &mut keys, list)?;
            path = parent;
        }
    }
    Ok(Some(keys))
}

/// Keep the total memo paired with the exact bindings that produced it.
/// The ordinary memo still records each original row for explanations.
pub(super) enum UnitPaths {
    Unchecked,
    Original,
    Shared(Analysis),
}

pub(super) struct Analysis {
    bindings: Vec<Binding>,
    lists: Vec<usize>,
    memo: Memo,
}

impl Analysis {
    fn prepare(
        prepared: &super::Prepared,
        request: &mut Request,
        heap: &mut Heap,
        host: &mut impl Storage,
    ) -> Result<Option<Self>, RequestError> {
        let bindings = bindings(Ctx::new(prepared, request), heap, host)?;
        if bindings.is_empty() {
            return Ok(None);
        }
        let Some(lists) = list_keys(heap, &bindings, host)? else {
            return Ok(None);
        };
        let memo = with_root_sizes(&bindings, request, |request| {
            eval::try_total(Ctx::new(prepared, request), heap, host)
        })?;
        Ok(Some(Self {
            bindings,
            lists,
            memo,
        }))
    }
}

fn with_root_sizes<T>(
    bindings: &[Binding],
    request: &mut Request,
    run: impl FnOnce(&Request) -> T,
) -> T {
    for binding in bindings {
        binding.set(request, 0);
    }
    let result = run(request);
    for binding in bindings {
        binding.set(request, binding.path);
    }
    result
}

impl<P: std::ops::Deref<Target = ExecutionPlan>> Response<P> {
    pub(super) fn shared_units<T, M: Storage>(
        &mut self,
        root: Place,
        host: &mut M,
        run: impl FnOnce(Ctx, &mut Heap, &Memo, &[usize], &mut M) -> Result<T, eval::storage::Stop>,
    ) -> Result<Option<T>, RequestError> {
        let instance = eval::cells::frame_instance(&self.heap, root.frame);
        if eval::cells::instance_path(&self.heap, instance) != 0 {
            return Ok(None);
        }
        let prepared = &self.plan.prepared;
        if matches!(self.unit_paths, UnitPaths::Unchecked) {
            self.unit_paths =
                match Analysis::prepare(prepared, &mut self.request, &mut self.heap, host)? {
                    Some(shared) => UnitPaths::Shared(shared),
                    None => UnitPaths::Original,
                };
        }
        let UnitPaths::Shared(analysis) = &self.unit_paths else {
            return Ok(None);
        };
        let result = with_root_sizes(&analysis.bindings, &mut self.request, |request| {
            run(
                Ctx::new(prepared, request),
                &mut self.heap,
                &analysis.memo,
                &analysis.lists,
                host,
            )
        })?;
        Ok(Some(result))
    }

    pub(super) fn shared_query(
        &mut self,
        root: Place,
        host: &mut impl Storage,
    ) -> Result<Option<(KeyGraph, KeyGraph)>, RequestError> {
        let graphs = self.shared_units(root, host, |ctx, heap, memo, lists, host| {
            let (needed, known) = eval::query::try_query(ctx, heap, memo, root, host)?;
            // The only reads removed by a literal binding are supplied lists.
            // If any one is absent from Known, ask with the original paths.
            let mut spelling = Spelling::try_new(known, host)?;
            for &key in lists {
                if !spelling.try_spells(heap, key, host)? {
                    return Ok(None);
                }
            }
            Ok(Some((needed, spelling.graph)))
        })?;
        Ok(graphs.flatten())
    }
}

#[cfg(all(test, feature = "compiler"))]
mod tests {
    use super::*;
    use crate::runtime::{storage::Allocation, Input};
    use crate::verified::eval::{cells, query::machine::RequiredKeys, request::ReqFactor};

    fn parts() -> ExecutionPlan {
        crate::compile_plan(
            "parts.lemma",
            "spec part
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data parts: part list
data cost: money
rule total: cost + (parts -> sum(parts.total))",
            crate::Selection {
                book: None,
                name: "part",
                instant: 0,
            },
            &crate::ResourceLimits::representation(),
        )
        .unwrap()
    }

    fn prices(plan: &ExecutionPlan, unit: &str, reference_leaf: bool) -> Input {
        let mut input = Input::default();
        input.paths.push(Vec::new());
        let parts = Seg::Label(plan.label("parts").unwrap());
        let cost = Seg::Label(plan.label("cost").unwrap());
        let (measure, unit) = plan.unit_at(&[], unit).unwrap();
        let mut row = 0;
        let mut rows = vec![row];
        for _ in 0..2 {
            let list = input.extend_path(row, vec![parts]);
            input.supply_at(list, ReqVal::Rows(1));
            row = input.extend_path(list, vec![Seg::Position(1)]);
            rows.push(row);
        }
        let list = input.extend_path(row, vec![parts]);
        input.supply_at(list, ReqVal::Rows(0));
        for owner in rows {
            let key = input.extend_path(owner, vec![cost]);
            input.supply_at(
                key,
                ReqVal::Amount(
                    rationals::from_i64(3),
                    vec![ReqFactor {
                        path: if reference_leaf { row } else { owner },
                        measure,
                        unit,
                        exponent: 1,
                    }],
                ),
            );
        }
        input
    }

    #[test]
    fn a_refusal_restores_the_original_unit_path_before_retry() {
        use crate::runtime::storage::tests::RefuseAfter;
        let plan = parts();
        let total = plan.label("total").unwrap();
        let mut answer = plan.evaluate(prices(&plan, "eur", false)).unwrap();
        let root = answer.root(total).unwrap();
        let mut count = RefuseAfter {
            remaining: usize::MAX,
            calls: 0,
        };
        let ctx = Ctx::new(&plan.prepared, &answer.request);
        let changes = bindings(ctx, answer.heap(), &mut count).unwrap();
        list_keys(answer.heap(), &changes, &mut count)
            .unwrap()
            .unwrap();
        let change = &changes[0];
        let original = |answer: &Response<&ExecutionPlan>| {
            let ReqVal::Amount(_, fs) = &answer.request.values[change.value] else {
                panic!("expected the original amount")
            };
            assert_eq!(fs[change.factor].path, change.path);
        };
        // Refuse the first growth after redirecting the factors for total.
        let mut denied = RefuseAfter {
            remaining: count.calls,
            calls: 0,
        };
        assert!(matches!(
            answer.query_place_on(root, &mut denied),
            Err(RequestError::AllocationRefused)
        ));
        original(&answer);
        assert!(matches!(answer.unit_paths, UnitPaths::Unchecked));
        answer.required(total).unwrap().unwrap();
        // Now refuse the first growth of the query using the cached memo.
        assert!(matches!(
            answer.query_place_on(root, &mut denied),
            Err(RequestError::AllocationRefused)
        ));
        original(&answer);
        let (needed, known) = answer.query(total).unwrap().unwrap();
        assert!(needed.ends.is_empty());
        assert!(known.spells(&[Seg::Label(plan.label("parts").unwrap())]));
        original(&answer);
    }

    #[test]
    fn both_dependency_orders_keep_the_explained_unit_at_its_row() {
        let plan = parts();
        let total = plan.label("total").unwrap();
        let parts = Seg::Label(plan.label("parts").unwrap());
        let cost = Seg::Label(plan.label("cost").unwrap());
        for required_first in [true, false] {
            let mut answer = plan.evaluate(prices(&plan, "eur", false)).unwrap();
            let check_required = |answer: &mut Response<&ExecutionPlan>| {
                let Some(RequiredKeys::Keys(keys)) = answer.required(total).unwrap() else {
                    panic!("expected a finite requirement")
                };
                assert_eq!(keys.len(), 1);
                assert!(
                    matches!(cells::path_segments(answer.heap(), keys[0]).as_slice(), [Seg::Label(l)] if *l==plan.label("cost").unwrap())
                );
            };
            if required_first {
                check_required(&mut answer);
            }
            let (needed, known) = answer.query(total).unwrap().unwrap();
            assert!(needed.ends.is_empty());
            assert!(known.spells(&[parts, Seg::Position(1), parts, Seg::Position(1), cost]));
            assert!(!answer.total);
            let UnitPaths::Shared(analysis) = &answer.unit_paths else {
                panic!("expected shared unit sizes")
            };
            assert_eq!(analysis.lists.len(), 2);
            assert_eq!(analysis.bindings.len(), 1);
            let path = analysis.bindings[0].path;
            check_required(&mut answer);
            let trace = answer.explain(total).unwrap().unwrap();
            let ctx = Ctx::new(&plan.prepared, &answer.request);
            let (measure, unit) = plan.unit_at(&[], "eur").unwrap();
            let size = ctx.size_of_expr(measure, unit);
            assert!(trace.iter().any(|entry| entry.place.expr == size
                && cells::instance_path(
                    answer.heap(),
                    cells::frame_instance(answer.heap(), entry.place.frame)
                ) == path));
        }
    }

    #[test]
    fn every_subset_of_supplied_prices_matches_core_on_the_original_request() {
        let plan = parts();
        let total = plan.label("total").unwrap();
        let parts = Seg::Label(plan.label("parts").unwrap());
        for supplied in 0..8 {
            let mut input = prices(&plan, "eur", false);
            let mut row = 0;
            input.entries.retain(|&(_, value)| {
                if matches!(input.values[value], ReqVal::Amount(..)) {
                    let keep = supplied & (1 << row) != 0;
                    row += 1;
                    keep
                } else {
                    true
                }
            });
            let mut answer = plan.evaluate(input).unwrap();
            let root = answer.root(total).unwrap();
            let (needed, known) = answer.query(total).unwrap().unwrap();
            let required = answer.required(total).unwrap().unwrap();
            let ctx = Ctx::new(&plan.prepared, &answer.request);
            let mut host = Allocation::Growing;
            let memo = eval::try_total(ctx, &mut answer.heap, &mut host).unwrap();
            let (direct_needed, direct_known) =
                eval::query::try_query(ctx, &mut answer.heap, &memo, root, &mut host).unwrap();
            let direct_required =
                eval::query::try_required(ctx, &mut answer.heap, &memo, root, &mut host).unwrap();
            let (RequiredKeys::Keys(actual), RequiredKeys::Keys(expected)) =
                (required, direct_required)
            else {
                panic!("a complete price list gives a value")
            };
            assert_eq!(actual, expected, "supplied prices {supplied:03b}");
            for depth in 0..=3 {
                let mut key = [parts, Seg::Position(1)].repeat(depth);
                for field in ["rate", "cost", "parts"] {
                    key.push(Seg::Label(plan.label(field).unwrap()));
                    assert_eq!(
                        (needed.spells(&key), known.spells(&key)),
                        (direct_needed.spells(&key), direct_known.spells(&key)),
                        "supplied prices {supplied:03b}, {field} at depth {depth}"
                    );
                    key.pop();
                }
            }
        }
    }

    #[test]
    fn siblings_share_one_list_read_and_keep_variable_sizes_local() {
        let plan = parts();
        let total = plan.label("total").unwrap();
        let parts = Seg::Label(plan.label("parts").unwrap());
        let cost = Seg::Label(plan.label("cost").unwrap());
        for last in [None, Some("gbp"), Some("eur")] {
            let mut input = Input::default();
            input.paths.push(Vec::new());
            let price = input.extend_path(0, vec![cost]);
            let (measure, unit) = plan.unit_at(&[], "eur").unwrap();
            input.supply_at(
                price,
                ReqVal::Amount(
                    rationals::from_i64(5),
                    vec![ReqFactor {
                        path: 0,
                        measure,
                        unit,
                        exponent: 1,
                    }],
                ),
            );
            let list = input.extend_path(0, vec![parts]);
            input.supply_at(list, ReqVal::Rows(3));
            for (position, name) in [(1, Some("eur")), (2, Some("eur")), (3, last)] {
                let row = input.extend_path(list, vec![Seg::Position(position)]);
                let children = input.extend_path(row, vec![parts]);
                input.supply_at(children, ReqVal::Rows(0));
                if let Some(name) = name {
                    let (measure, unit) = plan.unit_at(&[], name).unwrap();
                    let key = input.extend_path(row, vec![cost]);
                    input.supply_at(
                        key,
                        ReqVal::Amount(
                            rationals::from_i64(3),
                            vec![ReqFactor {
                                path: row,
                                measure,
                                unit,
                                exponent: 1,
                            }],
                        ),
                    );
                }
            }
            let mut answer = plan.evaluate(input).unwrap();
            let root = answer.root(total).unwrap();
            let (needed, known) = answer.query(total).unwrap().unwrap();
            let UnitPaths::Shared(analysis) = &answer.unit_paths else {
                panic!("literal sizes share the root unit")
            };
            assert_eq!(analysis.lists.len(), 1);
            let ctx = Ctx::new(&plan.prepared, &answer.request);
            let mut host = Allocation::Growing;
            let memo = eval::try_total(ctx, &mut answer.heap, &mut host).unwrap();
            let (direct_needed, direct_known) =
                eval::query::try_query(ctx, &mut answer.heap, &memo, root, &mut host).unwrap();
            assert!(known.spells(&[parts]));
            for position in 1..=3 {
                for field in ["rate", "cost", "parts"] {
                    let key = [
                        parts,
                        Seg::Position(position),
                        Seg::Label(plan.label(field).unwrap()),
                    ];
                    assert_eq!(
                        (needed.spells(&key), known.spells(&key)),
                        (direct_needed.spells(&key), direct_known.spells(&key))
                    );
                    assert_eq!(
                        needed.spells(&key),
                        (last.is_none() && field == "rate")
                            || position == 3
                                && matches!((field, last), ("rate", Some("gbp")) | ("cost", None)),
                        "row {position} {field} last {last:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_root_amount_naming_a_nested_row_still_consults_both_lists() {
        let plan = parts();
        let mut answer = plan.evaluate(prices(&plan, "eur", true)).unwrap();
        let cost = plan.label("cost").unwrap();
        let parts = Seg::Label(plan.label("parts").unwrap());
        assert!(answer
            .shared_query(answer.root(cost).unwrap(), &mut Allocation::Growing)
            .unwrap()
            .is_none());
        let (needed, known) = answer.query(cost).unwrap().unwrap();
        assert!(needed.ends.is_empty());
        assert!(known.spells(&[parts]));
        assert!(known.spells(&[parts, Seg::Position(1), parts]));
        assert!(!known.spells(&[parts, Seg::Position(1), Seg::Label(cost)]));
    }

    #[test]
    fn a_variable_rate_is_needed_in_the_named_row_only() {
        let plan = parts();
        let mut answer = plan.evaluate(prices(&plan, "gbp", true)).unwrap();
        let cost = plan.label("cost").unwrap();
        let parts = Seg::Label(plan.label("parts").unwrap());
        let rate = Seg::Label(plan.label("rate").unwrap());
        let (needed, known) = answer.query(cost).unwrap().unwrap();
        assert!(matches!(answer.unit_paths, UnitPaths::Original));
        assert!(needed.spells(&[parts, Seg::Position(1), parts, Seg::Position(1), rate]));
        assert!(!needed.spells(&[rate]));
        assert!(known.spells(&[parts, Seg::Position(1), parts]));
    }
}
