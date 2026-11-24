# Plan: the meaning, apart from the implementation

Nothing proven is rewritten. This plan adds the level that was missing.

| Level | What | Where |
|---|---|---|
| 1 | The text | `core/CORE.md` |
| 2 | The meaning: programs as trees, values, the rules. Pure Lean, imports nothing generated | `Specification/Meaning.lean` |
| 2 to 3 | What a program, a request and an outcome are written as | `Specification/Written.lean`, proven in `Proofs/Written.lean` |
| 3 | The auxiliary specification: the rules over the generated types | `Specification/Core.lean` and the rest, unchanged |
| 4 | The translated Rust | `Generated/`, unchanged |

Level 2 states rules and computes nothing. The Rust is the only implementation.

## Done

The smallest piece: booleans, numbers, parameters without predicates (a request value, a default, or missing), results, ten primitives on booleans and numbers, `and`, `or`, `choose`, both kinds of `veto`, and `is_veto`, in one definition.

- `Meaning.Evaluates`: the rules of `CORE.md` 7 for these, as relations over trees.
- `Meaning.Evaluates.unique`: a term has at most one outcome. Proven at level 2 alone.
- `EvalMeans`, proven as `eval_means`: for an accepted plan and request, every result in the answer of the generated `eval` has an outcome that `Meaning.Evaluates` gives its term.

## Not shown

- That every tree of the piece has a program it is written as. That is the law of writing a tree down, which belongs to planning.
- The open and asked keys (`CORE.md` 10).

## Next pieces

Each is one addition to level 2 and one to the link.

1. Predicates of parameters.
2. Applications, instances, projections, implicit parameters and providers.
3. Lists and their operators, rows, and recursion over rows.
4. Measures.
5. Texts, dates, times, ranges, the calendar, approximate functions, indices.
6. Open and asked keys, and change points.

## Rules

1. Level 2 imports nothing generated.
2. `Specification/Written.lean` is the only statement file that knows both.
3. Nothing existing changes for a piece. If one needs it, work stops and you decide.
