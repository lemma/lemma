# Plan: the meaning, apart from the implementation

Nothing proven is rewritten. This plan adds the level that was missing.

| Level | What | Where |
|---|---|---|
| 1 | The text | `core/CORE.md` |
| 2 | The meaning: programs as trees, values, the rules. Pure Lean, imports nothing generated | `Specification/Meaning.lean` |
| 2 to 3 | What a program, a request and an outcome are written as | `Specification/Written.lean`, proven in `Proofs/Written.lean` |
| 2 to 4 | What a tree in Rust means, and what `number` does with it | `Specification/Trees.lean`, proven in `Proofs/Trees.lean` |
| 3 | The auxiliary specification: the rules over the generated types | `Specification/Core.lean` and the rest, unchanged |
| 4 | The translated Rust | `Generated/`, unchanged |

Level 2 states rules and computes nothing. The Rust is the only implementation.

The IR is a tree. In Rust it has a type of its own, and `number` writes it down as the `Program` that `plan` takes:

```
Lemma text -> front end -> IR (tree) -> number -> Program -> plan -> eval
                new          new         new      as it is
```

The theorem of `number`: what it returns is what the tree is written as (`Specification/Written.lean`). With `EvalMeans`, the meaning of a tree is what the Rust computes.

## The goal: twelve guarantees about Lemma

`CORE.md` 12 lists them. All are proven about the Rust in `core/src`, from the numbered program on. The aim is to have each stated at level 2, where it does not depend on how anything is stored.

| # | Guarantee | Rust | Level 2 |
|---|---|---|---|
| 1 | Answering | Proven | About the functions: stays |
| 2 | Acceptance | Proven | Needs typing and ranking at level 2 |
| 3 | Termination | Proven | About the functions: stays |
| 4 | Soundness | Proven | Not yet, needs types |
| 5 | Veto provenance | Proven | Proven |
| 6 | Stability | Proven | Proven |
| 7 | Explanations | Proven | Proven |
| 8 | Units and owners | Proven | Not yet, needs types |
| 9 | Precision | Proven | Proven |
| 10 | Change points | Proven | Proven |
| 11 | Determinism | Proven | Proven |
| 12 | List keys | Proven | Proven for each operator |

## Done

Booleans, numbers, ratios, measures (their units with scales, their owners, results that keep an owner and results that get one, sums of them, magnitudes, request values in units), texts, dates, times, ranges and the calendar, the instant of the request, parameters (a request value, a default, or missing) with their predicates, results, the exact primitives on these (all of `CORE.md` 8), lists of any elements (`List`, `++`, `top`, first and last, `map`, `filter`, `sort`, `find`, `any`, `all`, `unique`, `index`, and the sum and the product of numbers and of ratios), rows and recursion over rows, `and`, `or`, `choose`, both kinds of `veto`, `is_veto`, applications with literal arguments, indices with `entry` and `lookup`, instances, projections, `self`, implicit parameters and providers.

- `Meaning.Evaluates`: the rules of `CORE.md` 7 for these, as relations over trees.
- `Meaning.Evaluates.unique`: a term has at most one outcome. Proven at level 2 alone.
- `EvalMeans`, proven as `eval_means`: for an accepted plan and request, every result in the answer of the generated `eval` has an outcome that `Meaning.Evaluates` gives its term.
- The analyses of `CORE.md` 10: `Specification/Analysis.lean` has the rule of every site, with its reads, its demanded reads, and its open and asked keys. Its outcomes are those of `Meaning.Evaluates` (`Derives.evaluates`), and a site has one analysis (`Derives.unique`).
- `Specification/Guarantees.lean`: veto provenance, open keys, stability, explanations and change points, each stated and proven at level 2 alone. List keys and precision are in `Proofs/Meaning.lean`.
- `AnalysesMean` and `ResultsMean` (`Specification/WrittenAnalysis.lean`): every entry of an answer has the analysis of its site at level 2, and reads what that reads, in order, with the same demand. So the guarantees at level 2 are about what the Rust gives.
- `WholeMeans`, `RequestMeans` and `TreesRun` (`Specification/Runs.lean`): every whole tree and every accepted request have a meaning, and a tree that plans always runs, with the results of its meaning.
- `ir::tree`, the tree in Rust: its terms in postfix order, so no type contains itself and nothing that builds, reads or drops a tree calls itself. The bodies of list operators are trees that the definition lists, a body after the bodies it uses.
- `number`, a loop that writes a tree down as a `Program`. It refuses what is not whole: a root binding, a default, an owner, a condition of a predicate, a body, a provider, a scale or a literal argument that is not exactly one tree. What has no room makes the program larger than `plan` accepts, so size needs no error here.
- `TreesUnique`: postfix terms are one tree at most. `MeaningWhole`: what has a meaning is whole. `NumberAnswers`: `number` writes down exactly what is whole. `NumberWrites`: a program of `number` that is not too large is written for the program that the trees are of. `TreeMeans`: the outcomes that the Rust gives for a tree are those that `Meaning.Evaluates` gives it.

## Not shown

- That `plan` accepts what `number` writes for a valid tree. That needs typing at level 2, and the ranking.
- The order that `plan` wants, and rejects programs without: the names of the applications of a definition count up in the order of its terms, and its operators have its bodies in the order of its terms. The front end must keep to it.
- That the units of a family have scales: at level 2 the scale of a unit that has none is zero.

## Next pieces

1. Types at level 2, and soundness, units and owners there (guarantees 4 and 8).
2. Acceptance at level 2 (guarantee 2): `plan` accepts what `number` writes for a valid tree with a ranking.

Then the front end, which gives a tree.

## Rules

1. Level 2 imports nothing generated.
2. `Specification/Written.lean` and `Specification/Trees.lean` are the only statement files that know both.
3. No recursion in Rust, in functions or in the types of a program. `xtask recursion-check` scans `core/src`.
4. Nothing existing changes for a piece. If one needs it, work stops and you decide.
