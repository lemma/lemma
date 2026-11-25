# Plan: the meaning, apart from the implementation

Nothing proven is rewritten. This plan adds the level that was missing.

| Level | What | Where |
|---|---|---|
| 1 | The text | `core/CORE.md` |
| 2 | The meaning: programs as trees, values, the rules. Pure Lean, imports nothing generated | `Specification/Meaning.lean` |
| 2 to 3 | What a program, a request and an outcome are written as | `Specification/Written.lean`, proven in `Proofs/Written.lean` |
| 2 to 4 | What a tree in Rust means, and what numbering does with it | `Specification/Trees.lean`, proven in `Proofs/Trees.lean` |
| 3 | The auxiliary specification: the rules over the generated types | `Specification/Core.lean` and the rest, unchanged |
| 4 | The translated Rust | `Generated/`, unchanged |

Level 2 states rules and computes nothing. The Rust is the only implementation.

The IR is a tree. In Rust it has a type of its own, and numbering writes it down as the `Program` that `plan` takes:

```
Lemma text -> front end -> IR (tree) -> numbering -> Program -> plan -> eval
                new          new         new      as it is
```

The theorem of numbering: what it returns is what the tree is written as (`Specification/Written.lean`). With `EvalMeans`, the meaning of a tree is what the Rust computes.

## The goal: eleven guarantees about Lemma

`CORE.md` 12 lists them. They are proven about the Rust in `core/src`, from the numbered program on. The aim is to have each stated at level 2, where it does not depend on how anything is stored.

| # | Guarantee | Rust | Level 2 |
|---|---|---|---|
| 1 | Answering | Proven | About the functions: stays |
| 2 | Acceptance | Proven | Proven |
| 3 | Termination | Proven | About the functions: stays |
| 4 | Soundness | Proven | Proven |
| 5 | Provenance | Proven | Proven |
| 6 | Stability | Proven | Proven |
| 7 | Explanations | Proven | Proven |
| 8 | Units and owners | Proven | Proven |
| 9 | Precision | Proven | Proven |
| 10 | Determinism | Proven | Proven |
| 11 | List keys | Proven | Proven |

## Done

Booleans, numbers, ratios, measures (their units with scales, their owners, results that keep an owner and results that get one, sums of them, magnitudes, request values in units), texts, dates, times, ranges and the calendar, the instant of the request, parameters (a request value, a default, the empty list, or waiting for their key) with their predicates, results, the exact primitives on these (all of `CORE.md` 8), lists of any elements (`List`, `++`, `top`, first and last, `map`, `filter`, `sort`, `find`, `any`, `all`, `unique`, `index`, and the sum and the product of numbers and of ratios), rows and recursion over rows, `and`, `or`, `choose`, `veto`, `is_veto`, applications with literal arguments, indices with `entry` and `lookup`, instances, projections, `self`, implicit parameters and providers.

- `Meaning.Evaluates`: the rules of `CORE.md` 7 for these, as relations over trees.
- `Meaning.Evaluates.unique`: a term has at most one analysis. Proven at level 2 alone.
- `EvalMeans`, proven as `eval_means`: for an accepted plan and request, every result in the answer of the generated `eval` has the analysis that `Meaning.Evaluates` gives its term.
- The analyses of `CORE.md` 10: `Specification/Analysis.lean` has the rule of every site, with its reads. Its analyses are those of `Meaning.Evaluates` (`Derives.evaluates`), and a site has one analysis (`Derives.unique`).
- `Specification/Guarantees.lean`: provenance, stability and explanations, each stated and proven at level 2 alone. List keys and precision are in `Proofs/Meaning.lean`.
- `AnalysesMean` and `ResultsMean` (`Specification/Written.lean`): every entry of an answer has the analysis of its site at level 2, and reads what that reads, in order. So the guarantees at level 2 are about what the Rust gives.
- `WholeMeans` and `TreesRun` (`Specification/Trees.lean`) and `RequestMeans` (`Specification/Written.lean`): every whole tree and every accepted request have a meaning, and a tree that plans always runs, with the results of its meaning.
- `Specification/Types.lean`: types, typing with the ranking, and value typing at level 2. Soundness, units and owners, and list keys are stated there and proven at level 2 alone. `AcceptedMeans`: a program that `plan` accepts is accepted there, with the types it is written with. `TreesAccepted` and `TreesRequested`: so is every tree that plans, and the keys and rows of its accepted requests fit.
- `TreesValid`, the other half of acceptance: a program that is valid at level 2, of a tree that is arranged, has annotations and a ranking with which `plan` accepts it, or rejects it for its size or its steps only.
- `ir::tree`, the tree in Rust: its terms in postfix order, so no type contains itself and nothing that builds, reads or drops a tree calls itself. The bodies of list operators are trees that the definition lists, a body after the bodies it uses.
- Numbering (`ir::numbering::number`), a loop that writes a tree down as a `Program`. It refuses what is not whole: a root binding, a default, an owner, a condition of a predicate, a body, a provider, a scale or a literal argument that is not exactly one tree. It also refuses what nothing uses: bodies that the list operators do not have in order, each once; an owner where there is no measure; a scale of a unit that is not dynamic; and a literal argument that no application binds. What has no room makes the program larger than `plan` accepts, so size needs no error here.
- `TreesUnique`: postfix terms are one tree at most. `MeaningWhole`: what has a meaning is whole. `NumberAnswers`: numbering writes down exactly what is whole. `NumberWrites`: a program of numbering that is not too large is written for the program that the trees are of. `TreeMeans`: the analyses that the Rust gives for a tree are those that `Meaning.Evaluates` gives it.

## Not shown

- For requests, acceptance at level 2 has one half: the keys and rows of an accepted request fit (`TreesRequested`). That `intake` accepts every request whose keys and rows fit, within the limits, is proven about the Rust (`IntakeLaw`) and not stated at level 2.
- How to find the annotations and the ranking of a valid program: `TreesValid` says that there are some. The front end gives them.
- The order that `plan` wants, and rejects programs without: the names of the applications of a definition count up in the order of its terms. The front end must keep to it.
- That the units of a family have scales: at level 2 the scale of a unit that has none is zero.

## Next pieces

None. The front end, which gives a tree, is out of scope of this plan.

## Rules

1. Level 2 imports nothing generated.
2. `Specification/Written.lean` and `Specification/Trees.lean` are the only statement files that know both.
3. No recursion in Rust, in functions or in the types of a program. `xtask recursion-check` scans `core/src`.
4. Nothing existing changes for a piece. If one needs it, work stops and you decide. You accepted the changes up to `aab0b2a` on 2026-11-24: the request with its instant, its items, request values that veto, bases of primitives, the working precision, literal arguments, the parameters of the statements for trees, and the order in numbering. On 2026-11-25 you decided on these: `plan` rejects types whose definitions do not ascend, `ValuesWithin` is replaced, `number` is `ir::numbering`, numbering refuses what nothing uses, change points go, and `sweep` is public. On the same day you approved `plan-outcomes.md`, with the changes that its section 8 names, and that the conditions of the predicates of a parameter are distinct terms.
