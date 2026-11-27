# Plan: units of measure in the IR

Status: approved on 2026-11-25, with the decisions of section 8. Step 1 is committed (3047d20). Step 2 was started on 2026-11-26.

## 1. Requirements

The IR and its proofs, not the front end, guarantee that:

1. Every measure, including every intermediate result, has a dimension.
2. A compound unit is declared by its factors, and its scale follows from them.
3. `plan` rejects adding, subtracting or comparing different dimensions, and any product, quotient or power whose declared result has the wrong dimension.
4. A dimensioned value becomes a plain number only where the author writes it, with `in <unit>` or `as number`.
5. In a unit with several dynamic factors, each factor takes its scale from its own owner.
6. Declarations of one measure across spec versions agree on their scales, and `plan` checks it.
7. All of this is proven, for the meaning and for the Rust.

Also decided: `shop` below is valid (section 5). G11 and G13 are dropped.

## 2. What stays with the front end

No parser theorem is in scope, so the IR checks declarations as the front end writes them. The implementation of the front end's lowering is to be proven later, in work of its own (user, 2026-11-25). In this plan the front end still decides:

- that a declaration or a unit expression is written down as the author wrote it;
- which declarations form one family (their lineage);
- which family, unit and instance a written name means.

Everything that follows from these is checked by `plan`. The front end computes no dimension that is trusted, no compound scale and no base.

## 3. Design

### 3.1 Dimensions

A **base dimension** is `duration`, `calendar`, or a family of neither kind that has no compound unit. A **dimension** is a list of pairs of a base dimension and a nonzero whole exponent, ascending by base. `plan` computes the dimension of every family:

| Family | Dimension |
|---|---|
| Kind `duration`, kind `calendar` | That base dimension. A measure of such a kind with compound units has it |
| Plain, no compound unit | Itself, once |
| Plain, with compound units | The product of their factors' dimensions, the same for all of them |

So two unrelated declarations never share a dimension, also when their unit names agree. The front end cannot give two families one base dimension.

### 3.2 Units and declarations

```
scale ::= q                                       a literal number
        | D₁ ↦ e₁, …, Dₘ ↦ eₘ                     declarers with scale terms, as now
        | compound(q, (F₁, u₁, n₁) … (Fₖ, uₖ, nₖ))  q times the product of factor scales to their powers
declaration ::= units, each with its scale
family      ::= F : kind, declarations
```

- A family's units are all compound or none is. No compound measure has a unit given by a number, from the spec or from data.
- `plan` rejects a compound unit with an empty dimension, such as `eur/usd`.
- A factor names a unit listed earlier: an earlier family, or an earlier unit of the same family. One loop over the units computes dimensions and literal scales, without recursion.
- The base of a dimension is the product of the bases of its base dimensions. Compound scales are relative to it, so all base magnitudes of one dimension agree by construction.
- The scale of a compound unit with literal factors only is computed by `plan`, which rejects one beyond the limit of exact arithmetic.
- `plan` requires: all declarations of a family that name a unit give it the same literal number, or the same compound, or all declarers; and the declarations are connected through shared units with a static scale: a literal number, or a compound of literal factors only. Such a unit counts as literal wherever a rule asks for a literal unit.
- The **sizing families** of a unit are the families whose dynamic units occur in it or in its factors. `plan` computes them.
- A factor names a family and a unit, and no instance. A value has one owner per family, so the IR cannot express a unit that takes one family from two owners. The front end reports `a.money.gbp / b.money.eur` as an error.

### 3.3 Owners

Today a value has one owner or none, and the front end chooses the owner of a computed result. After:

- A value is `meas(q, X, W)`: the base magnitude; `X`, its family, or for an intermediate its dimension; and a map from sizing families to owners, each read only when a scale is.
- A type has, per sizing family, an origin: absent (no owner), `one(π)` or `several`.
- The origins of a computed result follow from its operands. Per family: absent when no operand has it; `one(π)` when every operand that has it has `one(π)`; otherwise `several`, and the value has no owner for that family.
- The result descriptor may forget an owner, which makes the origin `several`; `several` counts as having an owner. It may not choose another one. It may supply an owner only for a family that no operand has.
- **Limit.** This holds from the operands of an operator to its result. A value that is made a plain number, or goes into a family none of whose units that owner sizes, no longer carries it, and a later operator can supply another. Today's IR allows both, and more. A magnitude (`in u`) always reads the scale of the owner that the value carries.
- A literal and a request value name one owner per sizing family of their unit.
- The scale of a compound unit for `W` is `q` times the product, over its factors, of the factor's scale for the owner of its family, to the factor's power. The factor scales are read as a strict operator reads, so their vetoes and waits are as now.

### 3.4 Types and operators

```
measure type ::= measure(F, U, O)       a declared measure: family, units, origins
               | measure(d, O)          an intermediate: a dimension and origins
```

An intermediate is the type of a product, quotient or power, and an operand of further operators. No parameter, result, implicit, list element, branch or key has it.

| Operator | Premise | Result |
|---|---|---|
| `add`, `sub`, comparisons | One family, or two intermediates of one dimension | As now |
| `range`, `member`, `sum` | One family | As now |
| `mul`, `div` with a number or a ratio on a measure | | The same measure |
| `mul`, `div` of measures, and a number divided by a measure | | `measure(d, O)` with the sum or difference of the dimensions; a number when `d` is empty |
| `pow` of a measure | The exponent is a whole literal | `measure(d, O)` with the dimension multiplied; a number when `d` is empty |
| Into a family `G` | The operand's dimension is that of `G` | `measure(G, U, O)`. A product, quotient or power may name `G` directly |
| `e in u` | `u` is in `U` for a declared measure, or in a family of the dimension for an intermediate; `one(π)` for every sizing family of `u` | A number |
| `shift_duration`, `shift_calendar` | The dimension is `duration`, `calendar` | A date |
| `span_duration`, `span_calendar` | The named family has that dimension | A measure of it |

Gone: a measure read as a plain base magnitude, and a product into any family. `mod`, the approximate functions and a non-literal exponent take no measure. `abs` and rounding take declared measures only.

## 4. Theorems

Guarantee 8, "units and owners never mix", becomes these, at level 2 and about the Rust:

| # | Statement |
|---|---|
| a | A value of a term has the family, or for an intermediate the dimension, of its type |
| b | An operator that combines declared measures reads values of one family, and one that combines intermediates reads values of one dimension. `entry` and `lookup` read every measure of a key in the family that the key's type gives that part; the keys that `unique` and `index` compare are covered by typing |
| c | A product, quotient or power has the computed dimension and the exact base magnitude |
| d | Every scale read is a declared literal, a declarer's term in the value's owner, or `q` times the product of such scales |
| e | All declarations of a family give a unit the same scale |
| f | A number written in a unit and read back in that unit for the same owners is the same number |

Theorem 1's corollaries on owners are restated per sizing family. Theorem 6 keeps its statement for declared measures and gains the one for intermediates (b). The other ten guarantees keep their statements.

## 5. `shop` (gap G6)

```lemma
spec pricing

data tax_rate: ratio
```

```lemma
spec product

uses pricing

rule rate: pricing.tax_rate
```

```lemma
spec shop

uses product
  -> with pricing.tax_rate: 21%

rule rate: product.rate
```

Lowering: the front end makes a copy of `product` with one more parameter, which its application of `pricing` binds to `tax_rate`. `shop` applies the copy with that parameter bound to `21%`. A literal for a field with a dynamic unit is written as a literal argument of the inner application. Each use with its own path bindings has its own copy, for every version.

This uses only constructs the IR has. It goes into `SUGAR.md` 3 and 4 in step 1, and gap G6 leaves section 11.

## 6. What changes

Names are the definitions that mention measures, owners, scales or units. A named definition changes or is checked against the new rules.

### 6.1 Documents

| Document | Sections |
|---|---|
| `core/CORE.md` | 3.1, 3.3, 4.1 to 4.5, 5.1, 5.2, 6.2, 6.3, 6.4, 6.6, 7.2, 7.8, 7.10, 7.11, 7.13, 10.3, 11, 12 |
| `core/SUGAR.md` | 2, 3, 4, 6.1 to 6.3, 6.5, 7, 9, 11 |
| `core/VERIFIED.md` | Theorems 1 and 6 |
| `cli/documentation/reference/readme.md` | Qualifying units: a value from a row keeps the row's scale when converted outside the list |

### 6.2 Level 2 and its link (`core/lean/Specification`)

| File | Definitions |
|---|---|
| `Types.lean` | `Origin`, `MeasureType`, `EndType`, `KeyKind`, `Base`, `EndType.base`, `Base.measured`, `Pathless`, `Origin.Fits`, `MeasureType.Fits`, `Base.Fits`, `FamilyKind`, `Signature`, `IsLiteralUnit`, `IsDeclarer`, `IsOwner`, `Declares`, `OriginIn`, `MeasureIn`, `KeyIn`, `BaseIn`, `Term.parts`, `IsQuantity`, `IsLiteralArgument`, `Program.terms`, `UnitBelow`, `Scope.UnitBelow`, `Base.plain`, `Base.key`, `Origin.lift`, `Origin.escape`, `Base.mapOrigin`, `Base.lift`, `RuleType`, `OriginOf`, `ParameterFits`, `ScaleTyped`, `TypedWith`, `ItemShape`, `ScalarIs`, `OwnedBy`, `OriginMoves`, `MeasureMoves`, `BaseMoves`, `ItemTyped`, `Value.Within`, `HasMeasure`, `ScalesFound` |
| `Meaning.lean` | `Cause`, `Term`, `Parameter`, `Scale`, `Program`, `Value`, `Instance`, `GivenItem`, `order`, `scalar`, `base`, `Program.unit`, `Program.dynamics`, `Program.scaleTerms`, `Program.scale`, `inUnit`, `magnitudeIn`, `measured`, `kept'`, `GivenItem.units`, `Given.units`, `itemOut`, `givenOut`, `Owner`, `Evaluates`, `Owns`, `Scaled`, `Gives` |
| `Analysis.lean` | `Owned`, `Sized`, `Provides`, `Rule` |
| `Guarantees.lean` | `Source` |
| `Written.lean` | `WrittenTerm`, `WrittenParameter`, `WrittenScale`, `WrittenProgram`, `WrittenInstance`, `WrittenValue`, `WrittenCause`, `WrittenEnd`, `WrittenItem`, `WrittenGiven`, `WrittenRequest`, `writtenOrigin`, `writtenMeasure`, `writtenEnd`, `writtenKey`, `writtenBase`, `writtenKind`, `WrittenSignature` |
| `Trees.lean` | `partCount`, `DefinitionWhole`, `parameterTerms`, `definitionTerms`, `IsDynamicUnit`, `Used`, `Composes`, `TreeParameter`, `SizesWhole`, `scalesOf`, `TreeScale`, `TreeProgram`, `TreeSignature`, `SameParameter`, `SameDefinition`, `SameTree`, `FormArranged`, `Arranged`, `Roomy`, `TreesValid` |

### 6.3 Level 3 (`core/lean/Specification`)

| File | Definitions |
|---|---|
| `Core.lean` | `Ranking`, `Val`, `measureVal`, `endVal`, `item`, `IsInstance`, `IsPredicate`, `IsElement`, `compareVals`, `base`, `keyEnd`, `measured`, `applySized`, `unitOf`, `dynamicUnits`, `OwnedBy`, `scalePlaces`, `scaleOf`, `inUnit`, `magnitudeIn`, `endUnits`, `itemUnits`, `Reader`, `givenEnd`, `givenItem`, `scaled`, `QuantityRule`, `MagnitudeRule`, `SizedRule`, `argumentPlace`, `measureOf`, `GivenMeasure`, `GivenRule`, `sumOut`, `sumRule`, `Rule`, `OwnedFits`, `UnitsFit`, `MeasureFits`, `EndFits`, `endBase`, `BaseFits`, `baseKind`, `IsBy`, `Free`, `IsLiteralUnit`, `IsDeclared`, `IsOwner`, `OwnedIn`, `MeasureIn`, `KeyIn`, `WellFormedType`, `parts`, `IsQuantity`, `LiteralTerm`, `EachScoped`, `Scoped`, `EachRanked`, `unitRank`, `UnitRanked`, `RankedAt`, `LiftOwned`, `LiftFits`, `OwnerSpells`, `OriginOf`, `IsMeasure`, `HasMeasure`, `UnitOfType`, `HasBase`, `OfFamily`, `Meet`, `ScalesToNumber`, `MeasuresTyped`, `KeepTyped`, `FreshTyped`, `FamilyIs`, `SpanTyped`, `MadeTyped`, `SizedTyped`, `MemberTyped`, `ShiftTyped`, `keyKind`, `PrimitiveTyped`, `OperatorTyped`, `Typed`, `ParameterTyped`, `FamilyScoped`, `FamilyRanked`, `FamilyTyped`, `failing`, `width`, `unitCount`, `Sized`, `Accepts`, `Reported`, `EndShape`, `ItemShape`, `ownApplications`, `Binds`, `PartFits`, `OwnerFits`, `WellFormed`, `Accepted`, `IntakeLaw` |
| `Dimensions.lean` | `HasFamily`, `TakesOneFamily`, `ReadsFamily` |
| `Frames.lean` | `OwnersOk`, `IsMade`, `Made`, `FrameTree`, `originPlace`, `Formed` |
| `Typing.lean` | `Declares`, `OwnerIs`, `endItem`, `EndIs`, `ItemIs`, `OwnedWithin`, `BaseWithin`, `DepthOk` |
| `Owners.lean`, `Sources.lean`, `Explanation.lean`, `Stability.lean` | `HasOwner`, `ScaleIn`; `Site`; `Once`; `Good`, `Same`, `SameOrigin`, `SameVal`, `Stability` |

### 6.4 Rust (`core/src`)

| File | Items |
|---|---|
| `ir/program.rs` | `Path`, `Owned`, `MeasureType`, `EndType`, `KeyKind`, `Base`, `Parameter`, `Total`, `Sizing`, `Quantity`, `Magnitude`, `Term`, `Variable`, `Declarer`, `Scale`, `Unit`, `FamilyKind`, `Family`, `Program` |
| `ir/tree.rs` | `Quantity`, `Fresh`, `Sum`, `Form`, `Parameter`, `DefinedScale`, `Literal`, `Scale`, `Family`, `Definition`, `Program` |
| `ir/types.rs` | The functions on measure, origin, unit and owner types |
| `ir/numbering.rs` | The writers and use checks of quantities, magnitudes, results, sums, owners, scales and families |
| `planning/` | `families.rs` (dimensions, declarations, compounds), `operands.rs`, `typing.rs`, `definitions.rs`, `paths.rs`, `ranks.rs`, `scopes.rs`, `sizes.rs`, `rejections.rs` |
| `evaluation/` | `values.rs`, `measures.rs`, `quantities.rs`, `parameters.rs`, `intake.rs`, `elements.rs`, `steps.rs`, `rules.rs`, `primitives.rs`, `indices.rs`, `orders.rs`, `request.rs` |

### 6.5 Proofs

Propositions restated, with their theorems: `ValuesUnowned`, `ValuesOwnedBy`, `ElementsOwnedBy`, `PlaceElementsOwnedBy`, `OwnerDeclares`, `KeepOwner`, `QuantityScales`, `MagnitudeScales`, `GivenScales`, `MagnitudeFound`, `OneFamily`, `RangeFamily` (level 3); `OwnersKnown`, `KeepsOwner`, `TakesOneFamily`, `OneFamily`, `RangeFamily`, `HasScale`, `ScalesFound` (level 2). New: statements a to f of section 4.

125 of the 156 files in `core/lean/Proofs` mention families, origins, owners, scales or measures. Which of their theorems change is known only once the statements do. The files with at least 100 such lines: `Measures`, `Intake`, `Written`, `Trees`, `WrittenTypesTerms`, `MeaningOwners`, `Owners`, `MeaningTypesSteps`, `TypeFunctions`, `ValidRowsMeasures`, `MeaningTypes`, `ValidCaps`, `Dimensions`, `Sizing`, `Givens`, `Scales`, `Elements`, `WrittenAnalysis`, `Counting`.

The mathematics of exact arithmetic, the calendar and the approximate functions does not change.

## 7. Steps

Each step ends with what builds. The gate runs after steps 2 and 4.

1. **The text.** `CORE.md`, `SUGAR.md` and the reference, section 5 included. The user reads it before anything else starts.
2. **The rules at level 2.** `Types.lean`, `Meaning.lean`, `Analysis.lean`, `Guarantees.lean` and their proofs. Statements a to f are proven here first.
3. **Level 3 and the Rust.** Sections 6.3 and 6.4, and the removal of the pass-through ranking rule (section 8, item 14), also from the level 2 `Specification/Types.lean`.
4. **The link and the guarantees.** `Written.lean`, `Trees.lean` and the proofs; every statement at both levels.

## 8. Decided

On 2026-11-25:

1. One compound unit does not take two factors of one family from different owners, as in `a.money.gbp / b.money.eur`.
2. A measure with compound units has no unit given by a plain number.
3. In `(lines -> first).amount as gbp` the row's scale applies: a value keeps its owner. The sentence of the reference that says the import's scale changes.
4. A compound unit whose factors cancel, such as `eur/usd`, is rejected by `plan`: every measure has a dimension.
5. Exponents of units and of dimensions are from -1,024 to 1,024.
6. A measure type and all types that extend it are one declaration in each version of its definition.
7. A dynamic unit that cancels inside a compound is not read, and needs no owner.
8. A conversion to a unit that may take its scale from several instances is a planning error. A response shows every unit it can.
9. A bare unit is for a value with one source of its scale; a qualified unit always takes the scale of what it names.
10. `uses global` is removed: specs share data only through `uses` and `-> with`.
11. Every measure type has a unit with a fixed value, a plain number or a compound of such units.
12. For list keys, theorem 6 speaks of the values that `entry` and `lookup` read; typing covers the keys that `unique` and `index` compare.
13. Value typing checks the type of each owner without evaluating it, and a value passes from one frame to another only when the old and the new owner path have the same outcomes, a veto and waiting included. What an owner evaluates to is a corollary of theorem 1.
14. The pass-through of an implicit parameter through providers goes with `uses global`, which alone needed it: from `CORE.md` now, from the Rust and its proofs in step 3.
15. A frame is well typed for a scope only when the type of every variable is well formed in it: a type names no variable that the scope does not have. Without this, type soundness is false.
16. Level 2 states theorem 6 and the owner corollaries of theorem 1 in full: scales of calculations that veto, a power of zero, a named owner only where no operand's type has one, the keys that `unique` and `index` compare, and the owners of a sum.
17. A row type moves only between frames of one instance.
18. Type soundness is not weakened. Where the Lean typing asks more than `CORE.md`, `CORE.md` is strengthened to say it: a difference is closed by strengthening the text, never by removing a condition from typing. No condition leaves value, thunk, instance or frame typing, no relation used in a conclusion admits more, no proposition gains a premise, and a side proposition never replaces a condition of typing.

On 2026-11-27:

19. Value typing of an index asks that every two keys have an ordering, besides that they are distinct. Level 2 still orders two times only when their offsets are equal; the text orders all times.
20. Lengths are part of the typing judgments of the text for values, thunks, instances and frames, and of the typing of terms that these use. Type soundness gives the length for every well-typed frame.
21. The vetoes "the key contains no value" and "duplicate key" have as source only an `entry` whose values make such a key, and an `index` whose entries are not distinct.
22. The text states the limits on literals: numbers, texts, dates, times and the scales of units.
