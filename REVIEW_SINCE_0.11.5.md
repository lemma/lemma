# Lemma since 0.11.5 · compatibility and performance findings

21 December 2026 · Branch `lemma-core`

**Release assessment.** Two confirmed regressions silently change numerical answers when a named instance becomes a list row. A separate failure aborts JSON output for rows constructed by rules. These are the highest priorities because an author can supply valid data and receive a plausible wrong result, or successfully calculate a value and fail to deliver it.

This review compares [0.11.5](https://github.com/lemma/lemma/tree/cca55a762b8ac306bb52c7517d8a32ef8237c2f7) with a snapshot of the 0.12.0 working tree based on `5ef2af26d5a5b0f35fc0016d56c62bda812c72de`. The snapshot included uncommitted compiler, runtime and Core changes. Checking out the base commit alone will not reproduce it. This is a dated record, not a live list of outstanding tasks.

The [Core verification record](engine/verification/VERIFIED.md) describes guarantees for admitted programs. Source translation, request routing and result serialization need independent checks. The examples below show why. Code blocks marked as text include inputs that fail on the reviewed engine.

## 1. Named rows lose source data

### 1.1 Nested import falls back to its declaration

```text
spec tariff
data fee: number -> with 1

spec trip
uses tariff
rule total: tariff.fee

spec main
uses trip
uses outward: trip
data legs: trip list -> with outward
rule cost: legs -> sum total
rule original: outward.total
```

| Request | 0.11.5 original / cost | 0.12 original / cost |
|---|---|---|
| `outward.tariff.fee=9` | 9 / 9 | **9 / 1** |
| Same, plus `legs.1.tariff.fee=3` | 9 / 3 | 9 / 3 |
| Remove the default and supply only `outward.tariff.fee=9` | 9 / 9 | 9 / missing `legs.1.tariff.fee` |

The named instance receives the input. The row can accept its own override. Inheritance between the two fails. A default hides the failure.

### 1.2 Nested instance list falls back to its declaration or the empty list

```text
spec leaf
data q: number

spec node
uses leaf
data kinds: leaf list
rule s: kinds -> sum kinds.q

spec probe
uses node
uses m: node
data more: node list -> with m
rule via_naam: m.s
rule via_lijst: more -> sum more.s
```

With `{"m.kinds":[{"q":"5"}]}`, 0.11.5 returns 5 through both paths. The current engine returns **5 directly and 0 through the row**. In a separate case with a written child fee of 1 and a supplied fee of 9, the row returns 1 while the named instance returns 9.

This is the original [row_takes_the_list_supplied_on_its_instance](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/lists/row_copies.rs#L543) case.

**Shared cause of 1.1 and 1.2.** The inheritance loop in [Graph::row_arguments](engine/src/compiler/lower.rs#L1027) selects direct data definitions and skips imports and instance-list members. The row consequently lacks the source value for both forms of composition. The contract is that open fields inherit from the source, explicit bindings stay sealed and a row override affects only that row.

### 1.3 A scalar list inside a named row can prevent planning

```text
spec trip
data stops: text list

spec main
uses trip
uses outward: trip
data legs: trip list -> with outward
rule size: legs -> count
```

0.11.5 returns 1. The current engine rejects the spec with `input list 3.2 needs a fallback`. Adding `-> with "Utrecht"` to `stops` still fails. A scalar number field, a fully bound list, and using the template itself as the row all passed as controls. The count never reads `stops`.

This is a distinct failure in the same composition path. [Row assignment](engine/src/compiler/lower.rs#L814) introduces a private argument. [Emission](engine/src/compiler/lower/evidence.rs#L1675) represents it as `Given` without a fallback. [List admission](engine/src/core/plan/input_lists.rs#L145) rejects a request-visible list without a fallback when its application does not bind it. These are the relevant code paths. The precise generated member responsible has not been independently traced.

The complete [0.11.5 value-list fixture](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/lists/value_list_cells.rs) fails admission before evaluating `fares.2=5`. Removing the named trip row restores the expected total of 45. Individual cell overrides work in isolation.

## 2. JSON output can abort after successful calculation

```text
spec employee
data name: text

spec payroll
uses employee
rule staff: employee list -> with name: "Ada"
rule first_name: (staff -> first).name
```

Save as `payroll.lemma` and compare these calls in a development shell.

```sh
lemma evaluate payroll --path payroll.lemma --rules=first_name --json
lemma evaluate payroll --path payroll.lemma --json
```

Both versions return Ada for the first call. The second succeeds on 0.11.5 and aborts on the current CLI with `BUG: row belongs to the selected plan`. [Row serialization](cli/src/evaluation.rs#L273) expects [instance_spec](engine/src/compiler/api.rs#L588) to resolve the returned row's identity. Twelve distinct historical source samples reached this same panic. They are twelve reproductions, not twelve independent defects.

## 3. Additional confirmed incompatibilities

The historical sources linked below are from the [0.11.5 engine fixtures](https://github.com/lemma/lemma/tree/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests). A changed result or rejection establishes a compatibility difference. It does not by itself establish which behavior should be specified.

| Case | Observed behavior |
|---|---|
| Ordinary parent supplies a list to its rows | In [parent_bindings.rs](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/lists/parent_bindings.rs#L445), `uses line -> with rates: rates` and rates 1 and 2 on a line priced at 5 returned 15. Core now rejects the program. No recursion is involved. |
| Named row contains a list bound to another instance | Binding `b1.items` to `i1` and using `b1` as a written or appended row now produces a list type mismatch. Both forms previously succeeded. |
| Nested binding through a template | `uses t: template -> with m.kinds: one` returned 5 directly and 5 through a list. Planning now reports `expected a list operand`. |
| Dynamic effective date and unrelated units | The [invoice example](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/dynamic_effective.rs#L1055) imports two versions of a currency spec selected by `booking_date`. With `2025-03-01` the local rule `weight: 5 kg` returned 5 kg. Core now rejects the program. The precise cause is open. |
| Configured input sizes a row unit | A weight of 2 sizes `eur_per_stuk` through `per_stuk: 1 / gewicht`. A tariff of 2 returned 1. Planning now reports that the open row cannot read `per_stuk`. |
| Row-specific unit in a reduction | `lines -> sum(total as lines.money.usd as number)` returned 8 for 4 EUR at 0.5 EUR per USD. Planning now reports unknown qualifier `lines`. |
| Compatible unit extensions | In [extended measure arithmetic](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/extended_measure_arithmetic_display_unit.rs), adding 3 kcal per lap to 10 kcal / 2 meters returned 5.06 kcal per meter. Planning now requires a choice between two compatible measure types. A separate multiplication by 1 preserved the display unit correctly. |
| Dimensionless derived units | Declaring `mass_ratio: kg/kg` and `scaled_kg: mass_ratio*kg` previously yielded 20 scaled_kg in the recovered example. The declaration now fails because all dimensions cancel. |
| Imported unit scope | In [unit_scope_of_uses.rs](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/unit_scope_of_uses.rs#L149), `50 point as number` returned 0.5. A second indirect declaration now makes `point` ambiguous. |

Two known gaps are already described in the [list restoration plan](LIST_RESTORATION_PLAN.md). Recursive rows need lazy arguments supplied by the list owner at each level. The child reads its own local inputs. Composite keys need containment in every range dimension and conflict detection only where all dimensions overlap and exact components agree. Neither gap accounts for all the ordinary composition failures above.

## 4. Performance

Both versions were built in release mode in isolated directories under the same Nix toolchain on an Intel Core i9-9900K. The table gives wall-clock medians from the lower-contention repeat. The two versions alternated on one pinned logical CPU. Each had three process runs with one discarded warm-up and three measured batches per run. Preparation includes engine creation, source loading and selecting the plan. Each evaluation batch reused the prepared engine or plan and alternated `x` between 1 and 2. File reads and process startup were outside the timed regions.

| Workload | Prepare 0.11.5 (ms) | Prepare 0.12 (ms) | Evaluate 0.11.5 (µs) | Evaluate 0.12 (µs) | Evaluation change |
|---|---:|---:|---:|---:|---|
| Invoice, three rules | 1.18 | 0.13 | 5.29 | 3.53 | 1.5× faster |
| 26 annual versions | 4.41 | 0.66 | 5.67 | 11.40 | 2.0× slower |
| 1,000 chained rules, last result | 29.60 | 8.42 | 755.57 | 531.90 | 1.4× faster |
| Same chain, all rule results | 28.69 | 8.08 | 1,635.19 | 931.37 | 1.8× faster |
| 1,000 independent rules, one result | 23.43 | 8.21 | 19.22 | 527.89 | **27.5× slower** |
| Same independent rules, all rule results | 23.76 | 8.35 | 1,680.83 | 980.59 | 1.7× faster |
| 1,000 `unless` clauses, early match | 14.07 | 6.07 | 13.81 | 2.18 | 6.3× faster |
| 1,000 `unless` clauses, late match | 14.05 | 6.25 | 13.81 | 435.62 | **31.5× slower** |
| Sum 1,000 written rows | 2.79 | 4.27 | 1,301.05 | 1,587.50 | 1.2× slower |

**Selective evaluation.** The old API accepts a list of requested rules. The new API evaluates the plan and the caller reads individual results. [Core constructs root places](engine/src/core/eval/mod.rs#L84) and [runs each root](engine/src/core/eval/machine.rs#L475). The difference between the one-result and all-results cases matters for APIs that expose a single calculation from a large spec.

**Conditional evaluation.** The two inputs hit one of the first or last few comparisons in evaluation order. The old engine took approximately the same time in both cases. The new engine showed strong sensitivity to match position. The measurements do not identify the exact optimization responsible.

### Workload definitions and limitations

- Invoice computes `x * 75`, 20% tax and their sum. The temporal case imports a factor with annual versions 2001 through 2026 and multiplies by `x` at a 2026 selection. It does not alternate effective dates.
- The chain starts at `x + 1` and adds 1 per rule. Independent rule `r_i` computes `x + i` for i from 0 to 999. Both have a final rule reading `r999`.
- The conditional starts at 0 and appends `unless x is i then i` in ascending order 0 through 999 or descending order 1,000 through 1. The last matching clause wins. The row case sums prices 1 through 1,000 and adds `x`.
- The harness checked both alternating answers across versions. For all-results cases it summed the rendered integer results as a checksum. The old API received a numeric string and the new API a typed integer. Timings include public API input handling and reading the requested results. These are synthetic workloads, not isolated evaluator timings.
- Other processes ran on the host. A busier repeat showed the same direction for the two largest regressions, about 30× in each case. Absolute times varied. The temporary harness and binaries were not retained, so the numbers describe the reviewed snapshot only.

## 5. Compatibility sweep

The review extracted 2,560 distinct candidate sources from raw Rust string literals in the 0.11.5 engine fixtures. It selected the last spec name in each candidate and ran CLI JSON evaluation without supplied data. Formatted templates, fragments containing braces and sources over 5,000 characters were excluded. The scan compared process success. It did not establish equality of successful answers.

| Outcome | Sources |
|---|---:|
| Successful on 0.11.5 | 1,763 |
| Of those, successful unchanged on 0.12 | 1,172 |
| Additional successes after changing the standard import while preserving its alias | 391 |
| Still unsuccessful | 200 |

Of the 200 remaining cases, the first reported problem concerned local `now` resolution in 128, veto inspection in 17, JSON row serialization in 12, global syntax in 11, recursive row arguments in 6 and multiple range keys in 3. The other 23 included the unit, binding and selection issues above and stricter validation such as rejection of cross-dimension conversions. A source may have multiple problems. These counts are neither distinct defect counts nor a compatibility percentage for real applications.

## 6. Language decisions proposed for review

These are recommendations. They do not change the specification.

| Decision | Features |
|---|---|
| Keep | Named `global spec` declarations, independent version selection and calculation time, temporal expressions, one standard library, relative date predicates, windows and calendar periods. |
| Restore | Full inheritance of named instances, including nested imports and lists, recursive row arguments, multiple range keys, dimensionless derived units, row-specific scales and compatible unit extensions. |
| Retire | `uses global`, the separate `lemma units` import spelling, implicit coupling of calculation time to the effective date, and implicit conversion from a date to a time of day. |
| Decide separately | Inspection of unavailable results from third-party specs, the scope of imported unit names, and precedence of unparenthesized logical expressions. |

### One calculation clock

0.11.5 supplied bare `now` from the effective instant. The reviewed engine declares [`std.now`](engine/src/compiler/std.lemma#L11), while [relative and calendar operators](engine/src/compiler/lower.rs#L2975) resolve a local member named `now`. Supplying `std.now` alone did not make `event_date in past` plan. Adding `rule now: std.now` or declaring and supplying `data now: date` worked. The relative operators still exist.

1. Restore `now` as a language expression backed by one explicit calculation clock shared by the evaluation. Keep the effective date independent. Define missing-clock behavior and migration for specs that already declare a member named `now`.
2. Resolve `in past`, `in future`, duration windows and calendar predicates against that same clock. Verify timezone boundaries, nested imports and replay with fixed inputs.
3. Remove `std.now`, the local-name lookup and the need for forwarding rules once the replacement works. Keep unit declarations in the standard library.

### Other observed changes

- [Veto inspection](engine/src/compiler/lower.rs#L2396) still parses, but lowering rejects `is veto` and `is not veto`. A consumer can no longer use these operators to substitute a fallback or replace an upstream message. Guarding the original cause requires access to it, which a third-party spec may not expose. Decide whether to support this use case without weakening violation propagation.
- Subtracting `01:00:00` from `2024-01-01T03:30:00Z` previously yielded 150 minutes. The current diagnostic requires an explicit `as time` conversion.
- `not true or true` previously returned true and now requires parentheses. Conversely, `sqrt 9 + 7` previously required parentheses and now returns 10. Document both directions of the precedence change.
