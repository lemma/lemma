---
nav_title: Composing specs
nav_order: 60
---

# Composing Specs

Once a Spec can reference its own Data and Rules, it can import another Spec with Uses and reference its members through an alias. This chapter covers composition, temporal versions, planning checks, and (last) repositories and registry imports for advanced usage.

For syntax details see [Using other Specs](../reference/readme.md#using-other-specs).

## Importing another Spec

A Lemma source file defines one or more Specs. Each Spec is a namespace of Data and Rules. With Uses, you import another Spec under an alias and refer to its members through that alias. Read a value with `alias.field`, use a dependency Rule with `alias.rule_name`, and reuse an imported Data declaration as a parent type with the alias: `data country: iso.code`. A bare name that an import declares is a planning error.

```lemma
spec premium_membership

data discount_rate: 10%

rule free_shipping_threshold:
  50

rule monthly_bonus_points:
  100


spec membership_benefits

uses membership: premium_membership

data monthly_spend: 150

rule discount:
  monthly_spend * membership.discount_rate

rule bonus_points:
  membership.monthly_bonus_points
```

- `uses membership: premium_membership` binds alias `membership` to Spec `premium_membership`.
- `uses premium_membership` uses an implicit alias equal to the full target name.
- `membership.discount_rate` reads Data from the imported Spec.
- `membership.monthly_bonus_points` uses a Rule from the imported Spec.

A minimal two-Spec example:

```lemma
spec base_employee

data name:   "John Doe"
data salary: 5_000


spec manager

uses employee: base_employee
  -> with name: "Alice Smith"
  -> with salary: 8_000

rule manager_bonus:
  employee.salary * 0.15
```

`uses alias: target` imports a Spec under an explicit alias; a bare `uses target` defaults the alias to the full target name. Read Data and Rules as `alias.field` or `alias.rule_name`.

## Setting Data on an import (`uses` block)

`uses` registers an import; it does not set runtime values on the dependency. Bind imported slots under the `uses` line with `-> with path: …` (path relative to the imported spec):

```lemma
spec inner

data x: number
  -> suggest 1


spec outer

uses i: inner
  -> with x: 42

rule r:
  i.x
```

- `-> with x: 42` sets Data `x` on `inner` to `42`.
- `-> with x: i` is an error: `i` is a Spec reference, not a value.
- A rule may return the alias: `rule chosen: i unless flag then other`. `chosen.x` reads `x` on whichever instance was chosen. It must exist in every spec the branches can select, with types that meet.
- Standalone `with copy: i.x` is a parse error; nest `  -> with` under `uses` (see [Reference](../reference/readme.md#setting-data-on-an-imported-spec-uses-block)).

The binding path must be relative to the imported spec (`x`, not `i.x`). Local slots use `data`.

A slot bound under `uses` is sealed. A value (`-> with x: 42`) fixes `i.x`; a data or Rule reference (`-> with x: base`, `-> with x: src.total`) copies from that source. Evaluation data for `i.x` is a request error: only data a `uses` leaves unbound can be supplied at evaluate.

See [Setting data on an imported spec](../reference/readme.md#setting-data-on-an-imported-spec-uses-block).

### Global instances

Every `uses` line makes its own instance. When several specs each import the same spec for evaluation-wide data, such as exchange rates, write `uses global` instead: every `uses global` of that spec in one repository reads one instance per evaluation and version.

```lemma
spec rates

data usd_per_eur: number
  -> minimum 0

rule eur_per_usd:
  1 / usd_per_eur


spec purchase

uses global rates

data price_usd: number

rule price_eur:
  price_usd * rates.eur_per_usd


spec shipping

uses global rates

data freight_usd: number

rule freight_eur:
  freight_usd * rates.eur_per_usd


spec order

uses purchase
  -> with price_usd: 1_200

uses shipping
  -> with freight_usd: 150

rule cost_eur:
  purchase.price_eur + shipping.freight_eur


spec order_test

uses global rates
  -> with usd_per_eur: 1.25

uses order

rule cost_is_right:
  order.cost_eur is 1_080
```

Evaluate `order` with `global.rates.usd_per_eur=1.25`: both imported specs read that one rate, and `cost_eur` is 1080. The global instance takes only evaluation data, under `global.<spec>.<field>`. A `-> with` into `purchase.rates` is a planning error, and `purchase.rates.usd_per_eur` is a request error that names the global key.

#### Providing a global

`uses global rates -> with usd_per_eur: 1.25` in a spec is a provider: that spec and every spec below it read this instance for `uses global rates`. Fields the provider leaves unbound read the global outside the spec. Every spec can be the evaluated one, so a test spec pins the globals of everything it uses this way: `order_test` above provides the rate, and evaluating it needs no evaluation data (`cost_is_right` is true).

- A provider inside another provider's subtree wins for its own subtree. Specs outside the providing spec still read the global.
- A provider is per instance of the providing spec, so a provider in a list row's spec is per row and can bind row data (`-> with weight: weight`).
- A spec that provides `rates` writes no other `uses global rates`. A provider supplies an instance of every version of `rates`, so every version must have the fields it binds, at the types it gives them. No `-> effective` on it or on a `uses global rates` below it.
- The provided data is sealed: a `-> with order_test.rates.usd_per_eur` from a consumer is a planning error, and evaluation data through a slot under the provider is a request error. The global key of a field a provider binds is a request error too when no rule reads that field outside a provider (`global.rates.usd_per_eur` for `order_test`, or for a spec that uses `order_test`).
- The global belongs to the repository whose specs write `uses global`. A library that writes `uses global rates` keeps its own instance, with data under `@owner/library global.rates.<field>`.
- A `uses global rates` reads the global instance of the version of `rates` in force at its effective instant, as an unpinned `uses` selects a version (see [Interface compatibility](#interface-compatibility-contract-changes)). With `-> effective`, each slot reads the global instance of the version its own pin selects.
- A unit sized by the global's data resolves without qualification when every route reaches the same instance.

## Temporal versions

The same Spec name may appear several times with different effective datetimes (`spec Name 2025-05-01`). Each declaration is immutable; you add a new row on the timeline instead of editing history in place.

```lemma
spec pricing

data base_price: 20
data quantity:   number

rule total:
  base_price * quantity


spec pricing 2025-01-01

data base_price: 25
data quantity:   number

rule total:
  base_price * quantity
```

Evaluate with different effective dates:

```bash
lemma evaluate pricing --effective 2024-06-01   # uses base_price: 20
lemma evaluate pricing --effective 2025-06-01   # uses base_price: 25
```

Which row applies at evaluation time is determined by the `--effective` instant (CLI) or `Accept-Datetime` (HTTP) for the Spec you evaluate.

### Unpinned vs pinned Uses

| Form | Meaning |
|------|--------|
| `uses dep` | Unpinned. The import selects the version of `dep` in force at this Spec's effective instant. Every version of `dep` whose range intersects this Spec's range can be selected, and planning checks each of them. Values resolved through the import can change when `dep` gains a new row. Every such version must provide what this Spec uses (see [Interface compatibility](#interface-compatibility-contract-changes)). |
| `uses dep 2025-06-01` | Pinned to an instant. One body of `dep` active at that datetime, including its transitive imports. Later rows of `dep` do not affect this edge. |
| `uses dep` with `-> effective <date>` | Dynamic pin. One local date or datetime data or rule chooses the body at evaluation. Dependency version dates do not split the consumer. Every version must provide what this Spec uses; help text, constraints such as options, and units this Spec does not name may differ across versions. |

An unpinned import (`uses pricing`) follows the dependency's timeline; a pinned import (`uses p: pricing 2025-06-01`) freezes the dependency at that instant. A dynamic pin keeps one consumer plan and selects the body from a date-typed local value:

```lemma
spec alpha2 2020-01-01

data code: text
  -> option "NL"
  -> option "CS"

rule name:
  veto "unknown"
  unless code is "NL" then "Netherlands"
  unless code is "CS" then "Serbia and Montenegro"


spec alpha2 2023-01-01

data code: text
  -> option "NL"
  -> option "RS"

rule name:
  veto "unknown"
  unless code is "NL" then "Netherlands"
  unless code is "RS" then "Serbia"


spec intake

uses iso: alpha2
  -> effective birth_date
  -> with code: birth_country

data birth_date:    date
data birth_country: text

rule birth_country_name:
  iso.name
```

Do not combine a trailing literal pin with `-> effective` on the same `uses`. A literal pin at an instant where no version of the dependency is in force is a planning error. A dynamic pin whose date is before the first version of the dependency vetoes, since that date is data.

#### Unpinned: values follow the timeline

```lemma
spec policy

rule discount:
  10


spec policy 2025-05-01

rule discount:
  25


spec shop 2025-01-01

uses p: policy

rule d:
  p.discount
```

Evaluating `shop` in early 2025 yields `d = 10`; from May 2025 onward, `d = 25`. The Uses line is unchanged; the import selects the policy version in force at the effective instant, so the result changes on 2025-05-01.

A consumer with no effective date on its Spec line (origin) selects in the same way: its range starts at the beginning of time, so every version of the dependency in force within that range can be selected.

#### Pinned: freeze a dependency at one instant

```lemma
spec finance

data money: measure
  -> unit eur: 1.00


spec finance 2025-07-01

data money: measure
  -> unit eur: 1.00
  -> unit usd: 0.91


spec shop 2025-01-01

uses f: finance 2025-02-01

data money: f.money
data price: money

rule doubled:
  price * 2
```

`shop` keeps the February 2025 finance shape (EUR only) even when you evaluate in September 2025. Pinning locks a tariff or regulation snapshot into the consumer.

## Planning checks

Before `evaluate`, planning validates the dependency graph. Two temporal failures authors see most often:

### Temporal coverage (gaps)

Unpinned `uses dep` requires `dep` to exist for every instant in the consumer's temporal range. If the consumer starts in January but `dep` only exists from July, planning fails (no active version / not active at that instant).

Fix: add an earlier `spec dep` row, move the consumer's `effective_from` later, or pin `uses dep 2025-08-01` so the consumer no longer requires `dep` to cover its whole range.

### Interface compatibility (contract changes)

When an import can select more than one row of the same dependency (an unpinned `uses` whose range spans several rows, or a dynamic pin), each of those rows must provide what the consumer uses through the import. A dependent breaks only on what it uses:

- A name is used when the consumer writes it after the alias: in a rule (`f.total`), as a type (`data price: f.money`), or in `-> with` on the `uses` row. It must exist in every row, with a type of the same kind in each.
- A unit is used when the consumer names it: in a literal (`12 usd`), in `as` or `in`, or through evaluation data given in that unit. It must exist in every row.

Names and units the consumer does not use, `help` text, and constraints such as `minimum`, `maximum`, options and `decimals` may change freely between rows, and new names in a later row are fine. Constraints are checked against the row in force when data is bound.

Measures from different rows meet at their shared units. A later row that adds a unit, as `finance 2025-07-01` above adds `usd` to `money`, is compatible with an unpinned `uses f: finance` and `data money: f.money`: through the import, `money` offers `eur`, the unit both rows declare, and the consumer can name `usd` only once every row in its range declares it. A shared unit must have the same value in every row, and a unit with a fixed value in one row cannot be sized by data or a rule in another. Rows that meet must share a unit with a fixed value: units sized by data or a rule alone do not tie the rows' measures to one base.

Incompatible examples: a later row removes a name the consumer reads, leaves a type with no unit with a fixed value in common with another row, or changes the base type of a name the consumer reads. Planning names the member and the rows; when the base type changes, the message shows both types, for example `rule 'fee' has type number in calc and text in calc 2025-06-01`.

Fix: pin `uses f: finance 2025-02-01`, or add a new temporal row of the consumer written for the new dependency body.

Coverage is presence on the timeline; interface validation checks, across those rows, what the consumer uses.

### Same name, different bodies

You may import an earlier temporal row that shares your base name:

```lemma
spec finance 2026-01-01

data rate: 1


spec finance 2027-01-01

uses f26: finance 2026-01-01

rule ok:
  f26.rate
```

Planning rejects a Uses edge that resolves to the same Spec body (self-reference):

```lemma-skip
spec finance

uses finance


spec finance 2026-01-01

uses finance 2026-01-01
```

A later row must not use unpinned `uses finance` when that resolves to itself at that row's instant. Pin an earlier row (`uses f26: finance 2026-01-01`) instead.

Cycles across temporal rows (2026 → 2027 → 2026) are rejected as dependency cycles.

## Repositories

When Specs in the same project share a name, Repo blocks namespace them so they do not collide. Cross-repo targets use a repo qualifier on the Uses line:

```lemma
repo accounting

spec invoice

data total: 1


spec billing

uses inv: accounting invoice

rule out:
  inv.total
```

Cross-repo targets use a repo qualifier on the Uses line (`accounting invoice`). When you `evaluate` a Spec from the default repository, use its unqualified name; the CLI does not pick between two loaded Specs with the same name in different repos.

Most projects never need Repo blocks: files without one belong to the default repository. Repositories installed from LemmaBase live under their own `@owner/name` names (see [LemmaBase](#lemmabase) below).

## LemmaBase

When Specs live outside your project, import them from LemmaBase with `@owner/repo` qualifiers:

```lemma
spec invoicing

uses @iso/countries alpha2

data price: measure
  -> unit eur: 1

data country: alpha2.code

rule tariff:
  0 eur
  unless country is "NL" then price * 5%

rule total:
  price + tariff
```

Install repositories before running:

```bash
lemma install --all           # install all @... repositories into lemma_deps/
lemma install @iso/countries -f   # force re-install if content changed
```

Importing from LemmaBase uses `@owner/name` on the `uses` line (for example `uses iso: @iso/countries alpha2`). `Engine` does not auto-fetch; install with `lemma install` (or your SDK's `install`) first, then load. See [LemmaBase](../reference/registry.md).

## Evaluating a composed Spec

You always `evaluate` (or call the API for) a named root Spec in a repository, with an effective instant:

```bash
lemma evaluate membership_benefits --effective 2025-03-01
```

- The engine selects the consumer's version in force at that instant.
- Unpinned imports: paths such as `p.discount` use the dependency version in force at that instant.
- Pinned imports: the dependency body stays at the pinned instant.

To inspect Types (local data declarations), Data (inputs rules need), and rules for that version:

```bash
lemma show membership_benefits --effective 2025-03-01
```

Evaluation-data-aware discovery of what a concrete `evaluate` still needs comes from each rule's `missing_data`, not from `show`. Library specs with no rules list their declarations under Types (`x-lemma-types`); Data/`properties` stays empty.
## Quick decision guide

| Goal | Pattern |
|------|---------|
| Track compatible dependency rows across the consumer's lifetime | `uses dep` (unpinned) |
| Lock a regulation / tariff / spec version at a known date | `uses dep 2025-06-01` |
| Import an earlier row of the same Spec name | `uses prev: finance 2026-01-01` |
| Reuse a Data shape from a library | `uses iso: @iso/countries alpha2` and `data x: iso.code` |
| Set Data on an imported Spec | `uses alias: spec` then `  -> with path: value` |
| Read import Data in a Rule | `rule r: alias.field` |

If planning fails, check whether the message is coverage, interface, self-reference, or cycle. Each remedy is different (see above).

## Next up

[Numeric precision](precision.md): exact rational arithmetic, limits, and client parsing.
