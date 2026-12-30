**Data: spoken question, not precomputed answer**

`data` declares variables. Constraints define validity. Type-only `data` (no value) is an input slot. Use real domain values. Never `"TODO"` or dummy placeholders.

**Spoken question**

Each `data` field's `-> help` is the sentence you would say to a person about their situation. If that sentence requires counting, converting, applying a legal threshold, or interpreting the policy, the field is wrong: those are `rule`s. Dates, amounts, and yes/no facts of the situation stay as `data`.

WRONG (elapsed time as a bare number; unit baked into the name):
```lemma-skip
data days_overdue: number
  -> help "How many days late is the book?"
```

RIGHT (facts of the situation; duration keeps its unit):
```lemma
spec library_return

uses lemma units

data due_date: date
  -> help "When was the book due?"

data return_date: date
  -> help "When was the book returned?"

rule overdue:
  due_date...return_date as day
```

Name the concept; keep the unit on the value, not in the field name (`see **Units**`).

WRONG (policy threshold already applied):
```lemma-skip
data qualifies_for_free_shipping: boolean
  -> help "Is the order €50 or more?"
```

RIGHT:
```lemma
spec shipping_threshold

data money: measure
  -> unit eur: 1.00

data order_total: money
  -> help "What is the order total?"

rule free_shipping:
  order_total >= 50 eur
```

Age-in-years can stay when that is what you would actually ask (e.g. senior discount). A birthday gate wants a birth date.

**Measure**

Use `measure` when the fact carries a unit: money, mass, distance, duration, rates, energy, and other dimensional quantities. Use `number` only when the value is truly dimensionless (counts, scores, IDs). Use `ratio` for proportions (`15%`, `50 permille`), not for currency amounts.

Declare a **named measure parent** once, then extend it on input slots:

```lemma
spec invoice

data money: measure
  -> unit eur: 1.00
  -> minimum 0 eur

data invoice_total: money
  -> help "What is the invoice total?"
```

`-> unit` rows define which units the type accepts; literals and comparisons use those units (`50 eur`, not a bare `50`). Name the concept (`invoice_total`, `package_weight`), not the unit in the field name (`price_eur`, `weight_kg`).

For physical quantities and time, import the standard library (`uses lemma units`) and prefer `units.mass`, `units.duration`, `units.length` over redefining SI units. Duration literals (`8 hour`, `25 year`), conversion (`as <unit>`), compound units (`eur/hour`), measure ranges, and calendar intervals are all covered in **Units**.

**Boolean naming**

Name booleans for the fact you mean; prefer the natural predicate with `-> suggest` for the usual case (`data item_damaged: boolean -> suggest false`). Do not invent awkward opposites (`item_undamaged`) or negated names (`not_*`, `no_*`, `has_no_*`).

**Constraints**

**Data types**

Primitives: `boolean`, `number`, `text`, `measure`, `ratio`, `date`, `time`, and `number range`, `measure range`, `date range`, `time range`, `ratio range`. Named parents (`data money: measure`) inherit constraints; see [Reference](https://lemma.run/reference#extending-data).

**Data commands by type**

| Type | `->` commands |
|------|----------------|
| `boolean` | `help`, `default`, `suggest` |
| `number` | `precision`, `minimum`, `maximum`, `help`, `default`, `suggest` |
| `measure` | `unit`, `precision`, `minimum`, `maximum`, `help`, `default`, `suggest` (see **Measure**, **Units**) |
| `ratio` | `unit`, `precision`, `minimum`, `maximum`, `help`, `default`, `suggest` |
| `text` | `option`, `options`, `length`, `help`, `default`, `suggest` |
| `date`, `time` | `minimum`, `maximum`, `help`, `default`, `suggest` |
| `number range`, `date range`, `time range`, `ratio range` | `lower`, `upper`, `minimum`, `maximum`, `help`, `default`, `suggest` |
| `measure range` | above |

On range types, `lower` / `upper` bound endpoints; `minimum` / `maximum` bound **span width**, not endpoints.

**Usage**

- Chain `->` rows on `data` only (rules have no constraints; see **Syntax**).
- `-> help` = spoken question (CS ask string).
- `-> default` = commit a value on a typed slot (callers may override); cannot combine with `suggest` on the same declaration.
- `-> suggest` = UI hint; does not fill or commit.
- Prefer `-> option` for closed text sets.
- Bounded domain on constraints (`-> minimum 0`), not veto (see **Veto**).
- Examples: type catalog [01_coffee_order.lemma](https://raw.githubusercontent.com/lemma/lemma/main/cli/documentation/mcp/examples/01_coffee_order.lemma); fee policy [02_library_fees.lemma](https://raw.githubusercontent.com/lemma/lemma/main/cli/documentation/mcp/examples/02_library_fees.lemma).
- Edge cases (compound units, qualifying units, calendar ranges): **Units** and [Reference](https://lemma.run/reference#data-commands).

**Lists**

A list holds ordered values of one data type or ordered Spec instances. `data fares: money list` holds values; `data staff: employee list` holds instances of Spec `employee` (import the row Spec with `uses employee`), whose `data` are the columns and whose rules are computed per row. No list literals: each `-> add` adds rows, comma-separated. A list without rows is empty, never missing data. Evaluation data may replace a whole list with one JSON array (strings for values, objects keyed by row data names for instances) or supply fields that no `uses -> with` binding seals with dotted keys (`staff.2.salary`, or `fares.2` for a row of a value list). Do not name data, rules, specs, aliases, or units after list keywords (see **Syntax**).

On any data list, `-> minimum 1` and `-> maximum 12` require one to twelve rows inclusive. Use nonnegative whole numbers. Put limits on the element type to constrain each value. The input schema exposes list limits as `minItems` and `maxItems`.

Use a data list when rows are uniform and combined (summed, searched, filtered, counted, or their number varies). Use named `uses` instances when each has its own role (`buyer`, `seller`); `uses -> with` seals those slots. Use a list-valued rule for a sealed catalog.

```lemma
spec menu_item

data drink: text
  -> options "espresso", "latte"

data price: measure
  -> unit eur: 1.00


spec coffee_order

uses menu_item

data menu: menu_item list
  -> key drink
  -> add drink: "espresso", price: 2.50 eur
  -> add drink: "latte",    price: 3.50 eur

data ordered:  menu_item.drink
data quantity: number

rule selected_drink:
  menu -> find ordered

rule total:
  selected_drink.price * quantity
```

- `-> key drink` identifies rows by field; without it rows are numbered `1` to `n`. Duplicate source keys are planning errors; a row key must be an allowed option when the field has options; `find` with no row vetoes.
- Type position uses the `uses` Spec alias (`menu_item.drink`), not the list name.
- A row reads only its own data. A value every row needs from the enclosing spec is bound once, under the `uses` the list names: `uses line -> with vat_rate: vat_rate` binds `vat_rate` in every row of `data lines: line list`, which then cannot set it. A value that differs per row is set in the row (`-> add band: 0 eur...38000 eur, rate: 36%`).
- Inside `spec part` with `data components: part list`, `uses part -> with x: y` binds `x` in its own rows, at every level.
- A spec may hold a list of its own rows (`data components: part list` inside `spec part`); rows come from evaluation data only.
- `data vehicles: spec list -> options van, bicycle` accepts rows such as `{"spec":"van","payload":900}`. Each option names a local `uses` import. Repeating `-> option` once per import means the same thing.
- A rule list may hold instances of different specs: `rule vehicles: spec list -> add transporter, courier` names `uses` instances. A property that is read (`vehicles -> sum cost`) must exist in every spec that the rows can have, with compatible data types. In a rule, `spec list` takes named instances only. Field pairs need a spec (`van list -> add payload: 900`). `-> key` needs rows of one spec.
- List commands (`find`, `sum`, `where`, ...) are rule expressions, never `data` commands (see **Rules**).
