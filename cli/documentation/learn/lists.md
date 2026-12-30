---
nav_title: Lists
nav_order: 65
---

# Lists

A list is an ordered sequence of rows. A row is either a value (`money list`) or an instance of a Spec (`employee list`). A Spec describes the columns: each Data is a column, and each Rule is a computed column that is evaluated per row.

Lists have no literal syntax. You build them line by line with `-> add`.

For syntax details see [Lists](../reference/readme.md#lists) in the reference.

## Value lists

`V list` is a type, written the same way as `V range`. Each `-> add` adds rows, separated by commas.

```lemma
spec fares

data money: measure
  -> unit eur: 1.00

data fares: money list
  -> add 89 eur, 120 eur, 64 eur

rule cheapest_fare:
  fares -> min

rule total:
  fares -> sum

rule high_fares:
  fares -> where >= 100 eur

rule fare_count:
  fares -> count
```

- `data fares: money list -> add ...` is an overridable default. Evaluation data replaces the whole list, or patches individual cells with dotted keys (see [Evaluation data](#evaluation-data)).
- `data fares: money list` without rows is an empty list.
- On a value list, a condition (`where`, `any`, `all`) starts with the comparison operator. The row value is the left operand: `fares -> where >= 100 eur`. Compound `and` / `or` needs call form: `fares -> where(> 5 or is 3)`. Bare `where > 5 or is 3` is a parse error. Chained `where` still means conjunction.
- Value lists are numbered. `-> key` is only for instance lists.

## Instance lists

Caller-owned instance lists are `data`: `data staff: employee list`. Import the row Spec with `uses`; its data and rules become local to this Spec. Each `-> add` line adds one row as comma-separated `field: value` pairs.

```lemma
spec employee

data name: text
data salary: measure
  -> unit eur: 1.00

rule bonus:
  salary * 10%


spec payroll

uses employee

data staff: employee list
  -> add name: "Ada",   salary: 9_000 eur
  -> add name: "Grace", salary: 9_500 eur

rule total_bonus:
  staff -> sum bonus

rule top_earner:
  staff -> sort salary desc -> first

rule top_bonus:
  top_earner.bonus
```

- Declare `uses employee` to bring the row Spec into scope. Then write `data staff: employee list` for a caller-owned list. With `uses worker: employee`, write `data staff: worker list`. A sealed catalog is a list-valued rule. Instance-list conditions are ordinary boolean expressions: `staff -> where(bonus > 500 eur or salary < 3_000 eur)`.
- `bonus` runs once per row. Each row reads only its own Data.
- In a command argument, both the row's names (`bonus`, `salary`) and the enclosing Spec's names are in scope. A name that exists in both places must be qualified with the list name, as in `staff.salary`. A path that starts with a list name and has more than one valid reading, such as `parts.share` inside `parts.parts -> sum ...`, is a planning error; write the list in full (`parts.parts.share`).
- `top_earner` is a single row. Read its properties with a dot, as you would on a `uses` instance.
- A row property can itself be a `uses` instance. The returned value stays bound to that row, so `(lines -> first).item` returns a row value such as `lines.1.item`, and its Data and Rules can be read with another dot.
- Type position names the row field through the `uses` alias (`data ordered: menu_item.drink`) or through a caller-owned list (`data ordered: menu.drink`). A rule named `menu` is not a type path. When data of the row sizes a unit of the type, `data` names it through the `uses` alias only (see [Qualifying units](../reference/readme.md#qualifying-units)).

An imported instance can seal one of its list slots from other named instances:

```lemma
spec node

data money: measure
  -> unit eur: 1.00

data is_leaf:    boolean
data unit_price: money
data children:   node list


spec tree

uses left: node
  -> with is_leaf: true
  -> with unit_price: 5 eur

uses right: node
  -> with is_leaf: true
  -> with unit_price: 9 eur

uses mix: node
  -> with is_leaf: false
  -> with children: left, right

rule child_count:
  mix.children -> count
```

`mix.children` is sealed, so evaluation data cannot replace it. Its rows follow the comma order, not declaration order. Repeating an alias is allowed without `-> key`; in a keyed list every row still needs its own key. Cyclic wiring between sealed list slots is a planning error.

A list slot may also wire to one list-typed data or rule reference, the same way a scalar slot wires with `-> with y: p.doubled`:

```lemma
spec row

data n: number


spec catalog

uses row

rule rows:
  row list
  -> add n: 5


spec consumer

uses row

data rows: row list

rule total:
  rows -> sum n


spec root

uses catalog

uses c: consumer
  -> with rows: catalog.rows

rule out:
  c.total
```

Here `catalog.rows` is a list-valued rule. The consumer's `rows` slot is sealed to that list. A sealed data list on another `uses` wires the same way.

## Keys and `find`

Every list is keyed. With `-> key` (at most once, before the first `-> add`), rows are identified by those fields. Without it, rows are numbered `1` to `n` in row order.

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

- `find` is the only lookup. It takes one value per key field, in `-> key` order: `rates -> find parcel_weight, parcel_volume`. On a numbered list, it takes a row number.
- Planning checks the source rows: a duplicate key is an error. When the key field has options, a row key must be one of those options; options need not all have a row.
- A `find` with no matching row vetoes. A missing row never turns into a default.
- `menu_item.drink` in a type position names the row Spec's type through the `uses` alias, so `ordered` accepts only the menu's drinks. `data ordered: menu.drink` names that same type through the caller-owned list. A list-valued rule is not a type path.

A key field of a range type matches by containment. Lists chosen by a Rule must have the same key:

```lemma
spec rate

data weight: measure
  -> unit kilogram: 1.00

data money: measure
  -> unit eur: 1.00

data band:  weight range
data price: money


spec parcel_shipping

uses rate

data standard_rates: rate list
  -> key band
  -> add band: 0 kilogram...2 kilogram,   price: 4.95 eur
  -> add band: 2 kilogram...10 kilogram,  price: 6.95 eur
  -> add band: 10 kilogram...23 kilogram, price: 13.95 eur

data express_rates: rate list
  -> key band
  -> add band: 0 kilogram...2 kilogram,   price: 9.95 eur
  -> add band: 2 kilogram...10 kilogram,  price: 12.95 eur
  -> add band: 10 kilogram...23 kilogram, price: 19.95 eur

data parcel_weight: rate.weight
data express:       boolean

rule rates:
  standard_rates
  unless express then express_rates

rule shipping_cost:
  (rates -> find parcel_weight).price
```

A parcel weighing 1 kilogram costs 4.95 eur standard and 9.95 eur express. A weight outside every band vetoes.

## Commands

List commands are written after `->` in Rules. A command takes its argument bare when the argument is one operand (`staff -> sum bonus`). Otherwise it uses parentheses (`lines -> sum(qty * price)`).

`->` applies to everything on its left up to a comparison, `in`, `not`, `and`, `or`, `then` or `unless`. So `items -> count > 0` means `(items -> count) > 0`, and `a + b -> sum x` means `(a + b) -> sum x`. To compute with the result, put parentheses around the command: `own_cost + (components -> sum unit_cost)`. Writing `items -> count + 1` is an error that asks for those parentheses.

| Command | Result | Empty list |
|---------|--------|------------|
| `sum`, `avg`, `product` | total, mean, product | `sum` is 0; `avg` and `product` veto |
| `min`, `max` | smallest, largest value | veto |
| `count` | number of rows | 0 |
| `any`, `all` | boolean | `any` is false; `all` is true |
| `where` | matching rows | empty list |
| `sort ... asc` / `sort ... desc` | rows in that order (stable) | empty list |
| `top n` | first `n` rows | empty list |
| `first`, `last`, `find` | one row | veto |
| `add` | rows appended | |

If any row vetoes inside `sum`, `avg`, `product`, `min`, `max`, `any`, `all`, `where` or `sort`, the command vetoes with the first such row's reason. `count` never vetoes because of a row.

## What a list dictates to its rows

The `-> with` under a `uses` also binds the rows of a list that names it. Every row reads the value of the Spec that holds the list:

```lemma
spec order_line

data vat_rate: ratio
data price:    number

rule vat:
  price * vat_rate


spec order

uses order_line
  -> with vat_rate: vat_rate

data vat_rate: ratio
data lines:    order_line list

rule vat_total:
  lines -> sum lines.vat
```

- The value is a literal, data or Rule of the Spec that holds the list, as for any `uses` binding. It holds for rows evaluation data supplies, for rows written in the Spec, for rows a consumer puts in (`uses order -> with lines: ten, twenty`), and for rows a Rule writes or a list reference gives.
- The field is sealed: a row of evaluation data that supplies it is a request error, and a written row or a row a consumer puts in that sets it is a planning error. Show lists it as no field of the rows.
- A missing value is asked of the Spec that holds the list, once (`vat_rate`), not per row.
- With several `uses` of one Spec, the bindings of the alias the list names apply: `uses low: order_line -> with ...` and `data lines: low list`.
- It holds at every level: a row dictates to the rows of its own lists.
- A `-> key` field cannot be dictated. A row a Rule writes (`lines -> add price: 5`, `order_line list -> add price: 5`) takes the bindings too; setting such a field on it is a planning error.
- Rows of a list a list reference gives (`uses order -> with lines: other.lines`) are copies of the rows they are given: each holds what its row holds, and takes the bindings. A field both write is a planning error.
- A Rule that reads the rows cannot feed what the rows are given: that is a circular dependency.

## A list of its own rows

A Spec may hold a list of its own rows. The depth then comes from evaluation data, and evaluation runs bottom-up:

```lemma
spec part

data components: part list
data money: measure
  -> unit eur: 1.00

data quantity: number
data own_cost: money

rule unit_cost:
  own_cost + (components
    -> sum(components.quantity * components.unit_cost))
```

- Only `data x: own_spec list` inside that Spec may refer to the Spec itself. A self-list has no source rows; its rows come only from evaluation data.
- A row never reads its parent. A parent dictates what its rows read: `uses part -> with ...` inside `spec part` binds its own rows, at every level (see [What a list dictates to its rows](#what-a-list-dictates-to-its-rows)). It is no instance to read: `part.unit_cost` inside `spec part` is an error.
- Pin the row Spec when the body must stay fixed: `uses part 2024-01-01` then `data components: part list`.

## List size

A shipment can contain one to twelve parcels. Both sizes count toward the same limit.

```lemma
spec small

data weight: number


spec medium

data weight: number


spec shipment

uses small

uses medium

data items: spec list
  -> options small, medium
  -> minimum 1
  -> maximum 12

rule size:
  items -> count
```

With no written rows, omitting `items` gives an empty list. Both omission and an explicit `[]` violate the minimum. A thirteenth parcel violates the maximum. The same commands work on value lists and lists of one Spec. To limit each parcel’s weight, place the bounds on `weight`.

## Evaluation data

A data list is one input. You may replace every row with one JSON array, or supply individual fields that no `uses -> with` binding seals with dotted keys that match ask keys (`staff.2.salary`). In a value list the cell is a row (`fares.2`).

On a numbered list, array order becomes Lemma rows `1` to `n`: the first element is `staff.1`, not a 0-based host index. Ask keys, MissingData, `find`, and request error paths such as `staff.2` use those Lemma numbers. Keep the JSON array; do not send an object keyed by `"1"`, `"2"`, ….

- Value list: an array of literal strings, `{"fares": ["89 eur", "120 eur"]}`.
- Instance list: an array of objects, keyed by the row Spec's Data names: `{"staff": [{"name": "Linus", "salary": "7000 eur"}]}`.
- Dotted patch: `{"staff.2.salary": "8000 eur"}` sets the salary for the second row, even if `-> add` gave it a salary. Other rows and fields keep their values. A field bound by `uses -> with` cannot be supplied. Sending both the whole list key and a dotted key for the same list in one request is an error, also inside one row object.
- Value list patch: `{"fares.2": "95 eur"}` replaces row 2 of the rows the Spec writes and keeps the others. Rows are numbered from 1. A key that names no row (`fares.4` of three rows, `fares.last`) is a request error, and so is a key into a list bound by `uses -> with`. A bad value vetoes the list, and two keys for one row (`fares.1`, `fares.01`) are a request error.
- `[]` is an explicit empty list.
- A `null` item is a request error. A `null` field inside a row object leaves that field unsupplied, so it is reported as missing data with its row number.

Lists are passed as JSON through `lemma evaluate <spec> -` on stdin, the HTTP POST JSON body, MCP `evaluate`, and the SDKs. `name=value` arguments and form bodies cannot carry a list.

```bash
echo '{"staff": [{"name": "Linus", "salary": "7000 eur"}, {"name": "Ada", "salary": "9000 eur"}]}' \
  | lemma evaluate payroll - now=2026-03-15 --json
```

## Results

A Rule that returns a list has a `list` field with one entry per row. A Rule that returns a row has a `row` reference: the row Spec, the instance path (`staff.2` or `lines.1`) and an `index`. `instance` is the Lemma path, 1-based where it names a row. `index` is a 0-based offset into the response's `rows` array, not the Lemma row number. `rows` holds each referenced row once, with its Data and Rule results. A Rule that returns a `uses` instance has a `spec` reference with its Spec and instance path. Name a property such as `employee.bonus` in `--rules` to get its value. With `staff` supplied as evaluation data (abridged):

```json
{
  "results": {
    "top_earner": {
      "rule_type": "instance",
      "result": "staff.2",
      "row": { "instance": "staff.2", "spec": "employee", "index": 0 }
    }
  },
  "rows": [
    {
      "spec": "employee",
      "effective": "2026-03-15T00:00:00Z",
      "data": { "name": { "result": { "result": "Grace", "text": "Grace" } } },
      "rules": {
        "bonus": {
          "result": {
            "result": "950 eur",
            "preferred_unit": "eur",
            "measure": { "eur": { "negative": false, "numerator": "950", "denominator": "1" } }
          }
        }
      }
    }
  ]
}
```

`lemma show --json` describes a list as a JSON array. The `items` of an instance list refer to the row schema in `$defs`. With rows in the Spec, `default` is the evaluation data those rows stand for (abridged to `drink`):

```json
"menu": {
  "type": "array",
  "items": { "$ref": "#/$defs/LemmaRow_menu_item" },
  "default": [{ "drink": "espresso" }, { "drink": "latte" }]
}
```

A row field bound to enclosing data (`income: income`) has no value before a run, so that list has no `default`.

## Named instances in a list

`-> add ada` fills a row from the instance `ada`. A value bound or supplied on `ada` is the row's value too, and a value the row needs that nothing gives is asked as `ada.salary`. Evaluation data for the row's own key (`staff.1.salary`) replaces a value supplied for `ada`, or a default, for that row only; a value written on `ada` is copied as written and cannot be supplied again. A row put in from an instance that writes a field the list's `uses` also writes is a planning error.

## Rows of different Specs

A list in a Rule can hold instances of different Specs. Write `spec list` and name the instances:

```lemma
spec van

data payload:    number
data daily_rate: 95

rule cost:
  daily_rate


spec bicycle

data electric: boolean

rule cost:
  12
  unless electric then 20


spec fleet

uses transporter: van
  -> with payload: 900

uses courier: bicycle
  -> with electric: true

rule vehicles:
  spec list
    -> add transporter, courier

rule total_cost:
  vehicles -> sum cost

rule cheapest:
  vehicles -> sort cost asc -> first

rule cheapest_cost:
  cheapest.cost


spec dispatch

uses van

uses courier: bicycle

data vehicles: spec list
  -> options van, courier

rule total_cost:
  vehicles -> sum cost
```

`total_cost` is 115: 95 for the van and 20 for the electric bicycle. Each row uses the `cost` of its own Spec, and `cheapest` is the row `courier`.

- A property that you read must exist in every Spec that the rows can have, with compatible data types. `vehicles -> sum payload` is a planning error, because `bicycle` has no `payload`. Properties that you do not read may differ.
- In a Rule, `spec list` takes named instances. To write field values, import the row Spec with `uses van` and write `van list -> add payload: 900`. A `van list` constructor accepts only vans.
- `unless` branches may return lists of different Specs, and two versions of one Spec work the same way.
- `-> key` needs rows of one Spec.
- In the results, `spec` in the `row` reference and in `rows` is the Spec of that row.

In `dispatch`, the caller chooses each row from the local imports. Writing `-> option van` and `-> option courier` on separate lines means the same thing. Each row supplies its import name in `spec` and the inputs for that import:

```json
{"vehicles": [{"spec": "van", "payload": 900}, {"spec": "courier", "electric": true}]}
```

The two rows cost 115 together. Each row has its own inputs. The import determines which version applies and which fields a `with` binding has already filled.

For `data vans: van list`, the declaration selects the Spec for every row. The caller supplies the row fields without a Spec name.

## Filling one row

A spec that uses another can fill a field of one row that spec writes, by the row's number: `uses order -> with lines.2.price: 4 eur`. The field and the list are then sealed. See [Setting data on an imported spec](../reference/readme.md#setting-data-on-an-imported-spec-uses-block).

## List or named instances

- Use named instances (`uses buyer: party`, `uses seller: party`) when each instance has its own role. `uses -> with` seals those slots: evaluate data cannot override them.
- Use a data list when the rows are uniform and combined: summed, searched, filtered or counted, or when their number varies. Use a list-valued rule for a sealed catalog the caller must not replace.
