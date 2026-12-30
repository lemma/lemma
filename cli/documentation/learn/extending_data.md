---
nav_title: Extending data
nav_order: 50
---

# Extending Data

Use `data` to define data once and reuse it across Specs. You can extend a declaration with `->` commands.

## Defining reusable data

After the colon, write a primitive data type or the name of existing data. The commands below define units and constrain the minimum value of `money`.

```lemma
spec warehouse_types

data money: measure
  -> unit eur: 1.00
  -> unit usd: 0.91
  -> minimum 0 eur

data mass: measure
  -> unit kilogram: 1.0
  -> unit gram: 0.001
  -> unit pound: 0.453592

data price:  100 eur
data weight: 75 kilogram
```

## Reuse across Specs

Import a Spec with `uses` and extend its data through the alias (`alias.field`).

```lemma
spec base_types

data currency: text
  -> option "EUR"
  -> option "USD"

data rate: ratio
  -> maximum 100%


spec checkout

uses base: base_types

data payment_currency: base.currency
data discount_rate: base.rate
  -> maximum 50%
```

The imported `data currency` declaration becomes the type for `payment_currency`; the local slot can add further constraints (`-> maximum 50%` on `discount_rate`).

See [Extending Data in the language reference](../reference/readme.md#extending-data) for the full list of Data commands.

## Next up

[Composing Specs](composing_specs.md): Uses, temporal versions, planning checks, books, and the registry.
