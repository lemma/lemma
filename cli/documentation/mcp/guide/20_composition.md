**Organization: spec → rule**

A book is one namespace. Files in it are loaded together. `uses other_spec` finds `other_spec` whichever file declared it.

Use `uses global purchasing: rates` to share `purchasing.rate` across consumers in one book. A different global alias has independent inputs. Use `uses rates` for a local instance. A `-> with` binding applies only to its branch.

A file does not isolate specs. Two specs in one file and the same two specs in two files are the same program. Split a spec into its own file when it is its own document.

Spec names are unique in the book.

`evaluate` takes a spec name. There is no evaluate-a-file operation. `source` reads text.

Skip `book` unless a second namespace is required.

Structure: **spec → rule**.

**Spec** = namespace for `data` and `rules`. **Rule** = named computed value. Reference rules by name; engine resolves if name is data or rule.
Hierarchical names: `spec employee/contract`. Effective date for temporal changes: `spec pricing 2026-01-01`.
Commentary placement: see **Syntax**.

**Example: multi-spec composition (same book)**

The two specs may live in one file or in two.

```lemma
spec base_config

data tax_rate:          21%
data standard_discount: 5%
data price: measure
  -> unit eur: 1.00

rule tax_amount:
  price * tax_rate

rule price_with_tax:
  price + tax_amount

rule discount_amount:
  price * standard_discount

rule discounted_price:
  price - discount_amount

rule final_price:
  discounted_price * (100% + tax_rate)


spec line_item

uses pricing: base_config
  -> with price: 10 eur

data qty: number
  -> minimum 0
  -> suggest 10

rule line_total:
  pricing.final_price * qty

rule has_discount:
  pricing.standard_discount > 0%
```

- `uses alias: target_spec`: imports that spec from the book, whichever file declared it.
- Reference properties: `alias.field` or `alias.rule_name`.
- Imported types need the alias: `data country: iso.code`, not bare `code`. A bare name that an import declares is a planning error naming the qualified form(s). Prefer `units.mass` / `units.duration` after `uses lemma units` (see **Units**).
- Under `uses`, `  -> with path: value` sets imported data (path relative to imported spec). Several pairs on one line are comma-separated (`-> with qty: 3, sku: "latte"`). Do not use `data alias.field`. Standalone `with alias.field: …` is a parse error; nest under `uses`. Local slots use `data`.
- A rule may return a `uses` alias (`rule chosen: basic unless flag then higher`). Dot on that rule reads the chosen instance (`chosen.rate`). The branches may return instances of different specs or versions; a property that is read must exist in each of them, with compatible data types. Do not add, compare, or `with` a spec instance. `is veto` inspects the instance itself without reading its properties. The result JSON includes `spec` (name, effective, instance path, `data` evaluation-data texts, `rules`). Feeding `data` back into that spec at the same effective instant reproduces the rules. A bare alias reads the whole imported spec for unpinned drift checks.

**LemmaBase: shared books**

Books on [LemmaBase.com](https://lemmabase.com) imported with `@` book qualifiers. Search: [lemmabase.com/search?q=](https://lemmabase.com/search?q=) (e.g. `?q=finance`).

```lemma
spec invoicing

uses lemma units

uses iso: @iso/countries alpha2 2026-01-01

data price: measure
  -> unit eur: 1

data country: iso.code

rule tariff:
  0 eur
  unless country is "NL" then price * 5%

rule total:
  price + tariff
```

Forms:
- `uses @user/book spec_name`: import LemmaBase spec (alias = spec name)
- `uses alias: @user/book spec_name`: import with alias (`iso.field`)
- `uses @user/book spec_name 2026-01-01`: pin effective date

Reference imported properties: `iso.code`. Detail: [LemmaBase](https://lemma.run/reference/registry).

`book` blocks are a second namespace (e.g., `book accounting`). Skip `book` unless a second namespace is required. Details: [Composing specs](https://lemma.run/learn/composing_specs).
