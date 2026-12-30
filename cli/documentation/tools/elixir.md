---
nav_title: Elixir
nav_order: 20
---

# Elixir

The `lemma_engine` package runs Lemma in the BEAM using a native extension. Use Elixir 1.14 or newer. The package provides precompiled binaries for macOS, GNU/Linux and Windows on x86-64 and ARM64.

Add the dependency to `mix.exs`.

```elixir
{:lemma_engine, "~> 0.12.0"}
```

## Load and evaluate

```elixir
{:ok, engine} = Lemma.new()
pricing = """
spec pricing
data quantity: number
data price: 10
rule total: quantity * price
"""

:ok = Lemma.load(engine, %{"pricing.lemma" => pricing})

{:ok, raw} =
  Lemma.evaluate(engine, %{spec: "pricing"}, %{
    rules: ["total"],
    data: %{now: "2026-03-15T12:00:00Z", quantity: 25},
    explain: true
  })

total = Lemma.Response.from_map(raw).results["total"]
"250" = total.number
%{"name" => "total", "graph" => graph} = total.explanation
```

The target requires a spec name. Add `book: "sales"` for a named book and `effective: "2026-03-01"` to select a version by date. Omitting `:rules` evaluates all rules. An empty list or a blank rule name gives an `invalid_argument` diagnostic. For `unknown_rule` and `unknown_input`, check `details.path` and the optional `details.suggestion`. Each evaluation takes independent inputs. `now` is required: the moment of the calculation. Use `DateTime.to_iso8601(DateTime.utc_now())` for the current moment.

Use integers, decimal strings, booleans and single-unit maps such as `%{"eur" => "12.50"}`. Lists accept values or maps for individual rows. Use `"items.2.price"` to address the second row's price. An omitted or `nil` field supplies no value. A float, a `nil` list item or an attempt to override a field sealed by `with` produces a request error.

## Read the result

Results have string keys. For a numeric rule, `"number"` is a decimal string. The tagged `"value"` preserves the exact rational as a sign and two integer strings. A row reference's `"index"` points to a zero-based entry in `raw["rows"]`. Explanations include the operation and earlier steps each calculation read. Add `explain_levels: 1` to stop after one level of rules. A step with `"more" => true` has steps that are left out: evaluate again with the same data and `now`, and its `"path"` in `:rules`, to explain it.

Missing inputs and violations are part of the evaluation result.

```elixir
{:ok, response} = Lemma.evaluate(engine, %{spec: "pricing"}, %{data: %{now: "2026-03-15"}})
["quantity"] = response["results"]["total"]["open"]
[%{"requirement" => "Present", "path" => "quantity"}] =
  response["results"]["total"]["violations"]
```

For `Lemma.Mcp` calls, match `{:error, :diagnostics, diagnostics}`. Each item in the list is a map with string keys.

Engine failures return `{:error, diagnostics}`. The list contains one map per problem. Use `Lemma.EngineError.from_map/1` for typed access to `code`, `message`, `source` and code-specific `details`.

## Manage documents

`Lemma.load/2` accepts inline text, a list of `{label, text}` pairs in caller order or a map in lexicographic label order. Each label identifies one document, including all its spec versions. If a batch fails, the engine keeps its original documents. A repeated label gives `duplicate_document` with the label in `details.path`.

```elixir
{:ok, groups} = Lemma.specs(engine)
{:ok, schema} = Lemma.show(engine, nil, "pricing")
["quantity", "now"] = Lemma.Show.from_map(schema).required
{:ok, source} = Lemma.source(engine, nil, "pricing")
{:ok, formatted} = Lemma.format(source)
{:ok, recommendations} = Lemma.quality(engine)
:ok = Lemma.update(engine, "pricing.lemma", formatted)
:ok = Lemma.remove(engine, "pricing.lemma")
```

`Lemma.specs/1` groups versions by book and includes the embedded `lemma units` spec. `Lemma.show/4` returns the input schema, the selected version's time window and its rule definitions. `Lemma.Show.from_map/1` exposes the properties, row schemas and rules as typed structs.

## Install from LemmaBase

Fetch a dependency and load it using its book ID. To supply a custom transport, pass a function accepting the URL and headers to `Lemma.install/3`.

```elixir
{:ok, %{"id" => id, "source" => code}} = Lemma.install(engine, "@iso/countries")
:ok = Lemma.load(engine, [{id, code}])
```

## MCP and OpenAPI

`Lemma.Mcp` exposes the read-only tools `evaluate`, `specs`, `show`, `source`, `check`, `guide` and the resource catalog. Evaluation returns a formatted explanation. Specs, show and check return JSON text by default. Pass `%{"text" => true}` for the CLI view.

`Lemma.OpenAPI.generate_openapi/2` generates an OpenAPI document for the loaded workspace. Select a version with `:effective` and include explanations with `explain: true`. Use `Lemma.OpenAPI.temporal_api_sources/1` to list version boundaries.
