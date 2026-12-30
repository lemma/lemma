# Lemma for Elixir

Evaluate [Lemma](https://github.com/lemma/lemma) specifications in the BEAM with the native Lemma engine.

## Installation

Use Elixir 1.14 or newer and add the package to your Mix dependencies.

```elixir
{:lemma_engine, "~> 0.12.0"}
```

The package downloads a precompiled NIF for macOS, GNU/Linux or Windows on x86-64 or ARM64.

## Evaluate a rule

```elixir
{:ok, engine} = Lemma.new()

pricing = """
spec pricing
data quantity: number
data price: 10
rule total: quantity * price
"""

:ok = Lemma.load(engine, %{"pricing.lemma" => pricing})

{:ok, response} =
  Lemma.evaluate(engine, %{spec: "pricing"}, %{
    rules: ["total"],
    data: %{now: "2026-03-15T12:00:00Z", quantity: 25},
    explain: true
  })

%{"number" => "250", "violations" => [], "open" => []} =
  response["results"]["total"]

total = Lemma.Response.from_map(response).results["total"]
%{"type" => "number", "value" => %{"numerator" => "250", "denominator" => "1"}} = total.value
%{"name" => "total", "graph" => graph} = total.explanation
```

Each evaluation receives independent inputs. `now` is required: the moment of the calculation. Use strings for decimals, integers for whole numbers, booleans for flags, single-unit maps such as `%{"eur" => "84.50"}` for amounts, and lists for repeated values or rows. A field set to `nil` is omitted. Floats and `nil` list items produce request errors.

A target can include `:book` and `:effective` to select a version. Omitting `:rules` evaluates all rules. An empty list or a blank rule name gives an `invalid_argument` diagnostic. For `unknown_rule` and `unknown_input`, check `details.path` and the optional `details.suggestion`. The result map uses string keys. Each rule has display text in `"result"`, a tagged `"value"` when available, and separate lists of violations and missing inputs. A row reference's zero-based `"index"` selects an entry in the response's `"rows"` array.

```elixir
{:ok, incomplete} = Lemma.evaluate(engine, %{spec: "pricing"}, %{data: %{now: "2026-03-15"}})
["quantity"] = incomplete["results"]["total"]["open"]

{:error, [%{"code" => "invalid_argument", "details" => %{"path" => "quantity"}}]} =
  Lemma.evaluate(engine, %{spec: "pricing"}, %{data: %{now: "2026-03-15", quantity: 1.5}})
```

Use `Lemma.EngineError.from_map/1` for typed diagnostics. Engine failures return `{:error, diagnostics}`. The list contains one map per problem. Match on `code` and read the fields associated with that code from `details`.

## Documents and interfaces

`Lemma.load/2` accepts a source string, a list of `{label, source}` pairs in caller order, or a map processed by label in lexicographic order. Use labels when you intend to update or remove a document. Each engine has an independent workspace and includes the embedded `lemma units` spec. A repeated label gives `duplicate_document` with the label in `details.path`.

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

Each version in `group["specs"]` has a `"source"` map. Its `"label"` is the full label passed to `Lemma.load/2`. For an unlabelled string the engine supplies a label such as `source-1.lemma`. The `"start"` and `"end"` maps hold one-based `"line"` and `"column"` positions. Columns count Unicode scalar values. The range includes the entire declaration, from `spec` through the last token, with an exclusive end.

Download a book from LemmaBase with `Lemma.install/2`. Load the returned document explicitly to make it available to your specs. For a custom HTTP transport, pass a function accepting the URL and request headers to `Lemma.install/3`.

```elixir
{:ok, %{"id" => id, "source" => code}} = Lemma.install(engine, "@iso/countries")
:ok = Lemma.load(engine, %{id => code})
```

`Lemma.Mcp` exposes the read-only MCP tools and resources. `Lemma.OpenAPI` generates an OpenAPI document and lists available version boundaries.

## Development

From the repository root, run the Elixir checks inside the development shell.

```bash
nix develop -c bash -c 'cd engine/packages/elixir && mix precommit'
```

The checkout builds the NIF from source when no release checksum file is present.

## License

Apache-2.0
