defmodule Lemma do
  @moduledoc """
  Load Lemma documents and evaluate rules against independent inputs.

      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"order.lemma" => "spec order\\ndata quantity: number\\nrule cost: quantity * 5"})
      {:ok, response} = Lemma.evaluate(engine, %{spec: "order"}, %{data: %{now: "2026-03-15", quantity: 3}})
      %{"number" => "15"} = response["results"]["cost"]

  Engine failures return `{:error, diagnostics}` with one map per problem.
  Results and diagnostics use string keys. Use `Lemma.Response.from_map/1`,
  `Lemma.Show.from_map/1` or `Lemma.EngineError.from_map/1` for typed access.
  """

  alias Lemma.Native

  @type engine :: reference()
  @type spec_name :: String.t()
  @type book :: String.t() | nil
  @type sources :: String.t() | %{String.t() => String.t()} | [{String.t(), String.t()}]

  @doc "Returns the engine version."
  @spec version() :: String.t()
  def version, do: Native.lemma_version()

  @doc "Creates an engine with the embedded standard library."
  @spec new() :: {:ok, engine()} | {:error, [map()]}
  def new, do: Native.lemma_new() |> Native.decode_error()

  @doc "Returns advisory recommendations for the loaded documents."
  @spec quality(engine()) :: {:ok, [map()]} | {:error, [map()]}
  def quality(engine), do: Native.lemma_quality(engine) |> Native.decode_json()

  @doc """
  Loads source text or labeled documents. A list of `{label, code}` pairs
  preserves caller order. A map processes labels in lexicographic order.
  """
  @spec load(engine(), sources()) :: :ok | {:error, [map()]}
  def load(engine, sources) when is_binary(sources) or is_map(sources) or is_list(sources),
    do: Native.lemma_load(engine, sources) |> Native.decode_error()

  @doc "Replaces the document identified by its source label."
  @spec update(engine(), String.t(), String.t()) :: :ok | {:error, [map()]}
  def update(engine, label, code) when is_binary(label) and is_binary(code),
    do: Native.lemma_update(engine, label, code) |> Native.decode_error()

  @doc "Removes the document and all the spec versions declared in it."
  @spec remove(engine(), String.t()) :: :ok | {:error, [map()]}
  def remove(engine, label) when is_binary(label),
    do: Native.lemma_remove(engine, label) |> Native.decode_error()

  @doc """
  Downloads a LemmaBase book. Pass the returned `"id"` and `"source"`
  to `load/2` to make its specs available.

  The transport receives the URL and headers and returns
  `{:ok, status, headers, body}` or `{:error, message}`.
  """
  @spec install(engine(), String.t(), (String.t(), [{String.t(), String.t()}] -> term())) ::
          {:ok, map()} | {:error, [map()]}
  def install(engine, book, transport \\ &Lemma.Transport.get/2)
      when is_binary(book) and is_function(transport, 2) do
    install_step(Native.lemma_install_start(engine, book), transport)
  end

  defp install_step({:fetch, url, headers, install}, transport) do
    response = transport.(url, headers)
    install_step(Native.lemma_install_respond(install, response), transport)
  end

  defp install_step({:finished, result}, _transport), do: Native.decode_json(result)

  @doc """
  Lists spec versions grouped by book.

  Each version's `"source"` contains the original document `"label"` and
  `"start"` and `"end"` positions. Lines and columns start at 1. Columns count
  Unicode scalar values. The end is just after the declaration's last token.

  The optional "declared" map records spellings that differ from lowercase keys.
  It can contain "name", "data", "rules" and "units". Units are grouped by measure.
  For example, `get_in(version, ["declared", "data", "annualincome"]) || "annualincome"`
  returns the spelling used in the declaration.
  """
  @spec specs(engine()) :: {:ok, [map()]} | {:error, [map()]}
  def specs(engine), do: Native.lemma_specs(engine) |> Native.decode_json()

  @doc "Returns the selected version's JSON Schema for inputs and its rule definitions."
  @spec show(engine(), book(), spec_name(), String.t() | nil) ::
          {:ok, map()} | {:error, [map()]}
  def show(engine, book, spec, effective \\ nil),
    do: Native.lemma_show(engine, book, spec, effective) |> Native.decode_json()

  @doc "Returns formatted source for a book or a selected spec version."
  @spec source(engine(), book(), spec_name() | nil, String.t() | nil) ::
          {:ok, String.t()} | {:error, [map()]}
  def source(engine, book, spec \\ nil, effective \\ nil),
    do: Native.lemma_source(engine, book, spec, effective) |> Native.decode_error()

  @doc """
  Evaluates a target such as `%{spec: "pricing", book: "sales", effective: "2026-01-01"}`.
  Only `:spec` is required in the target. Options include `:data`, `:rules`, `:explain` and `:explain_levels`.

  With `:explain_levels` an explanation stops after that number of levels of rules. A step with
  `"more"` has steps that are left out: put its `"path"` in `:rules` to explain it.

  Data needs `"now"`, the moment of the calculation. Use
  `DateTime.to_iso8601(DateTime.utc_now())` for the current moment.
  It accepts strings, booleans, integers, single-unit maps and lists.
  Use a string for a decimal. Omit an input or pass `nil` for missing data.
  Each result carries its own missing inputs and violations.
  """
  @spec evaluate(engine(), map(), map()) :: {:ok, map()} | {:error, [map()]}
  def evaluate(engine, target, options \\ %{}),
    do: Native.lemma_run(engine, target, options) |> Native.decode_json()

  @doc "Formats Lemma source without loading it."
  @spec format(String.t()) :: {:ok, String.t()} | {:error, [map()]}
  def format(code), do: Native.lemma_format(code) |> Native.decode_error()
end
