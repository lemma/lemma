defmodule Lemma.OpenAPI do
  @moduledoc """
  OpenAPI documents and version selection for the Lemma HTTP API.
  """

  @doc """
  Temporal version options for API docs (same boundaries as `lemma serve` / Scalar).

  Returns a list of maps with string keys `"title"` and `"slug"`. Slug `"now"` means the
  latest interface at request time; other slugs match `effective` strings for `generate_openapi/2`.
  """
  @spec temporal_api_sources(Lemma.engine()) :: {:ok, [map()]} | {:error, [map()]}
  def temporal_api_sources(engine) do
    Lemma.Native.lemma_temporal_api_sources(engine) |> Lemma.Native.decode_json()
  end

  @doc """
  Generates an OpenAPI 3.1 JSON document for the loaded specs (Lemma HTTP API shape).

  Options: `:explain` (boolean, default false), `:effective` (datetime string or nil for "now").
  """
  @spec generate_openapi(Lemma.engine(), keyword()) :: {:ok, map()} | {:error, [map()]}
  def generate_openapi(engine, opts \\ []) do
    explain = Keyword.get(opts, :explain, false)
    effective = Keyword.get(opts, :effective)

    Lemma.Native.lemma_generate_openapi(engine, explain, effective) |> Lemma.Native.decode_json()
  end
end
