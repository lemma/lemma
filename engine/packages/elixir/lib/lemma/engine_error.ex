defmodule Lemma.EngineError do
  @moduledoc """
  A diagnostic returned by the compiler, registry or evaluator. Source locations
  retain string keys and may identify a parser location or a byte span.
  """

  @type t :: %__MODULE__{
          kind: String.t(),
          message: String.t(),
          suggestion: String.t() | nil,
          repository: String.t() | nil,
          path: String.t() | nil,
          spec: String.t() | nil,
          registry_kind: String.t() | nil,
          request_kind: String.t() | nil,
          limit_name: String.t() | nil,
          limit_value: String.t() | nil,
          actual_value: String.t() | nil,
          index: non_neg_integer() | nil,
          source: map() | nil,
          first: map() | nil,
          sources: [map()] | nil,
          rules: [String.t()] | nil,
          data: [String.t()] | nil,
          errors: [map()] | nil
        }
  @enforce_keys [:kind, :message]
  defstruct [
    :kind,
    :message,
    :suggestion,
    :repository,
    :path,
    :spec,
    :registry_kind,
    :request_kind,
    :limit_name,
    :limit_value,
    :actual_value,
    :index,
    :source,
    :first,
    :sources,
    :rules,
    :data,
    :errors
  ]

  @spec from_map(map()) :: t()
  def from_map(map) when is_map(map) do
    %__MODULE__{
      kind: Map.fetch!(map, "kind"),
      message: Map.fetch!(map, "message"),
      suggestion: Map.get(map, "suggestion"),
      repository: Map.get(map, "repository"),
      path: Map.get(map, "path"),
      spec: Map.get(map, "spec"),
      registry_kind: Map.get(map, "registry_kind"),
      request_kind: Map.get(map, "request_kind"),
      limit_name: Map.get(map, "limit_name"),
      limit_value: Map.get(map, "limit_value"),
      actual_value: Map.get(map, "actual_value"),
      index: Map.get(map, "index"),
      source: Map.get(map, "source"),
      first: Map.get(map, "first"),
      sources: Map.get(map, "sources"),
      rules: Map.get(map, "rules"),
      data: Map.get(map, "data"),
      errors: Map.get(map, "errors")
    }
  end
end
