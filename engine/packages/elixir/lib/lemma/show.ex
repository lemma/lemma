defmodule Lemma.Show do
  @moduledoc """
  Projects a spec's input schema, version window and rule definitions.
  `schema` retains the full JSON Schema returned by `Lemma.show/4`.
  """

  alias Lemma.{ShowData, ShowRow, ShowRule}

  @type t :: %__MODULE__{
          spec: String.t(),
          effective_from: String.t() | nil,
          effective_to: String.t() | nil,
          data: %{optional(String.t()) => ShowData.t()},
          required: [String.t()],
          rows: %{optional(String.t()) => ShowRow.t()},
          rules: %{optional(String.t()) => ShowRule.t()},
          schema: map()
        }

  @enforce_keys [:spec, :effective_from, :effective_to, :data, :required, :rows, :rules, :schema]
  defstruct @enforce_keys

  @spec from_map(map()) :: t()
  def from_map(map) when is_map(map) do
    %__MODULE__{
      spec: Map.fetch!(map, "title"),
      effective_from: Map.fetch!(map, "x-lemma-effective-from"),
      effective_to: Map.get(map, "x-lemma-effective-to"),
      data: project(map, "properties", &ShowData.from_map/1),
      required: Map.fetch!(map, "required"),
      rows: project(map, "$defs", &ShowRow.from_map/1),
      rules: project(map, "x-lemma-rules", &ShowRule.from_map/1),
      schema: map
    }
  end

  defp project(map, field, convert) do
    Map.new(Map.fetch!(map, field), fn {name, entry} -> {name, convert.(entry)} end)
  end
end
