defmodule Lemma.ShowData do
  @moduledoc """
  A spec or row input. `path` lists the aliases traversed to reach it.
  `default` holds literal values, `value` holds rows with references, and
  `examples` lists suggested inputs. The raw property is available as `schema`.
  """

  alias Lemma.PathSegment

  @type t :: %__MODULE__{
          type: map(),
          path: [PathSegment.t()],
          value: map() | nil,
          default: term(),
          examples: [term()] | nil,
          needed_by_rules: [String.t()] | nil,
          schema: map()
        }

  @enforce_keys [:type, :path, :schema]
  defstruct [:type, :path, :value, :default, :examples, :needed_by_rules, :schema]

  @spec from_map(map()) :: t()
  def from_map(map) when is_map(map) do
    %__MODULE__{
      type: Map.fetch!(map, "x-lemma-type"),
      path: map |> Map.fetch!("x-lemma-path") |> Enum.map(&PathSegment.from_map/1),
      value: Map.get(map, "x-lemma-value"),
      default: Map.get(map, "default"),
      examples: Map.get(map, "examples"),
      needed_by_rules: Map.get(map, "x-lemma-needed-by-rules"),
      schema: map
    }
  end
end
