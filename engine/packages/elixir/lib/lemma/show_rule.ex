defmodule Lemma.ShowRule do
  @moduledoc """
  Rule definition with its input path, expression branches and rule dependencies.
  """

  @type t :: %__MODULE__{
          type: map(),
          path: [String.t()],
          branches: [map()],
          depends_on_rules: [String.t()]
        }
  @enforce_keys [:type, :path, :branches, :depends_on_rules]
  defstruct [:type, :path, :branches, :depends_on_rules]

  @spec from_map(map()) :: t()
  def from_map(map) when is_map(map) do
    %__MODULE__{
      type: Map.fetch!(map, "type"),
      path: Map.fetch!(map, "path"),
      branches: Map.fetch!(map, "branches"),
      depends_on_rules: Map.fetch!(map, "depends_on_rules")
    }
  end
end
