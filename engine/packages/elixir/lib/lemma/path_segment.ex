defmodule Lemma.PathSegment do
  @moduledoc """
  An input path through a local alias (`uses`) to a target spec.
  """

  @type t :: %__MODULE__{
          uses: String.t(),
          spec: String.t()
        }
  @enforce_keys [:uses, :spec]
  defstruct [:uses, :spec]

  @spec from_map(map()) :: t()
  def from_map(map) when is_map(map) do
    %__MODULE__{
      uses: Map.fetch!(map, "uses"),
      spec: Map.fetch!(map, "spec")
    }
  end
end
