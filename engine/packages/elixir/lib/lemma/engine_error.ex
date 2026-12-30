defmodule Lemma.EngineError do
  @moduledoc "A diagnostic from the engine. Source ranges use UTF-8 byte offsets."

  @type t :: %__MODULE__{
          code: String.t(),
          message: String.t(),
          source: map() | nil,
          label: String.t() | nil,
          help: String.t() | nil,
          related: [map()],
          suggestions: [map()],
          details: map() | nil
        }

  defstruct [:code, :message, :source, :label, :help, :related, :suggestions, :details]

  @spec from_map(map()) :: t()
  def from_map(map) do
    %__MODULE__{
      code: Map.fetch!(map, "code"),
      message: Map.fetch!(map, "message"),
      source: Map.fetch!(map, "source"),
      label: Map.fetch!(map, "label"),
      help: Map.fetch!(map, "help"),
      related: Map.fetch!(map, "related"),
      suggestions: Map.fetch!(map, "suggestions"),
      details: Map.get(map, "details")
    }
  end
end
