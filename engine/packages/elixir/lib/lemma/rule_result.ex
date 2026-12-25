defmodule Lemma.RuleResult do
  @moduledoc """
  One evaluated rule. `result` is display text and `value` is the tagged value,
  including exact rational components for numbers and ratios. A row index points
  into `Lemma.Response.rows`. A violation carries its source and requirement.

  `required` lists the data without which the rule never has a value, whatever
  else is supplied, and is `nil` when no data gives it a value. `open` lists the
  data without a value that can still give it one. `open_options` holds the
  choices for that data.

  `measure` and `ratio` hold the value of an amount or a ratio in each of its
  units. `preferred_unit` is the unit that the spec asks for; `result` has another
  unit when this one has no size.
  """

  @type t :: %__MODULE__{
          vetoed: boolean(),
          result: String.t() | nil,
          violations: [map()],
          required: [String.t()] | nil,
          open: [String.t()],
          value: map() | nil,
          rule_type: String.t() | nil,
          preferred_unit: String.t() | nil,
          measure: %{optional(String.t()) => map()} | nil,
          ratio: %{optional(String.t()) => map()} | nil,
          number: String.t() | nil,
          boolean: boolean() | nil,
          text: String.t() | nil,
          date: String.t() | nil,
          time: String.t() | nil,
          spec: map() | nil,
          row: map() | nil,
          list: [map()] | nil,
          open_options: %{optional(String.t()) => [String.t() | boolean()]} | nil,
          explanation: map() | nil
        }
  @enforce_keys [:vetoed, :result, :violations, :required, :open]
  defstruct [
    :vetoed,
    :result,
    :violations,
    :required,
    :open,
    :value,
    :rule_type,
    :preferred_unit,
    :measure,
    :ratio,
    :number,
    :boolean,
    :text,
    :date,
    :time,
    :spec,
    :row,
    :list,
    :open_options,
    :explanation
  ]

  @spec from_map(map()) :: t()
  def from_map(map) when is_map(map) do
    %__MODULE__{
      vetoed: Map.fetch!(map, "vetoed"),
      result: Map.fetch!(map, "result"),
      violations: Map.fetch!(map, "violations"),
      required: Map.fetch!(map, "required"),
      open: Map.fetch!(map, "open"),
      value: Map.get(map, "value"),
      rule_type: Map.get(map, "rule_type"),
      preferred_unit: Map.get(map, "preferred_unit"),
      measure: Map.get(map, "measure"),
      ratio: Map.get(map, "ratio"),
      number: Map.get(map, "number"),
      boolean: Map.get(map, "boolean"),
      text: Map.get(map, "text"),
      date: Map.get(map, "date"),
      time: Map.get(map, "time"),
      spec: Map.get(map, "spec"),
      row: Map.get(map, "row"),
      list: Map.get(map, "list"),
      open_options: Map.get(map, "open_options"),
      explanation: Map.get(map, "explanation")
    }
  end
end
