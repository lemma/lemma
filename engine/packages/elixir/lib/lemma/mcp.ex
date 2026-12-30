defmodule Lemma.Mcp do
  @moduledoc """
  Pure Lemma MCP tools: engine + JSON args in, catalog or tool result text out.

  Read tools mirror the engine catalog: `evaluate`, `specs`, `show`, `source`,
  `check`, `guide`. Admin/write tools stay in the CLI MCP server only.

  `evaluate/2` always includes explanations and returns formatted ASCII trees
  (plus a Missing data block when inputs are unbound). Args match SDK `evaluate`:
    `spec`, optional `book`, `rules`, `data` (object), `effective`.
  Do not pass `explain`. User phrasing "ask Lemma" means `evaluate`.
  """

  @type engine :: Lemma.engine()
  @type args :: map()

  @spec list_tools() :: {:ok, [map()]} | {:error, term()}
  def list_tools do
    case Lemma.Native.mcp_list_tools() do
      {:ok, binary} -> {:ok, Jason.decode!(binary)}
      err -> err
    end
  end

  @spec list_resources() :: {:ok, [map()]} | {:error, term()}
  def list_resources do
    case Lemma.Native.mcp_list_resources() do
      {:ok, binary} -> {:ok, Jason.decode!(binary)}
      err -> err
    end
  end

  @spec read_resource(String.t()) :: {:ok, String.t()} | {:error, :unknown_uri, String.t()}
  def read_resource(uri) when is_binary(uri) do
    Lemma.Native.mcp_read_resource(uri)
  end

  @type tool_result ::
          {:ok, String.t()}
          | {:error, :invalid_arguments, String.t()}
          | {:error, :diagnostics, [map()]}

  defp decode_result({:error, :diagnostics, json}),
    do: {:error, :diagnostics, Jason.decode!(json)}

  defp decode_result(result), do: result

  @spec evaluate(engine(), args()) :: tool_result()
  def evaluate(engine, args) when is_map(args) do
    decode_result(Lemma.Native.mcp_evaluate(engine, Jason.encode!(args)))
  end

  @spec specs(engine(), args()) :: tool_result()
  def specs(engine, args) when is_map(args) do
    decode_result(Lemma.Native.mcp_specs(engine, Jason.encode!(args)))
  end

  @spec show(engine(), args()) :: tool_result()
  def show(engine, args) when is_map(args) do
    decode_result(Lemma.Native.mcp_show(engine, Jason.encode!(args)))
  end

  @spec source(engine(), args()) :: tool_result()
  def source(engine, args) when is_map(args) do
    decode_result(Lemma.Native.mcp_source(engine, Jason.encode!(args)))
  end

  @spec check(args()) :: tool_result()
  def check(args) when is_map(args) do
    decode_result(Lemma.Native.mcp_check(Jason.encode!(args)))
  end

  @spec guide(args()) :: tool_result()
  def guide(args) when is_map(args) do
    decode_result(Lemma.Native.mcp_guide(Jason.encode!(args)))
  end
end
