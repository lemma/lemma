defmodule LemmaTest do
  use ExUnit.Case, async: true

  @simple_spec """
  spec pricing
  data quantity: number
  data price: 10
  rule total: quantity * price
  rule discount: 0
    unless quantity >= 10 then 5
    unless quantity >= 50 then 15
  """

  @embedded_book "lemma"

  defp embedded_stdlib_group?(group) do
    group["book"] == @embedded_book
  end

  defp workspace_groups(groups) do
    Enum.reject(groups, &embedded_stdlib_group?/1)
  end

  defp embedded_stdlib_group(groups) do
    Enum.find(groups, &embedded_stdlib_group?/1)
  end

  defp spec_count(groups) do
    groups |> Enum.map(fn g -> length(g["specs"]) end) |> Enum.sum()
  end

  defp workspace_spec_count(groups) do
    groups |> workspace_groups() |> spec_count()
  end

  describe "version/0" do
    test "native version matches the package" do
      assert Lemma.version() == Mix.Project.config()[:version]
    end
  end

  describe "new/0" do
    test "creates an engine with an empty workspace" do
      assert {:ok, engine} = Lemma.new()
      assert is_reference(engine)

      assert {:ok, [%{"specs" => []}, %{"book" => "lemma", "specs" => [%{"name" => "units"}]}]} =
               Lemma.specs(engine)
    end
  end

  describe "quality/1" do
    test "clean spec has no recommendations" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, """
        spec pricing 2026-01-01
        \"\"\"
        Bulk pricing.
        \"\"\"

        data qty: number
          -> minimum 0
          -> maximum 1000000
          -> help "Order quantity."

        rule total: qty
        """)

      assert {:ok, []} = Lemma.quality(engine)
    end

    test "reports missing help with effective_from and source" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, """
        spec pricing 2026-01-01
        \"\"\"
        Bulk.
        \"\"\"

        data qty: number
        rule total: qty
        """)

      assert {:ok, recs} = Lemma.quality(engine)
      assert [help, bounds] = recs

      assert help["message"] ==
               "`qty` has no `-> help`. Consider adding a message to help users understand this data."

      assert help["spec"] == "pricing"
      assert help["effective_from"] == "2026-01-01"

      assert help["source"] == %{
               "attribute" => "source-1.lemma",
               "line" => 6,
               "column" => 1,
               "length" => 16
             }

      assert bounds["source"] == help["source"]
    end
  end

  describe "update/3" do
    test "updates by label, pruning siblings and keeping the last valid document on error" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, %{"pricing.lemma" => @simple_spec <> "\nspec fee\nrule amount: 5\n"})

      :ok =
        Lemma.update(engine, "pricing.lemma", """
        spec pricing
        data quantity: 1
        rule total: quantity * 20
        """)

      assert {:error, [%{"code" => "parsing"}]} =
               Lemma.update(engine, "pricing.lemma", "spec invalid\ndata x: [bogus]")

      assert {:ok, response} =
               Lemma.evaluate(engine, %{spec: "pricing"}, %{data: %{"now" => "2026-03-15"}})

      assert response["results"]["total"]["number"] == "20"

      assert {:error, [%{"code" => "unknown_spec", "details" => %{"spec" => "fee"}}]} =
               Lemma.show(engine, nil, "fee")
    end

    test "creates a new document and rejects a duplicate load" do
      {:ok, engine} = Lemma.new()
      assert :ok = Lemma.update(engine, "pricing.lemma", @simple_spec)

      assert {:error,
              [
                %{
                  "code" => "duplicate_document",
                  "details" => %{"path" => "pricing.lemma"},
                  "source" => nil,
                  "message" => "Duplicate document label 'pricing.lemma'."
                }
              ]} =
               Lemma.load(engine, %{"pricing.lemma" => "spec unrelated\nrule cost: 1"})

      assert {:ok, groups} = Lemma.specs(engine)

      assert workspace_groups(groups) == [
               %{
                 "specs" => [
                   %{"name" => "pricing", "source" => source("pricing.lemma", 1, 1, 7, 32)}
                 ]
               }
             ]
    end
  end

  describe "representation limits" do
    for {kind, limit} <- [{"spec", 256}, {"data", 256}, {"rule", 256}] do
      test "#{kind} names accept #{limit} characters and reject #{limit + 1}" do
        kind = unquote(kind)
        limit = unquote(limit)

        code = fn count ->
          name = String.duplicate("a", count)

          case kind do
            "spec" -> "spec #{name}\nrule rate: 1"
            "data" -> "spec rate\ndata #{name}: number"
            "rule" -> "spec rate\nrule #{name}: 1"
          end
        end

        {:ok, engine} = Lemma.new()
        assert :ok = Lemma.load(engine, %{"rate.lemma" => code.(limit)})
        assert {:error, [error]} = Lemma.load(engine, %{"large.lemma" => code.(limit + 1)})
        typed = Lemma.EngineError.from_map(error)
        assert typed.code == "resource_limit"
        assert typed.details["limit_name"] == "max_#{kind}_name_length"
        assert typed.details["limit_value"] == "#{limit} characters"
        assert typed.details["actual_value"] == "#{limit + 1} characters"
        assert typed.source["file"] == "large.lemma"
        assert typed.help == "Shorten the #{kind} name to at most #{limit} characters"
      end
    end

    test "text literals have no length limit" do
      {:ok, engine} = Lemma.new()
      title = String.duplicate("a", 1025)
      assert :ok = Lemma.load(engine, "spec label\nrule title: \"#{title}\"")

      assert {:ok, response} =
               Lemma.evaluate(engine, %{spec: "label"}, %{data: %{"now" => "2026-03-15"}})

      assert response["results"]["title"]["text"] == title
    end

    test "evaluates a wide unless across independent inputs" do
      arm_count = 40

      data =
        Enum.map_join(0..(arm_count - 1), "\n", fn i -> "data d#{i}: boolean" end)

      arms =
        Enum.map_join(0..(arm_count - 1), "\n", fn i -> "  unless d#{i} then #{i}" end)

      blowup = """
      spec blowup
      #{data}
      rule r: 0
      #{arms}
      """

      {:ok, engine} = Lemma.new()
      assert :ok = Lemma.load(engine, %{"blowup.lemma" => blowup})

      inputs =
        Map.new(0..(arm_count - 1), fn i -> {"d#{i}", i == 39} end)
        |> Map.put("now", "2026-03-15")

      assert {:ok, response} = Lemma.evaluate(engine, %{spec: "blowup"}, %{data: inputs})
      assert response["results"]["r"]["number"] == "39"
    end
  end

  describe "load/2 binary" do
    test "loads inline volatile source" do
      {:ok, engine} = Lemma.new()
      assert :ok = Lemma.load(engine, @simple_spec)
    end

    test "returns errors for invalid inline source" do
      {:ok, engine} = Lemma.new()
      assert {:error, errors} = Lemma.load(engine, "spec bad\ndata x: [bogus]")
      assert [error] = errors

      assert %Lemma.EngineError{
               code: "parsing",
               message: "Unexpected character '['",
               source: %{"file" => "source-1.lemma", "start" => 17, "end" => 18}
             } = Lemma.EngineError.from_map(error)
    end
  end

  describe "load/2 labeled" do
    test "loads a labeled spec from a map" do
      {:ok, engine} = Lemma.new()
      assert :ok = Lemma.load(engine, %{"pricing.lemma" => @simple_spec})
    end

    test "loads from a list of label-code tuples" do
      {:ok, engine} = Lemma.new()

      assert :ok =
               Lemma.load(engine, [
                 {"pricing.lemma", @simple_spec}
               ])
    end

    test "the literal label volatile identifies a removable document" do
      {:ok, engine} = Lemma.new()

      assert :ok =
               Lemma.load(engine, %{
                 "volatile" => "spec inline_test\ndata x: 1\nrule y: x + 1"
               })

      assert {:ok, [%{"source" => %{"attribute" => "volatile"}}]} = Lemma.quality(engine)
      assert :ok = Lemma.remove(engine, "volatile")
    end

    test "rejects empty source label" do
      {:ok, engine} = Lemma.new()

      assert {:error, errors} =
               Lemma.load(engine, %{
                 "" => "spec inline_test\ndata x: 1\nrule y: x + 1"
               })

      assert hd(errors)["code"] == "invalid_argument"
    end

    test "specs preserve declaration spellings alongside lookup keys" do
      {:ok, engine} = Lemma.new()
      assert :ok = Lemma.load(engine, "spec Meter\ndata Energy: measure -> unit kWh: 1")
      assert {:ok, groups} = Lemma.specs(engine)
      [%{"specs" => [%{"name" => "meter", "declared" => declared}]}] = workspace_groups(groups)

      assert declared == %{
               "name" => "Meter",
               "data" => %{"energy" => "Energy"},
               "units" => %{"energy" => %{"kwh" => "kWh"}}
             }
    end

    test "inline labels skip names already in use and edits preserve document order" do
      {:ok, engine} = Lemma.new()
      assert :ok = Lemma.load(engine, %{"source-2.lemma" => "spec zebra\nrule amount: 1"})
      assert :ok = Lemma.load(engine, "spec alpha\nrule amount: 2")
      assert :ok = Lemma.update(engine, "source-2.lemma", "spec zebra\nrule amount: 3")
      assert {:ok, groups} = Lemma.specs(engine)

      assert workspace_groups(groups) == [
               %{
                 "specs" => [
                   %{"name" => "zebra", "source" => source("source-2.lemma", 1, 1, 2, 15)},
                   %{"name" => "alpha", "source" => source("source-3.lemma", 1, 1, 2, 15)}
                 ]
               }
             ]

      assert :ok = Lemma.remove(engine, "source-2.lemma")

      assert {:ok, response} =
               Lemma.evaluate(engine, %{spec: "alpha"}, %{data: %{"now" => "2026-03-15"}})

      assert response["results"]["amount"]["number"] == "2"
      assert :ok = Lemma.remove(engine, "source-3.lemma")
    end

    test "a repeated label rejects the entire batch and leaves its label available" do
      {:ok, engine} = Lemma.new()

      assert {:error,
              [
                %{
                  "code" => "duplicate_document",
                  "details" => %{"path" => "prices.lemma"},
                  "source" => nil,
                  "message" => "Duplicate document label 'prices.lemma'."
                }
              ]} =
               Lemma.load(engine, [
                 {"prices.lemma", @simple_spec},
                 {"prices.lemma", "spec tariff\nrule rate: 1"}
               ])

      assert {:ok, groups} = Lemma.specs(engine)
      assert workspace_spec_count(groups) == 0
      assert :ok = Lemma.load(engine, %{"prices.lemma" => @simple_spec})
    end

    test "list of tuples preserves caller order in specs/1" do
      {:ok, engine} = Lemma.new()

      assert :ok =
               Lemma.load(engine, [
                 {"zebra.lemma", "spec zebra\ndata n: 1\nrule r: n"},
                 {"alpha.lemma", "spec alpha\ndata n: 1\nrule r: n"},
                 {"mike.lemma", "spec mike\ndata n: 1\nrule r: n"}
               ])

      assert {:ok, groups} = Lemma.specs(engine)
      [workspace] = workspace_groups(groups)
      names = Enum.map(workspace["specs"], & &1["name"])
      assert names == ["zebra", "alpha", "mike"]
    end

    test "list of tuples preserves caller order in parse errors" do
      {:ok, engine} = Lemma.new()

      assert {:error, errors} =
               Lemma.load(engine, [
                 {"zebra.lemma", "this is not lemma"},
                 {"yankee.lemma", "spec ok\nrule r: 1\n"},
                 {"xray.lemma", "also not lemma"}
               ])

      attrs =
        errors
        |> Enum.map(fn err -> get_in(err, ["source", "file"]) end)

      assert attrs == ["zebra.lemma", "xray.lemma"]
    end

    test "map load orders sources lexicographically by label in specs/1" do
      {:ok, engine} = Lemma.new()

      # Literal key order is non-alphabetical; contract is lexicographic labels.
      assert :ok =
               Lemma.load(engine, %{
                 "zebra.lemma" => "spec zebra\ndata n: 1\nrule r: n",
                 "alpha.lemma" => "spec alpha\ndata n: 1\nrule r: n",
                 "mike.lemma" => "spec mike\ndata n: 1\nrule r: n"
               })

      assert {:ok, groups} = Lemma.specs(engine)
      [workspace] = workspace_groups(groups)
      names = Enum.map(workspace["specs"], & &1["name"])
      assert names == ["alpha", "mike", "zebra"]
    end

    test "map load orders parse errors lexicographically by label" do
      {:ok, engine} = Lemma.new()

      assert {:error, errors} =
               Lemma.load(engine, %{
                 "zebra.lemma" => "this is not lemma",
                 "yankee.lemma" => "spec ok\nrule r: 1\n",
                 "xray.lemma" => "also not lemma"
               })

      attrs =
        errors
        |> Enum.map(fn err -> get_in(err, ["source", "file"]) end)

      assert attrs == ["xray.lemma", "zebra.lemma"]
    end
  end

  defp source(label, line, column, last_line, last_column) do
    %{
      "label" => label,
      "start" => %{"line" => line, "column" => column},
      "end" => %{"line" => last_line, "column" => last_column}
    }
  end

  describe "specs/1" do
    test "reports the original range per edition across edits to a book" do
      {:ok, engine} = Lemma.new()
      label = "eu/tax/rates.lemma"
      archive = "archive/rates.lemma"

      assert :ok =
               Lemma.load(engine, [
                 {label,
                  "book tax\n  spec rate 2026\nrule title: \"é🚚\"\n\nspec cost\nrule amount: 5"},
                 {archive, "book tax\nspec rate 2025\nrule amount: 2"}
               ])

      versions = fn ->
        {:ok, groups} = Lemma.specs(engine)
        Enum.find(groups, &(&1["book"] == "tax"))["specs"]
      end

      [early, late, cost] = versions.()
      assert early["effective_from"] == "2025"
      assert early["source"] == source(archive, 2, 1, 3, 15)
      assert late["effective_from"] == "2026"
      assert late["source"] == source(label, 2, 3, 3, 17)
      assert cost["source"] == source(label, 5, 1, 6, 15)
      assert {:error, _} = Lemma.update(engine, label, "book tax\nspec rate 2025\nrule amount: 4")
      assert versions.() == [early, late, cost]
      assert :ok = Lemma.update(engine, label, "book tax\n\n spec rate 2026\nrule amount: 12")
      assert versions.() == [early, %{late | "source" => source(label, 3, 2, 4, 16)}]
      assert :ok = Lemma.remove(engine, label)
      assert versions.() == [Map.delete(early, "effective_to")]
    end

    test "returns loaded specs with metadata" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"pricing.lemma" => @simple_spec})
      assert {:ok, groups} = Lemma.specs(engine)
      assert is_list(groups)
      assert length(workspace_groups(groups)) == 1
      group = hd(workspace_groups(groups))
      assert group["book"] == nil
      assert length(group["specs"]) == 1
      spec = hd(group["specs"])
      assert spec["name"] == "pricing"
      refute Map.has_key?(spec, "start_line")
      refute Map.has_key?(spec, "source_type")

      assert {:ok, [%{"source" => %{"attribute" => "pricing.lemma", "line" => 2}} | _]} =
               Lemma.quality(engine)
    end

    test "fresh engine lists embedded stdlib book" do
      {:ok, engine} = Lemma.new()
      {:ok, groups} = Lemma.specs(engine)
      embedded = embedded_stdlib_group(groups)
      assert embedded != nil
      assert embedded["book"] == @embedded_book
      assert hd(embedded["specs"])["name"] == "units"
    end

    test "effective_from is nil when not set" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"test.lemma" => "spec no_effective\ndata x: 1"})
      {:ok, groups} = Lemma.specs(engine)
      [group] = workspace_groups(groups)
      spec = hd(group["specs"])
      assert spec["effective_from"] == nil
    end

    test "effective_to is nil for an unversioned spec (no successor)" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"test.lemma" => "spec no_effective\ndata x: 1"})
      {:ok, groups} = Lemma.specs(engine)
      [group] = workspace_groups(groups)
      spec = hd(group["specs"])
      assert spec["effective_to"] == nil
    end

    test "effective_to equals the next version's effective_from for earlier rows" do
      {:ok, engine} = Lemma.new()

      code = """
      spec pricing 2025-01-01
      data base: 10
      rule total: base

      spec pricing 2026-01-01
      data base: 99
      rule total: base
      """

      :ok = Lemma.load(engine, %{"temporal.lemma" => code})
      {:ok, groups} = Lemma.specs(engine)
      assert length(workspace_groups(groups)) == 1
      entries = hd(workspace_groups(groups))["specs"]
      assert length(entries) == 2

      [earlier, latest] = entries
      assert earlier["effective_from"] == "2025-01-01"
      assert earlier["effective_to"] == "2026-01-01"
      assert latest["effective_from"] == "2026-01-01"
      assert latest["effective_to"] == nil
    end
  end

  describe "source/4" do
    test "returns embedded lemma book source" do
      {:ok, engine} = Lemma.new()
      assert {:ok, source} = Lemma.source(engine, @embedded_book, nil, nil)
      assert {:ok, "spec units\n" <> _ = units} = Lemma.source(engine, @embedded_book, "units")
      assert source == "book lemma\n\n" <> units
      assert "data duration: measure" in String.split(units, "\n")
      assert "  -> unit hour: 3600" in String.split(units, "\n")
      assert "  -> trait duration" in String.split(units, "\n")
    end

    test "nil book returns default book source after load" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"ws.lemma" => @simple_spec})
      assert {:ok, source} = Lemma.source(engine, nil, nil, nil)
      assert {:ok, ^source} = Lemma.format(@simple_spec)
    end

    test "spec slice source" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"ws.lemma" => @simple_spec})
      assert {:ok, source} = Lemma.source(engine, nil, "pricing", nil)
      assert {:ok, ^source} = Lemma.format(@simple_spec)
    end

    test "unknown qualifier returns error" do
      {:ok, engine} = Lemma.new()

      assert {:error, [%{"code" => "invalid_argument", "message" => "Unknown book 'workspace'."}]} =
               Lemma.source(engine, "workspace", nil, nil)
    end
  end

  describe "show/4" do
    test "returns a JSON Schema document with x-lemma types and rules" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"pricing.lemma" => @simple_spec})
      assert {:ok, show} = Lemma.show(engine, nil, "pricing")
      assert show["$schema"] == "https://json-schema.org/draft/2020-12/schema"
      assert show["title"] == "pricing"
      assert show["type"] == "object"
      assert show["additionalProperties"] == false
      assert is_map(show["properties"])
      assert is_map(show["x-lemma-rules"])
      assert Map.has_key?(show["properties"], "quantity")
      assert Map.has_key?(show["x-lemma-rules"], "total")
      assert Map.has_key?(show["x-lemma-rules"], "discount")

      quantity = show["properties"]["quantity"]
      assert is_map(quantity), "a property is a named object, not a tuple"
      assert is_binary(quantity["type"]), "a property carries a JSON Schema type"
      assert is_binary(quantity["x-lemma-type"]["kind"]), "x-lemma-type carries `kind`"

      typed = Lemma.Show.from_map(show)
      assert typed.spec == "pricing"
      assert typed.schema == show
      refute Map.has_key?(typed.data["quantity"].type, "help")
      assert typed.data["quantity"].schema["description"] == "A dimensionless number."
    end

    test "returns error for unknown spec" do
      {:ok, engine} = Lemma.new()

      assert {:error, [%{"code" => "unknown_spec", "details" => %{"spec" => "nonexistent"}}]} =
               Lemma.show(engine, nil, "nonexistent")
    end
  end

  describe "evaluate/3" do
    test "veto recovery waits for missing causes" do
      {:ok, engine} = Lemma.new()

      source = """
      spec pricing
      data quantity: number
      rule price: veto "Product discontinued"
      rule total: quantity * price
      rule unavailable: total is veto
      rule recovered: total unless total is veto then 0
      """

      :ok = Lemma.load(engine, %{"pricing.lemma" => source})

      assert {:ok, %{"results" => pending}} =
               Lemma.evaluate(engine, %{spec: "pricing"}, %{data: %{"now" => "2026-03-15"}})

      assert pending["total"]["open"] == []
      assert pending["unavailable"]["open"] == ["quantity"]

      assert [
               %{"path" => "quantity", "requirement" => "Present"},
               %{"path" => "price", "requirement" => "Stated"}
             ] = pending["unavailable"]["violations"]

      assert pending["recovered"]["violations"] == pending["unavailable"]["violations"]

      assert {:ok, %{"results" => settled}} =
               Lemma.evaluate(engine, %{spec: "pricing"}, %{
                 data: %{"now" => "2026-03-15", "quantity" => "2"}
               })

      assert settled["unavailable"]["boolean"] == true
      assert settled["recovered"]["number"] == "0"
      assert settled["recovered"]["violations"] == []
    end

    test "rule and input diagnostics identify the selection and suggest available names" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"pricing.lemma" => @simple_spec})
      now = %{"now" => "2026-03-15"}

      for {options, code, path, suggestion} <- [
            {%{rules: []}, "invalid_argument", "rules", nil},
            {%{rule: "total"}, "invalid_argument", "rule", nil},
            {%{rules: ["total", " "]}, "invalid_argument", "rules.2", nil},
            {%{rules: "totl"}, "unknown_rule", "totl", "total"},
            {%{data: Map.put(now, "quanity", "3")}, "unknown_input", "quanity", "quantity"},
            {%{data: Map.put(now, "quantity", 1.5)}, "invalid_argument", "quantity", nil}
          ] do
        assert {:error, [issue]} =
                 Lemma.evaluate(engine, %{spec: "pricing"}, Map.put_new(options, :data, now))

        assert issue["code"] == code
        assert issue["details"]["path"] == path
        assert issue["details"]["suggestion"] == suggestion
      end
    end

    test "a mismatched input identifies the expected and supplied values" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"pricing.lemma" => @simple_spec})
      data = %{"now" => "2026-03-15", "quantity" => true}

      assert {:error, [issue]} = Lemma.evaluate(engine, %{spec: "pricing"}, %{data: data})
      assert issue["code"] == "invalid_argument"
      assert issue["details"]["path"] == "quantity"
      assert issue["message"] =~ "number"
      assert issue["message"] =~ "boolean `true`"
    end

    test "runs spec with provided data" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"pricing.lemma" => @simple_spec})

      assert {:ok, response} =
               Lemma.evaluate(engine, %{spec: "pricing"}, %{
                 data: %{"now" => "2026-03-15", "quantity" => "5"}
               })

      assert is_map(response)
      assert response["spec"] == "pricing"
      refute Map.has_key?(response, "data")
      results = response["results"]
      assert is_map(results)
      total = results["total"]
      assert total["result"] == "50"
      assert total["number"] == "50"
      assert total["open"] == []
      assert total["violations"] == []

      assert total["value"] == %{
               "type" => "number",
               "value" => %{"negative" => false, "numerator" => "50", "denominator" => "1"}
             }

      typed = Lemma.Response.from_map(response)
      assert %Lemma.Response{spec: "pricing"} = typed

      assert %Lemma.RuleResult{result: "50", number: "50", vetoed: false} =
               Map.fetch!(typed.results, "total")
    end

    test "spec lists select imports and report missing inputs on the caller's row" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, """
        spec van
        data days: number
        rule cost: days * 95
        spec bicycle
        data hours: number
        rule cost: hours * 5
        spec fleet
        uses van
        uses courier: bicycle
        data vehicles: spec list -> options van, courier
        rule total: vehicles -> sum cost
        """)

      for {row, missing} <- [
            {%{"spec" => "courier"}, ["vehicles.2.hours"]},
            {%{"spec" => "courier", "hours" => "4"}, []}
          ] do
        assert {:ok, response} =
                 Lemma.evaluate(engine, %{spec: "fleet"}, %{
                   data: %{
                     "now" => "2026-03-15",
                     "vehicles" => [%{"spec" => "van", "days" => "5"}, row]
                   }
                 })

        assert Lemma.Response.from_map(response).results["total"].open == missing
      end
    end

    test "list data in, list and row results out" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, """
        spec line
        data price: number
        data qty: number
        rule cost: price * qty

        spec order
        uses line
        data lines: line list
        data discounts: number list
        rule total: lines -> sum cost
        rule priciest: lines -> sort cost desc -> first
        rule all_lines: lines
        rule discount_total: discounts -> sum
        """)

      assert {:ok, response} =
               Lemma.evaluate(engine, %{spec: "order"}, %{
                 data: %{
                   "now" => "2026-03-15",
                   "lines" => [%{"price" => "2", "qty" => 3}, %{"price" => "10", "qty" => "1"}],
                   "discounts" => ["1", "4"]
                 }
               })

      typed = Lemma.Response.from_map(response)
      assert %Lemma.RuleResult{number: "16"} = typed.results["total"]
      assert %Lemma.RuleResult{number: "5"} = typed.results["discount_total"]

      %Lemma.RuleResult{row: %{"instance" => "lines.2", "index" => index}} =
        typed.results["priciest"]

      assert length(typed.rows) == 2
      row = Enum.at(typed.rows, index)
      assert row["spec"] == "line"
      assert row["rules"]["cost"]["result"]["result"] == "10"

      %Lemma.RuleResult{list: items} = typed.results["all_lines"]
      assert length(items) == 2

      assert Enum.map(items, & &1["row"]) == [
               %{"instance" => "lines.1", "spec" => "line", "index" => 1},
               %{"instance" => "lines.2", "spec" => "line", "index" => 0}
             ]

      {:ok, show} = Lemma.show(engine, nil, "order")
      typed = Lemma.Show.from_map(show)
      lines = typed.data["lines"]

      assert %{"kind" => "list", "element" => %{"kind" => "instance"}} ==
               lines.type

      assert %{"type" => "array", "items" => %{"$ref" => "#/$defs/" <> row_name}} =
               lines.schema

      assert %Lemma.ShowRow{title: "line row", required: ["price", "qty"]} =
               row = Map.fetch!(typed.rows, row_name)

      assert row.data["price"].needed_by_rules == []
      assert typed.data["line.price"].path == [%Lemma.PathSegment{uses: "line", spec: "line"}]
    end

    test "accepts elixir integers and single-unit maps" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, """
        spec shipping
        data quantity: number
        data weight: measure
          -> unit kilogram: 1
        rule total: quantity
        rule heavy: weight > 10 kilogram
        """)

      assert {:ok, response} =
               Lemma.evaluate(engine, %{spec: "shipping"}, %{
                 data: %{
                   "now" => "2026-03-15",
                   "quantity" => 5,
                   "weight" => %{"kilogram" => "12"}
                 }
               })

      assert response["results"]["total"]["number"] == "5"
      assert response["results"]["heavy"]["boolean"] == true
    end

    test "accepts integers beyond 64 bits exactly" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, "spec big\ndata y: number\nrule z: y")
      big = 79_228_162_514_264_337_593_543_950_335

      assert {:ok, response} =
               Lemma.evaluate(engine, %{spec: "big"}, %{
                 data: %{"now" => "2026-03-15", "y" => big}
               })

      assert response["results"]["z"]["number"] == Integer.to_string(big)
    end

    test "an evaluation needs the moment of the calculation" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"s.lemma" => "spec invoice\nrule overdue: 2025-01-01 in past"})

      for options <- [%{}, %{data: %{"now" => nil}}] do
        assert {:error, [%{"code" => "invalid_argument", "details" => %{"path" => "now"}}]} =
                 Lemma.evaluate(engine, %{spec: "invoice"}, options)
      end

      for {now, overdue} <- [{"2024-01-01", false}, {"2025-01-02", true}] do
        assert {:ok, response} =
                 Lemma.evaluate(engine, %{spec: "invoice"}, %{data: %{"now" => now}})

        assert response["results"]["overdue"]["boolean"] == overdue
      end
    end

    test "evaluation errors identify the offending option" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, @simple_spec)

      for {target, options, path, message} <- [
            {%{}, %{}, "spec", "Expected a spec name."},
            {%{spec: "pricing"}, %{explain_levels: 0}, "explain_levels",
             "Expected a positive whole number."},
            {%{spec: "pricing"}, %{explain: "yes"}, "explain", "Expected true or false."},
            {%{spec: "pricing", effective: "missing"}, %{}, "effective",
             "Expected a selection date."}
          ] do
        assert {:error,
                [
                  %{
                    "code" => "invalid_argument",
                    "details" => %{"path" => ^path},
                    "message" => ^message,
                    "source" => nil
                  }
                ]} = Lemma.evaluate(engine, target, options)
      end
    end

    test "rejects elixir floats as request error" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"pricing.lemma" => @simple_spec})

      assert {:error, [err]} =
               Lemma.evaluate(engine, %{spec: "pricing"}, %{
                 data: %{"now" => "2026-03-15", "quantity" => 1.5}
               })

      assert err["code"] == "invalid_argument"
      assert err["details"]["path"] == "quantity"

      assert err["message"] ==
               "Supply the number as a decimal string to preserve its exact value."
    end

    test "rejects nil list items as request error" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, %{
          "fares.lemma" => """
          spec fares
          data money: measure
            -> unit eur: 1.00
          data fares: money list
          rule total:
            fares -> sum
          """
        })

      assert {:error, [err]} =
               Lemma.evaluate(engine, %{spec: "fares"}, %{
                 data: %{"now" => "2026-03-15", "fares" => ["89 eur", nil, "120 eur"]}
               })

      assert err["code"] == "invalid_argument"
      assert err["details"]["path"] == "fares.2"
      assert err["message"] == "Expected a list item."
    end

    test "deeply nested data is a request error, not a crash" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, %{
          "pricing.lemma" => "spec pricing\ndata amount: number\nrule doubled: amount * 2\n"
        })

      deep_list = Enum.reduce(1..100_000, "1", fn _, acc -> [acc] end)

      assert {:error, [err]} =
               Lemma.evaluate(engine, %{spec: "pricing"}, %{
                 data: %{"now" => "2026-03-15", "amount" => deep_list}
               })

      assert err["code"] == "invalid_argument"
      assert err["details"]["path"] == "amount"

      deep_map = Enum.reduce(1..100_000, "1", fn _, acc -> %{"n" => acc} end)

      assert {:error, [err]} =
               Lemma.evaluate(engine, %{spec: "pricing"}, %{
                 data: %{"now" => "2026-03-15", "amount" => deep_map}
               })

      assert err["code"] == "invalid_argument"
      assert err["details"]["path"] == "amount"
    end

    test "nested wrong-shape list item is a request error, not a crash" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, %{
          "fares.lemma" =>
            "spec fares\ndata money: measure\n  -> unit eur: 1.00\ndata fares: money list\n"
        })

      for bad_item <- [true, [["1 eur"]]] do
        assert {:error, [err]} =
                 Lemma.evaluate(engine, %{spec: "fares"}, %{
                   data: %{"now" => "2026-03-15", "fares" => [bad_item]}
                 })

        assert err["code"] == "invalid_argument"
        assert err["details"]["path"] == "fares.1"
      end
    end

    test "show lists source rows of an instance list with their fields" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, %{
          "menu.lemma" => """
          spec menu_item
          data drink: text
          data size: number

          spec cafe
          uses menu_item
          data menu: menu_item list
            -> add drink: "espresso", size: 1
            -> add drink: "latte"
          rule drinks: menu -> count
          """
        })

      {:ok, show} = Lemma.show(engine, nil, "cafe")
      menu = show["properties"]["menu"]
      assert menu["default"] == [%{"drink" => "espresso", "size" => "1"}, %{"drink" => "latte"}]
      assert Lemma.Show.from_map(show).data["menu"].default == menu["default"]
      refute Map.has_key?(menu, "x-lemma-value")
    end

    test "show keeps source row references distinct from literal bindings" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, """
        spec menu_item
        data drink: text
        data size: number

        spec cafe
        uses menu_item
        data order: text
        data menu: menu_item list
          -> add drink: "espresso", size: 1
          -> add drink: order
        rule drinks: menu -> count
        """)

      {:ok, show} = Lemma.show(engine, nil, "cafe")
      menu = Lemma.Show.from_map(show).data["menu"]
      assert menu.default == nil

      assert menu.value == %{
               "list" => [
                 %{
                   "fields" => %{
                     "drink" => %{"result" => "espresso"},
                     "size" => %{"result" => "1"}
                   }
                 },
                 %{"fields" => %{"drink" => %{"reference" => "order"}}}
               ]
             }
    end

    test "rejects evaluation data for a slot sealed by uses" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, %{
          "bound.lemma" => """
          spec inner
          data slot: number

          spec outer
          data base: number
          uses i: inner
            -> with slot: base
          rule r: i.slot
          """
        })

      assert {:error, [err]} =
               Lemma.evaluate(engine, %{spec: "outer"}, %{
                 data: %{"now" => "2026-03-15", "i.slot" => "5"}
               })

      assert err["code"] == "invalid_input_value"
      assert err["details"]["path"] == "i.slot"
    end

    test "rejects nested floats, non-boolean atoms, and colliding keys" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(engine, """
        spec shipping
        data quantity: number
        data weight: measure
          -> unit kilogram: 1
        rule heavy: weight > 10 kilogram
        """)

      assert {:error, [nested]} =
               Lemma.evaluate(engine, %{spec: "shipping"}, %{
                 data: %{"now" => "2026-03-15", "weight" => %{"kilogram" => 1.5}}
               })

      assert nested["code"] == "invalid_argument"
      assert nested["details"]["path"] == "weight.kilogram"

      assert {:error, [atom_err]} =
               Lemma.evaluate(engine, %{spec: "shipping"}, %{
                 data: %{"now" => "2026-03-15", "quantity" => :five}
               })

      assert atom_err == %{
               "source" => nil,
               "label" => nil,
               "related" => [],
               "help" => nil,
               "suggestions" => [],
               "code" => "invalid_argument",
               "details" => %{"path" => "quantity"},
               "message" => "Expected a boolean atom."
             }

      assert {:error, [dup]} =
               Lemma.evaluate(engine, %{spec: "shipping"}, %{
                 data: %{"now" => "2026-03-15", "quantity" => "1", quantity: "2"}
               })

      assert dup["message"] == "This input was supplied more than once."
    end

    test "exposes per-rule open data when inputs unbound" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"pricing.lemma" => @simple_spec})

      assert {:ok, response} =
               Lemma.evaluate(engine, %{spec: "pricing"}, %{data: %{"now" => "2026-03-15"}})

      refute Map.has_key?(response, "data")
      total = response["results"]["total"]
      assert total["open"] == ["quantity"]

      assert total["violations"] == [
               %{
                 "path" => "quantity",
                 "positions" => [],
                 "requirement" => "Present",
                 "message" => nil
               }
             ]

      assert {:ok, omitted} =
               Lemma.evaluate(engine, %{spec: "pricing"}, %{
                 data: %{"now" => "2026-03-15", quantity: nil}
               })

      assert omitted["results"] == response["results"]
    end

    test "runs spec with measure triggering unless clause" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"pricing.lemma" => @simple_spec})

      {:ok, response} =
        Lemma.evaluate(engine, %{spec: "pricing"}, %{
          data: %{"now" => "2026-03-15", "quantity" => "10"}
        })

      results = response["results"]
      assert results["discount"]["result"] == "5"
      assert results["discount"]["number"] == "5"
    end

    test "runs spec with no optional data" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"s.lemma" => "spec simple\ndata x: 1\nrule y: x + 1"})

      {:ok, response} =
        Lemma.evaluate(engine, %{spec: "simple"}, %{data: %{"now" => "2026-03-15"}})

      results = response["results"]
      assert results["y"]["result"] == "2"
      assert results["y"]["number"] == "2"
    end

    test "returns error for unknown spec" do
      {:ok, engine} = Lemma.new()

      assert {:error, [%{"code" => "unknown_spec", "details" => %{"spec" => "nonexistent"}}]} =
               Lemma.evaluate(engine, %{spec: "nonexistent"})
    end
  end

  describe "remove/2" do
    test "removes a loaded spec" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, %{"rm.lemma" => "spec removable\ndata x: 1\nrule y: x + 1"})
      {:ok, groups} = Lemma.specs(engine)
      assert workspace_spec_count(groups) == 1

      assert :ok = Lemma.remove(engine, "rm.lemma")

      {:ok, specs} = Lemma.specs(engine)
      assert workspace_spec_count(specs) == 0
      assert embedded_stdlib_group(specs) != nil
    end

    test "returns error for unknown spec" do
      {:ok, engine} = Lemma.new()

      assert {:error,
              [
                %{
                  "code" => "unknown_document",
                  "source" => %{"file" => "ghost.lemma", "start" => 0, "end" => 0}
                }
              ]} = Lemma.remove(engine, "ghost.lemma")
    end
  end

  describe "multiple engines" do
    test "engines are independent" do
      {:ok, e1} = Lemma.new()
      {:ok, e2} = Lemma.new()
      :ok = Lemma.load(e1, %{"a.lemma" => "spec a\ndata x: 1\nrule y: x + 1"})
      {:ok, groups1} = Lemma.specs(e1)
      {:ok, groups2} = Lemma.specs(e2)
      assert workspace_spec_count(groups1) == 1
      assert workspace_spec_count(groups2) == 0
      assert embedded_stdlib_group(groups2) != nil
    end
  end

  describe "format/1" do
    test "formats valid lemma source" do
      input = "spec foo\ndata   x:  1\nrule y: x +  1"
      assert {:ok, formatted} = Lemma.format(input)
      assert formatted == "spec foo\n\ndata x: 1\n\nrule y:\n  x + 1\n"
      assert {:ok, ^formatted} = Lemma.format(formatted)
    end

    test "returns error for invalid source" do
      assert {:error, [err]} = Lemma.format("not valid lemma at all !!!")
      assert is_map(err)
      assert Map.has_key?(err, "message")
      assert err["code"] == "parsing"
      typed = Lemma.EngineError.from_map(err)
      assert %Lemma.EngineError{code: "parsing"} = typed
      assert is_binary(typed.message)
    end

    test "parses api fixtures into typed show shape" do
      fixture_path =
        Path.expand("../../../tests/fixtures/api/show_minimal.json", __DIR__)

      assert {:ok, raw} = File.read(fixture_path)
      assert {:ok, show_map} = Jason.decode(raw)
      assert is_binary(show_map["title"])
      assert is_binary(show_map["x-lemma-effective-from"])
      assert is_map(show_map["properties"])
      assert is_map(show_map["x-lemma-rules"])

      show = Lemma.Show.from_map(show_map)
      assert %Lemma.Show{} = show
      assert show.spec == show_map["title"]
      assert show.effective_from == show_map["x-lemma-effective-from"]
      assert show.required == ["amount"]
      assert show.rows == %{}
      assert show.data["money"].examples == ["10 eur"]
      assert show.effective_from == "2024-01-01"

      amount = Map.fetch!(show.data, "amount")
      assert %Lemma.ShowData{} = amount
      assert amount.type["kind"] == "number"
      refute Map.has_key?(amount.type, "help")
      assert amount.schema == show_map["properties"]["amount"]
      assert amount.path == []
      assert amount.examples == ["1"]
      assert amount.schema["examples"] == ["1"]
      ok = Map.fetch!(show.rules, "ok")
      assert ok.branches == [%{"result" => %{"type" => "data", "name" => "amount"}}]

      assert %Lemma.ShowRule{} = ok
      assert ok.type["kind"] == "number"
      assert ok.path == []
      assert ok.depends_on_rules == []
      assert length(ok.branches) == 1
    end

    test "reads row field consumers from the list fixture" do
      fixture_path = Path.expand("../../../tests/fixtures/api/show_list.json", __DIR__)
      assert {:ok, raw} = File.read(fixture_path)
      assert {:ok, show_map} = Jason.decode(raw)

      show = Lemma.Show.from_map(show_map)
      row = Map.fetch!(show.rows, "LemmaRow_menu_item")
      assert row.required == ["drink", "price", "size"]
      assert row.data["drink"].type == %{"kind" => "text"}

      assert [
               %{
                 "result" => %{
                   "type" => "member",
                   "member" => "price",
                   "base" => %{"command" => "find", "list" => %{"name" => "menu"}}
                 }
               }
             ] = show.rules["selected_price"].branches

      assert [
               %{
                 "result" => %{
                   "command" => "product",
                   "args" => [%{"type" => "row_field", "field" => "size"}]
                 }
               }
             ] = show.rules["size_product"].branches
    end

    test "preserves semantics after formatting" do
      input = "spec fmt\ndata x: number\nrule y: x *   2\nrule z: y + 1"
      {:ok, formatted} = Lemma.format(input)

      {:ok, e1} = Lemma.new()
      {:ok, e2} = Lemma.new()
      :ok = Lemma.load(e1, %{"original" => input})
      :ok = Lemma.load(e2, %{"formatted" => formatted})

      {:ok, r1} =
        Lemma.evaluate(e1, %{spec: "fmt"}, %{data: %{"now" => "2026-03-15", "x" => "5"}})

      {:ok, r2} =
        Lemma.evaluate(e2, %{spec: "fmt"}, %{data: %{"now" => "2026-03-15", "x" => "5"}})

      assert r1["results"] == r2["results"]
      assert r2["results"]["z"]["number"] == "11"
    end
  end

  describe "OpenAPI" do
    test "documents the selected version and its effective date" do
      {:ok, engine} = Lemma.new()

      :ok =
        Lemma.load(
          engine,
          "spec pricing 2025-06-01\ndata quantity: number\nrule cost: quantity * 5"
        )

      assert {:ok,
              [
                %{"title" => "Now", "slug" => "now"},
                %{"title" => "Effective 2025-06-01", "slug" => "2025-06-01"}
              ]} = Lemma.OpenAPI.temporal_api_sources(engine)

      assert {:ok, doc} =
               Lemma.OpenAPI.generate_openapi(engine, effective: "2025-07-01", explain: true)

      assert doc["paths"]["/pricing"]["get"]["operationId"] == "get_pricing"
      assert doc["paths"]["/pricing"]["post"]["operationId"] == "post_pricing"
      assert doc["paths"]["/pricing"]["x-effective-from"] == "2025-06-01"
    end
  end

  describe "mcp" do
    test "list_tools includes evaluate specs show source check guide" do
      assert {:ok, tools} = Lemma.Mcp.list_tools()
      names = Enum.map(tools, & &1["name"])

      assert names == ["evaluate", "specs", "show", "source", "check", "guide"]
      refute "add_spec" in names
      refute "run" in names
      assert hd(tools)["inputSchema"]["required"] == ["spec"]
    end

    test "run and list on a loaded engine" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, @simple_spec)

      assert {:ok, text} =
               Lemma.Mcp.evaluate(engine, %{
                 "spec" => "pricing",
                 "rules" => "total",
                 "data" => %{"quantity" => "3"}
               })

      assert String.split(text, "\n", trim: true) == [
               "total: 30",
               "└─ quantity * price",
               "   ├─ quantity: 3",
               "   └─ price: 10"
             ]

      assert {:error, :diagnostics, [%{"code" => "unknown_input"}]} =
               Lemma.Mcp.evaluate(engine, %{"spec" => "pricing", "data" => %{"quanity" => "3"}})

      assert {:ok, specs} = Lemma.Mcp.specs(engine, %{})
      assert Jason.decode!(specs) == [%{"specs" => [%{"name" => "pricing"}]}]
      assert {:ok, source} = Lemma.Mcp.source(engine, %{"spec" => "pricing"})
      assert {:ok, ^source} = Lemma.format(@simple_spec)
    end

    test "check success returns quality JSON array" do
      assert {:ok, text} =
               Lemma.Mcp.check(%{
                 "sources" => [["ok.lemma", "spec ok\nrule r: 1\n"]]
               })

      recs = Jason.decode!(text)
      assert recs == []
    end

    test "text: true returns the CLI views of specs, show and check" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, @simple_spec)

      assert {:ok, specs_text} = Lemma.Mcp.specs(engine, %{"text" => true})
      assert specs_text == "pricing\n"

      assert {:ok, show_text} = Lemma.Mcp.show(engine, %{"spec" => "pricing", "text" => true})
      assert {:error, _} = Jason.decode(show_text)

      assert show_text == """
             pricing

             Data
             data quantity: number
             data price: 10

             Rules
             rule total: quantity * price
             rule discount: 0
               unless quantity >= 10 then 5
               unless quantity >= 50 then 15
             """

      assert {:ok, show_json} = Lemma.Mcp.show(engine, %{"spec" => "pricing"})
      assert Jason.decode!(show_json)["title"] == "pricing"

      assert {:ok, "No recommendations.\n"} =
               Lemma.Mcp.check(%{
                 "sources" => [
                   [
                     "ok.lemma",
                     "spec ok 2026-01-01\n\"\"\"\nBulk pricing.\n\"\"\"\n\ndata qty: number\n  -> minimum 0\n  -> maximum 1000000\n  -> help \"Order quantity.\"\n\nrule total: qty\n"
                   ]
                 ],
                 "text" => true
               })

      assert {:error, :invalid_arguments, "'text' must be a boolean"} =
               Lemma.Mcp.specs(engine, %{"text" => "true"})
    end

    test "check diagnostics for invalid source" do
      assert {:error, :diagnostics, diagnostics} =
               Lemma.Mcp.check(%{"sources" => [["bad.lemma", "not lemma"]]})

      assert [%{"source" => %{"file" => "bad.lemma", "line" => 1, "column" => 1}}] =
               diagnostics
    end

    test "check preserves property details and replacement bytes" do
      source = "spec pricing\ndata quantity: number\nrule total: quanity * 20"

      assert {:error, :diagnostics, diagnostics} =
               Lemma.Mcp.check(%{"sources" => [["pricing.lemma", source]]})

      assert [
               %{
                 "code" => "unknown_property",
                 "details" => %{"spec" => "pricing", "property" => "quanity"},
                 "source" => %{"line" => 3, "column" => 13},
                 "suggestions" => [
                   %{
                     "source" => %{"file" => "pricing.lemma", "start" => first, "end" => last},
                     "replacement" => "quantity"
                   }
                 ]
               }
             ] = diagnostics

      assert binary_part(source, first, last - first) == "quanity"
    end

    test "guide default is evaluate guide" do
      assert {:ok, text} = Lemma.Mcp.guide(%{})
      assert {:ok, ^text} = Lemma.Mcp.read_resource("lemma://guide")
      assert {:ok, ^text} = Lemma.Mcp.guide(%{"topic" => "evaluate"})

      assert {:ok, [%{"uri" => "lemma://guide", "name" => "Lemma evaluate guide"} | _]} =
               Lemma.Mcp.list_resources()

      assert String.split(text, "\n") |> hd() == "**Evaluating loaded specs**"
    end
  end

  test "install rejects empty LemmaBase id" do
    {:ok, engine} = Lemma.new()
    assert {:error, errors} = Lemma.install(engine, "   ")

    assert [%{"code" => "registry", "details" => %{"registry_kind" => "other", "book" => ""}}] =
             errors
  end

  describe "install with injected transport" do
    defp fixtures_dir do
      Path.expand("../../../tests/registry_fixtures", __DIR__)
    end

    defp fixture_transport(expected_url, status, body) do
      fn url, _headers ->
        assert url == expected_url
        {:ok, status, [], body}
      end
    end

    test "successful fetch returns source and id" do
      body = File.read!(Path.join(fixtures_dir(), "@iso/countries.lemma"))
      transport = fixture_transport("https://lemmabase.com/@iso/countries.lemma", 200, body)
      {:ok, engine} = Lemma.new()

      assert {:ok, result} = Lemma.install(engine, "@iso/countries", transport)
      assert result["id"] == "@iso/countries"
      assert result["source"] == body
      assert {:ok, groups} = Lemma.specs(engine)
      assert workspace_spec_count(groups) == 0
      assert :ok = Lemma.load(engine, %{result["id"] => result["source"]})
      assert {:ok, groups} = Lemma.specs(engine)

      assert %{"specs" => [%{"name" => "alpha2", "source" => %{"label" => "@iso/countries"}}]} =
               Enum.find(groups, &(&1["book"] == "@iso/countries"))
    end

    test "404 returns registry error" do
      transport =
        fixture_transport("https://lemmabase.com/@iso/missing.lemma", 404, "not found")

      {:ok, engine} = Lemma.new()
      assert {:error, errors} = Lemma.install(engine, "@iso/missing", transport)

      assert errors == [
               %{
                 "source" => nil,
                 "label" => nil,
                 "related" => [],
                 "help" => nil,
                 "suggestions" => [],
                 "code" => "registry",
                 "details" => %{"registry_kind" => "not_found", "book" => "@iso/missing"},
                 "message" => "LemmaBase returned HTTP 404 for '@iso/missing'"
               }
             ]
    end

    test "transport error returns registry network error" do
      transport = fn url, _headers ->
        assert url == "https://lemmabase.com/@iso/countries.lemma"
        {:error, "connection refused"}
      end

      {:ok, engine} = Lemma.new()
      assert {:error, errors} = Lemma.install(engine, "@iso/countries", transport)

      assert errors == [
               %{
                 "source" => nil,
                 "label" => nil,
                 "related" => [],
                 "help" => nil,
                 "suggestions" => [],
                 "code" => "registry",
                 "details" => %{"registry_kind" => "network_error", "book" => "@iso/countries"},
                 "message" => "connection refused"
               }
             ]
    end

    test "rejects a book that does not match the requested ID" do
      {:ok, engine} = Lemma.new()

      transport =
        fixture_transport(
          "https://lemmabase.com/@iso/countries.lemma",
          200,
          "book @iso/languages\nspec alpha2\ndata code: text"
        )

      assert {:error,
              [
                %{
                  "code" => "registry",
                  "details" => %{"registry_kind" => "other", "book" => "@iso/countries"},
                  "message" =>
                    "Registry bundle declares book '@iso/languages' but '@iso/countries' was requested"
                }
              ]} = Lemma.install(engine, "@iso/countries", transport)
    end
  end

  test "rule result keeps a spec instance and its projected values" do
    {:ok, engine} = Lemma.new()

    :ok =
      Lemma.load(engine, """
      spec tax_bracket
      data income: number
      rule tax: income * 0.36

      spec filing
      uses basic: tax_bracket
      rule selected: basic
      rule income: basic.income
      rule tax: basic.tax
      """)

    assert {:ok, raw} =
             Lemma.evaluate(engine, %{spec: "filing"}, %{
               data: %{"now" => "2026-03-15", "basic.income" => "30000"}
             })

    results = Lemma.Response.from_map(raw).results

    assert %Lemma.RuleResult{
             rule_type: "instance",
             value: %{"type" => "instance"},
             spec: %{"spec" => "tax_bracket", "instance" => "basic"}
           } = results["selected"]

    assert results["income"].number == "30000"
    assert results["tax"].number == "10800"
  end

  test "an explanation stops after the given levels and continues from a path" do
    {:ok, engine} = Lemma.new()

    :ok =
      Lemma.load(
        engine,
        "spec part\ndata cost: number\nrule net: cost * 2\nspec box\nuses part\nrule total: part.net"
      )

    options = %{
      data: %{"now" => "2026-03-15", "part.cost" => 3},
      explain: true,
      explain_levels: 1
    }

    assert {:ok, raw} = Lemma.evaluate(engine, %{spec: "box"}, options)
    steps = raw["results"]["total"]["explanation"]["graph"]["steps"]
    assert [%{"path" => "part.net", "reads" => []}] = Enum.filter(steps, & &1["more"])

    assert {:ok, raw} =
             Lemma.evaluate(engine, %{spec: "box"}, Map.put(options, :rules, ["part.net"]))

    steps = raw["results"]["part.net"]["explanation"]["graph"]["steps"]
    assert List.last(steps)["path"] == "part.net"
    refute Enum.any?(steps, & &1["more"])
  end

  test "typed results preserve exact fractions, violations and explanation reads" do
    {:ok, engine} = Lemma.new()
    :ok = Lemma.load(engine, "spec split\ndata people: number\nrule share: 1 / people")

    assert {:ok, raw} =
             Lemma.evaluate(engine, %{spec: "split"}, %{
               data: %{"now" => "2026-03-15", people: 3},
               explain: true
             })

    share = Lemma.Response.from_map(raw).results["share"]

    assert share.value == %{
             "type" => "number",
             "value" => %{"negative" => false, "numerator" => "1", "denominator" => "3"}
           }

    assert %{
             "type" => "rule",
             "name" => "share",
             "graph" => %{"body" => "1 / people", "steps" => steps}
           } = share.explanation

    assert %{"op" => "div", "reads" => [a, b]} = List.last(steps)
    assert Enum.at(steps, a)["formatted"] == "1"
    assert Enum.at(steps, b)["formatted"] == "3"

    assert {:ok, raw} =
             Lemma.evaluate(engine, %{spec: "split"}, %{data: %{"now" => "2026-03-15", people: 0}})

    share = Lemma.Response.from_map(raw).results["share"]

    assert %Lemma.RuleResult{
             vetoed: true,
             result: nil,
             value: nil,
             open: [],
             explanation: nil
           } = share

    assert share.violations == [
             %{
               "path" => "share",
               "positions" => [],
               "requirement" => "DivisorNotZero",
               "message" => nil
             }
           ]
  end

  describe "evaluate/3 conjunctive boolean residual (issue #92)" do
    @negated_spec """
    spec repro
    data model: text
    data quantity: number
    data remote_negated: boolean
    data hybrid_negated: boolean
    data onsite_negated: boolean
    rule negated: false
      unless model is "remote" and remote_negated then true
      unless model is "hybrid" and hybrid_negated then true
      unless model is "onsite" and onsite_negated then true
    rule accepted: quantity is 1 and not negated
    """

    defp negated_data(overrides) do
      Map.merge(
        %{
          "now" => "2026-03-15",
          "model" => "remote",
          "quantity" => "1",
          "remote_negated" => "false",
          "hybrid_negated" => "false",
          "onsite_negated" => "false"
        },
        overrides
      )
    end

    test "explain run keeps the value when the residual is false" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, @negated_spec)

      assert {:ok, response} =
               Lemma.evaluate(engine, %{spec: "repro"}, %{data: negated_data(%{}), explain: true})

      assert response["results"]["negated"]["result"] == "false"
      assert response["results"]["accepted"]["result"] == "true"
    end

    test "explain run keeps the value when the residual is true" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, @negated_spec)

      data = negated_data(%{"remote_negated" => "true"})

      assert {:ok, response} =
               Lemma.evaluate(engine, %{spec: "repro"}, %{data: data, explain: true})

      assert response["results"]["negated"]["result"] == "true"
      assert response["results"]["accepted"]["result"] == "false"
    end

    test "missing residual reports only the selected region's flag" do
      {:ok, engine} = Lemma.new()
      :ok = Lemma.load(engine, @negated_spec)

      data = %{"now" => "2026-03-15", "model" => "remote", "quantity" => "1"}

      assert {:ok, response} = Lemma.evaluate(engine, %{spec: "repro"}, %{data: data})

      negated = response["results"]["negated"]
      assert negated["vetoed"] == true
      assert negated["open"] == ["remote_negated"]
    end
  end
end
