# Changelog

Releases cover the Lemma engine, `lemma` CLI, SDKs and editor extensions. They all follow the same version everywhere. The release version is `[workspace.package] version` in the root `Cargo.toml`. Git tags follow `lemma-v{version}` (for example `lemma-v0.8.20`); releases before the rename used `cli-v{version}`. Draft notes for the next version quickly by running `cargo changelog` to print `git diff` / `git log` since the latest release tag (`xtask` `versions-diff`).

## [0.12.0]

- **[breaking] Read structured engine diagnostics by `code`.** Error-specific fields now live under `details`. Source locations use `file`, `start` and `end` throughout Rust, JavaScript and Elixir.

The [migration guide](cli/documentation/reference/migration_0_12.md) shows what to change in specs and in the code that evaluates them.

- **[breaking] Use Jiff timestamps in the Rust API.** The last supported UTC instant is `9999-12-30T22:00:00.999999Z`. Dates and times require whole microseconds. The interactive CLI accepts a date directly or offers days for the entered month.
- Reject leap seconds such as `23:59:60` in dates, times and spec selection.
- Read original spec, data, rule and unit capitalization through `Spec::declared_names()` or the optional `declared` field in JavaScript, Elixir and `lemma specs --json`. Lookup keys remain lowercase.
- Package the VS Code extension with the published VSCE tool instead of maintaining a local copy.
- Pass an instance to a nested import with `-> with rates: contract`. A nested instance or an instance-valued rule can also supply one row of an imported list.
- Editor links to `uses lemma units` open a versioned copy of `units.lemma` in the user cache, keeping project directories clean.
- Write Boolean assertions in [test specs](cli/documentation/reference/readme.md#test-spec-and-test) and run them with `lemma test` or `Engine::with_tests()` and `run_tests`. Production loading skips test suites.

- **[breaking] Use `-> with` only on `uses`.** Write list rows with `-> add` and overridable scalar values with `-> default`.
- **[breaking] Install the engine and CLI from two Cargo packages.** `lemma-engine` provides the `core`, `runtime` and `compiler` features. `lemma` includes the language server and OpenAPI support.
- Find the source of each Spec version through `specs()` in JavaScript and Elixir or `Spec::provenance()` in Rust. Each entry gives the document label and the full declaration range.
- **[breaking] Name a collection of specs with `book`.** Write `book finance` in place of `repo finance`. The API field is `book`. Imports keep their existing spelling, such as `uses finance tax`.

- **[breaking] Missing inputs keep `is veto` unresolved.** A fallback such as `income unless income is veto then 0` applies only when every cause is final. To use zero when income is missing, declare `data income: 0`. Both `is veto` and `is not veto` preserve all causes while an input is missing.

- **[breaking] Prepare a spec family once in Rust.** Use `engine.plan(spec)?`, `plan.show(effective_at)?` and `plan.evaluate(effective_at, evaluation_at, data)?`. For a single request use `engine.evaluate(spec, effective_at, evaluation_at, data)?`. The selection date and calculation clock are independent. The Rust data map and input schema contain only business fields.

- **[breaking] Use the shared calculation clock.** Remove `rule now: std.now`, replace `std.now` with `now` in expressions, and rename unrelated declarations called `now` to `observed_at`. An evaluation such as `lemma evaluate invoice now=2024-01-03 --effective 2026` selects the 2026 rules and uses the supplied 2024 date for relative predicates.
- **[breaking] Supply `now` with every HTTP, JavaScript and Elixir evaluation.** Include `now` in the data even when the spec does not read it. The CLI, the forms in `/docs` and MCP `evaluate` use the current UTC time if you omit it. Pass `now=2026-03-15T12:00:00Z` to `lemma evaluate` to fix the calculation time.
- **[breaking] Share inputs by alias within a book.** Write `uses global purchasing: rates` and supply `purchasing.rate`. An ordinary `uses rates` stays local. See [book inputs](cli/documentation/learn/composing_specs.md#book-inputs).
- **Import the built-in measures with `uses lemma units`.** A bare unit comes from the current scope, direct imports or explicitly exposed types. Qualify competing units, for instance `price as bank.money.usd`. A conversion between unrelated dimensions such as `5 eur as kg` fails during planning.
- **[breaking] `-> precision <step>` replaces `-> decimals <n>`.** A supplied value is rounded to the nearest whole multiple of the step and is no longer rejected: write `-> precision 0.01` for `-> decimals 2` and `-> precision 1` for `-> decimals 0`. Any positive step works, such as `0.25` or `50`. Measures and ratios take a step with a unit, for instance `-> precision 0.05 eur`, `-> precision 15 minute` or `-> precision 0.1 percent`, and round a value in any unit. The other constraints check the rounded value. The requirement `Decimals` is gone.
- **[breaking] Convert clock times explicitly.** For clock subtraction, `(2024-01-01T03:30:00Z as time - 01:00:00) as minute` gives 150 minutes.
- **[breaking] Read explanation text through methods in Rust.** `Explanation::expression`, `Explanation::instance` and `ExplanationGraph::row_keys` are methods that build their text when called, and `Explanation::body` returns a `String`. The memory of an explanation no longer grows with the length of its paths. The JSON and the printed text are unchanged.
- Explanations can stop after a number of levels of rules: `explain_to` in Rust, `--explain-levels` in the CLI, `x-explain-levels` over HTTP and `explain_levels` in the JavaScript and Elixir packages. A step with `more` has steps that are left out. Request its path, such as `staff.2.salary`, as a rule to explain it. The CLI, HTTP server and packages accept such a path wherever they select rules.
- Measures can use fixed ratios of like dimensions such as `gram/kilogram`. Row conversions use the selected row’s scale. Returned rows, including appended and nested rows, are serialized with their actual declaration and row index.
- Long sequences of numeric equality guards on one selector use a balanced search. Last-match priority is unchanged.

- One prepared plan and one saved artifact cover the root spec’s versions, inherited imports and list templates. Fixed pins keep their own selection date.
- Named rows inherit open inputs from their source. A row-specific input overrides that value. Configured templates retain their bindings.
- **[breaking] Results tell which data is `required` and `open`.** In the JSON of the CLI and HTTP and in the JavaScript and Elixir packages, `open` replaces `missing_data` and `open_options` replaces `missing_data_options`. `required` is new: the data without which a rule never has a value, whatever else is supplied, or `null` when no data gives it one. In Rust, `Outcome::required`, `Outcome::open` and `Outcome::known` replace `Outcome::needed`, and `InputPaths` replaces `Needed`.
- `show` lists `x-lemma-needed-by-rules` again for every input, and `x-lemma-row-field-needed-by-rules` for the fields of list rows.
- Quantities passed between instances retain their coefficient and unit name. The receiving instance applies its own rate.
- A row copied from a named use keeps every list of that use: a list bound inside an import (`-> with layer.items: i`), a list of the row's own spec bound through a template, and rows supplied with the request. Some of these lists were read as empty, which gave a total that was too low without an error.
- **[breaking] A list name in a row expression has one meaning.** Inside `parts.parts -> sum parts.share`, `parts.share` can be the inner or the outer row and is now a planning error. Write `parts.parts.share` for the inner row and read the outer row outside the inner command. The same holds when a row has an instance with the name of the list.
- Date-to-time projections preserve the clock offset in scalar values, lists and ranges. Calendar boundaries follow the calculation clock.

- **[breaking] Mathematical prefixes bind before arithmetic.** `sqrt amount + 2` now means `sqrt(amount) + 2`. Signed and nested operands such as `sqrt abs -amount` are accepted. For `lower` and `upper`, arithmetic after a bare range now applies to the selected endpoint. To keep the previous meaning of `lower a...b + 1`, write `lower (a...b + 1)`. The formatter and explanations use the new spelling.
- `lemma-engine` includes the source compiler by default. Enable just `runtime` to load compiled artifacts, or just `core` for dependency-free planning and evaluation.
- `Engine::plan` selects a specification and its imports for repeated, independent evaluations. Results expose typed values, ordered violations, missing inputs and explanations on demand.
- The Core proof covers admitted programs. Source lowering and artifact decoding are tested separately.
- `lemma` includes the command line, HTTP server, OpenAPI generation, language server and MCP server.
- **[breaking] The unit of a result follows the value.** A result is shown in the unit the spec asks for: the target of `as`, or the unit the value was supplied or written in. The `unless` branch that applies brings its own unit, so `10 eur unless late then 10 usd` shows `10 usd` when `late` holds. A value keeps its unit when it is passed to another spec or read from a row, also through `last` and `find`. When that unit has no size, the result is shown in another unit that has one. A calculation is not affected.
- Results tell the unit the spec asks for in `preferred_unit`, and give the value in each unit in `measure` and now also in `ratio`. List items and the entries of `rows` have them too. In Rust: `Outcome::preferred_unit`, `Outcome::units`, `amount_in` and `ratio_in`.
- **[breaking] `as` into a unit without a size keeps the value.** `price as usd` without a rate was missing data or a veto. The amount itself does not depend on the rate, so the rule has a value and is shown in a unit that has a size. `price as usd as number` still needs the rate.
- **[breaking] Every version keeps its own unit sizes.** An amount written or supplied in a version uses the sizes of that version.
- **[breaking] A binding on a row the spec writes seals it.** After `uses order: cart -> with items.2.price: 7`, a second value for `order.items.2.price` is an error, also from another `with`.
- Amounts written in a `with` or a bound such as `-> minimum 5 usd` take the unit size of the data that receives them.
- **[breaking] Data cannot take a type through a list name when a row sizes one of its units.** Write `data fee: line.price` in place of `data fee: lines.price`.
- `data vehicles: spec list -> options van, bicycle` lets callers choose a declared import per row with the `spec` field. A list in a rule can hold instances of different specs. `rule vehicles: spec list -> add transporter, courier` names them, and `unless` branches can return lists or instances of different specs or versions. A member that is read must exist in each spec, with types that meet.
- A list exposed through a global alias is supplied once per book and version. Rows declared by the imported spec are a default that a request can replace as a whole.
- A unit with a fixed size can be named through a list anywhere, such as `price as lines.money.eur`. A unit that each row sizes needs a row.
- A written list of rows can name data and rules that hold a row. The fields of such a row are supplied where the row comes from, not through the position in the list.
- A request for a field of a row that the request does not hold is the error `missing_row`, with the path of the row.
- **[breaking] JSON results have exact numbers.** A number in `measure` and `ratio` is an object with `negative`, `numerator` and `denominator`. `result` has the text. `unit` is now `preferred_unit`, and `rule_type` names the kind, such as `measure` or `instance`. A rule that returns a row has a `row` reference into `rows`, also for a row the spec writes, and a rule that returns a `uses` instance has a `spec` reference with its name and path. Name a member in `--rules`, such as `employee.bonus`, to get its value.
- **[breaking] `show` has a smaller JSON document.** `x-lemma-bounds` lists the limits of an input, `description` its help, and `default` and `examples` its value and suggestion. `x-lemma-type` holds the kind and the units. The keys `x-lemma-suggestion`, `x-lemma-types`, `x-lemma-repository`, `x-lemma-meta`, `x-lemma-source-type` and `x-lemma-start-line` are gone.

## [0.11.5] - 2026-12-08

`not` before `and` or `or` is the tight reading, and `lemma format` writes it that way. Ratio bounds format as `%` and `%%`.

### Changed

- **Bare `not` before `and` or `or`**: `not` binds tighter than both, so `not a or b` is `(not a) or b` and `a and not b or c` is `(a and (not b)) or c`. `not(a or b)` still negates the whole disjunction. `lemma format` writes the bare form, in the middle of a chain and when a long chain wraps (`a and not b and c`). A comparison or `->` after a bare `not` is still a parse error (`not(x > 3)`, `not (items -> ...)`), as is an operator after any other bare prefix (`abs x + 1`). Before, a bare `not` took one operand, `not a and b` did not parse, and the formatter kept `not(b)` whenever another operand followed.

### Fixed

- **Ratio constraints format as `%` and `%%`**: `lemma format` wrote `-> minimum 0 percent` and `-> minimum 2.5 permille`. It now writes `-> minimum 0%` and `-> minimum 2.5%%`.
- **serde_json 1.0.157**: clears RUSTSEC-2026-0659 (non-UTF-8 error message when a `bool` map key fails to deserialize) so `cargo deny` passes.
- **pin-project-lite 0.2.19**: `0.2.17` was yanked. Both lockfiles take 0.2.19.

## [0.11.4] - 2026-12-01

Data is filled by one rule: every `uses` and every list row is its own instance of its spec, holding only the values written on it or supplied for it, and a row put in from an instance starts as a copy of it. A value is written once, a list takes the bindings of the `uses` it names, and evaluation data for an instance reaches the rows copied from it. `uses global` gives every spec of a repository one instance of a spec per evaluation. `uses -> with` can fill a field of one row a used spec writes. The Java / Kotlin and C# / .NET SDKs are removed. The language server opens the declaration a name refers to, a Zed extension runs it, and `lemma format` keeps expressions within 56 columns.

### Added

- **Row paths in `uses -> with`**: `-> with stappen.2.bedrag: 7` fills a field of one row a used spec writes, also through the row (`stappen.2.deel.toeslag`) and into its own lists. The row number counts the written rows from 1; any other number is a planning error, as is a field already filled. The field is sealed, and evaluation data can no longer replace the list that holds it. A filled key field changes the row's key; a duplicate is a planning error. Before, a number in the path was a parse error.
- **`uses global`**: `uses global x` (alias, repository qualifier and date pin allowed) reads one instance of `x` per evaluation for every `uses global x` that specs of one repository write, at any depth and in every list row. Its fields come from evaluation data under `global.x.<field>` (`<repo> global.x.<field>` for another repository's global), listed once in Show and named so in `missing_data`, unless a spec writes them: `uses global x -> with f: v`, or a path through a global slot (`-> with filling.scales.f: v`), writes `f` on the one instance, for every reader. A value is written once: two writes of one field, also by two instances of one spec or by the rows of a list whose spec writes on a global, are a planning error, and evaluation data for a written field is a request error. A key through a slot path is a request error naming the global key. Two `uses global x` names in one spec read the same instance. `uses global x -> effective` is a planning error: all `uses global x` of one repository name one version, so a global has one instance. A library's globals are separate from its consumer's. A unit sized by a global's data resolves without qualification.
- **Go to definition**: `textDocument/definition` opens the data, rule, or spec a reference names. A local name stays in the current file. On a dotted path the alias opens the `uses` name and a later segment opens that field in the imported spec. A type annotation does the same: `bedragen` in `data tarief: bedragen.money` opens the `uses` name, and `money` opens that type's data. A primitive such as `number` has no declaration. A `uses` spec name opens that spec's `spec` line; a repository qualifier opens the `repo` line in the same file when one is present. On WASM the embedded standard library has no file to open.
- **Zed extension** (`engine/lsp/editors/zed`): runs `lemma lsp` in Zed for diagnostics, completion, go to definition, formatting, and semantic tokens. The binary comes from `lsp.lemma.binary.path`, then the workspace `target/{release,debug}/lemma`, then `PATH`. A lexical tree-sitter grammar covers highlighting, brackets, and outline, and semantic token rules map the custom LSP token types. `cargo precommit` gates the grammar (regenerate and compare, corpus, fixture parse) and the wasm32-wasip2 build. `cargo bump` and `cargo verify` track the extension version and the grammar `rev`. The `publish-zed` release job opens the registry bump PR. Release pull requests merge into `main` with a merge commit so the pinned grammar `rev` stays in the release history.

### Changed

- **[breaking] Data is filled by one rule**: every `uses` and every list row is its own instance of its spec, holding only the values written on it or supplied for it, and a row put in from an instance (`data staff: employee list -> with ada`) starts as a copy of it. A value is filled once: a `uses -> with` on a slot that is already bound is a planning error (`'t.a.bonus' is already filled`), also through a longer path, in a list row over a binding of the row spec, and in a row copied from an instance that sets a field its list sets. Before, the later binding won. A spec that wants a value to stay adjustable binds it to data of its own (`data bonus: 15%`, `-> with bonus: bonus`); evaluation data can then replace that default too. A list takes the bindings of the `uses` it names: `uses line -> with vat_rate: vat_rate` with `data lines: line list` binds `vat_rate` in every row, for rows of evaluation data, rows written in the spec, rows a consumer puts in (`uses order -> with lines: ten, twenty`) and rows a rule writes, at every level of rows of rows; before, it bound only the instance `line`. The rows of a list a list reference gives (`-> with lines: other.lines`) are copies of the rows given, holding what those rows hold; a field both write is a planning error. A binding set further out on an instance a used spec puts in a list (`-> with t.a.amount: 5` over `data steps: step list -> with a`) binds those rows too; before, the rows kept what the used spec wrote. Such a field is sealed on the rows: evaluation data that supplies it is a request error, a row that sets it and a `-> key` on it are planning errors, as are filling a row both through its instance and by its path and two rows with one key; Show leaves it out of the row schema, also when it is written through a path (`-> with onderdeel.start_datum`), and a missing value is asked of the spec that holds the list. A rule that reads the rows and feeds what they are given is a `Circular dependency`. `uses part -> with x: y` inside `spec part` binds the rows of its own `part list`; before, a spec could not name itself in `uses`. Evaluation data for an instance (`ada.salary`) is also the value of every row copied from it whose field nothing writes, and a missing value is missing data of `ada.salary`; Show lists `ada.salary` for the rules that read the rows, a unit the row sizes applies to the number and unit supplied, and `staff.1.salary` still replaces the value for that row. Before, a row took nothing the request supplied for its instance.
- **[breaking] A unit of a list's rows names one row**: a unit that data or a rule of a row sizes (`lines.money.usd` with `usd: eur_per_usd`) is a planning error where it names no single row: a value written in it outside an argument that a command over rows of that spec reads once per row (in a rule or in `data`, used or not, or in a command over rows of another spec); `as` into it, or `as number` of a value in it, on a value that is not read from one row (a `sum`, `min` or `max` over rows, `abs` or rounding, values of different rows or of no row, a value list, data of the spec); and `data` typed through the list name (`data fee: lines.money`, `data fees: lines.price list`; write `line.price`). Most such specs panicked on evaluation. Some evaluated and are errors now: an unused literal in `data`; data typed through the list name that only held values in units without a rate; a use in a command over rows of another spec that took that row's data of the same name; a literal in a unit the row spec imports through the same `uses` alias as the spec, which took the spec's rate; and `as` on a value of no single row into a unit the row spec imports, which vetoed, or kept the factor when every row had the same.
- **[breaking] A copied value is taken as written**: a value bound by reference into another instance (`uses c: bron -> with hoeveelheid: a.hoeveelheid`) is its number and unit, sized by the type of the field that holds it: `2 doos` is two of `c`'s boxes. Before, it was sized where it came from (`a`'s boxes) and kept that quantity. Binding a value that can hold a dynamic unit into a field whose type lacks that unit is a planning error (`unit `pallet` … is not a unit of …`); before, it was converted where it came from. A minimum or maximum other than 0 in a dynamic unit is still checked with the sizes of the instance the value's type belongs to.
- **[breaking] Dotted evaluation data for a row of a value list**: `fares.2` replaces row 2 of the rows the spec writes; before, it was ignored. A key naming no row, a key into a list bound by `uses -> with`, two keys for one row, and the whole list together with a dotted key are request errors. The last also holds inside one row object of evaluation data, for value lists and instance lists; before, the dotted key was ignored there.
- **[breaking] Units do not travel through a second `uses`**: a `uses` brings in the units of the types the used spec declares, a type it declares from an import included (`data price: money.amount`). A unit the used spec only has through its own `uses` is no longer in scope, bare or qualified; add the `uses` where the unit is written. Before, `uses b` also brought in every unit `b` had through its imports, at any depth.
- **Faster planning of deep `uses` trees**: a spec's resolved types are computed once per planning pass for each slice of each version, and every template that reaches it shares them; before, each template resolved its whole dependency tree again. Merging an import's units rewrites each type once instead of once per unit, and shares types without dynamic units unchanged, and building a plan's unit catalog visits each type once.
- **[breaking] No `.` in spec or repository names**: `spec nl.tax.brackets`, `repo bieb.nl`, `@bieb.nl/rekenen` and the same names as `uses` targets are parse errors that suggest `/` instead. `.` separates path segments, and a dotted name made a global's data key (`global.nl.tarief.btw`) ambiguous, so that data was dropped as unknown.
- **[breaking] `global` is a reserved keyword**: `data global`, a `uses` alias `global` and a repository named `global` are errors. `uses global x` used to parse as spec `x` of a repository named `global`.
- **Interactive date prompt asks for the UTC offset**: after picking a date, `lemma` prompts for the offset that date is in, prefilled with the suggestion's offset or the local offset at midnight on that date. The value is midnight at that offset (`2026-11-18T00:00:00+01:00`) instead of always UTC midnight.
- **VS Code extension tooling vendors `@vscode/vsce` 3.9.2** (`engine/lsp/editors/vscode/vendor/vsce`) without its unused `secretlint` dependency, the only path to `picomatch`, which is affected by GHSA-fc5q-39xc-vjpf with no fixed release. `npm audit --audit-level=low` passes again and the packaged `.vsix` is unchanged. Unvendoring is tracked in #113.
- **[breaking] Java / Kotlin and C# / .NET SDKs removed**: `com.lemmabase:lemma-engine` (Maven Central) and `Lemmabase.Lemma.Engine` (NuGet) are no longer built, tested, or published, and `lemma_jni`, `lemma_dotnet`, `engine/packages/maven`, `engine/packages/nuget`, the JNI and .NET release assets, and the `maven-natives` / `nuget-natives` xtask commands are gone. Already published versions stay on Maven Central and NuGet. Use the Docker image, the HTTP server, or the Rust, npm, or Hex packages. The flake no longer ships a JDK, the .NET SDK, or `uniffi-bindgen-cs`.
- **`lemma format` keeps expressions within 56 columns**: a line that would be longer, its indent included, wraps at an operator (`->`, arithmetic, comparison, `in`, `and`, `or`), also within parentheses and list command arguments. A nested `+`, `*`, `and`, or `or` joins into one chain that breaks at the last term that fits, with the operator at the start of the next line; `a + (b - c)` and `a - (b - c)` keep their parentheses, and formatting the result again gives the same source. Before, only a chain or conjunction at the root of the expression wrapped, its operands stayed on one line, and the indent did not count.
- **url 2.5.9**: clears RUSTSEC-2026-0592 (stack overflow in `Url::origin()` on nested `blob:` URLs) so `cargo deny` passes; the Zed extension's own lockfile has it too.

### Fixed

- **A bound of 0 in a dynamic unit**: `-> minimum 0 ce_per_uur`, with `ce_per_uur` sized by data or a rule, failed to load (`its conversion factor is not settled`) for an instance that gave a value in another unit without that size. 0 is 0 in every unit of the family, so the bound needs no size.
- **Key reads of a keyed list reached through `uses`, or appended to**: planning did not account for reading the keys of rows when a `find` met the list through a `uses`, a rule or an `unless` arm, when a used spec searched its own list that a `uses -> with` bound, or when `-> with` appended an instance to a keyed list. A build with the call-graph check panicked (`BUG: … which the call graph … has no edge for`), and the planned graph that rejects circular specs left those reads out.
- **Missing size of a unit in another instance**: a rule of a `uses` instance or of a list row that read data in a unit the instance sizes listed the size twice in `missing_data`, once without its path (`gewicht` and `a.gewicht`). The key without a path names no input: supplying it changed nothing. Only the path of the instance is listed.
- **Binding data written in a dynamic unit**: `uses reader -> with mass: load`, with `load` in a unit sized by data or a rule and `mass` without that unit, panicked (`BUG: unscaled measure unit … has no scale factors`). A value is scaled where it is held, so the binding passes its quantity; a missing size is missing data. Where `mass` declared the unit at another size, the binding took the number of units (2 pallets of 500 kg arrived as 2 pallets of 100 kg); it now matches binding a rule, which passed 1000 kg.
- **An input that sizes its own unit**: data typed with a unit whose size is computed from that data, through a `uses … -> with`, is a `Circular dependency` planning error. Held as rows of a list it panicked in planning (`BUG: planning accepted a cycle of evaluation starts`), and in the evaluated spec it panicked during evaluation.
- **A unit of a list's rows keeps the rows' size**: such a unit, sized by row data or a row rule, is resolved on the rows that own it, never by name in another spec. Reading a total over the rows through a `uses` panicked (`BUG: data … is not a slot of …`, `BUG: row rule … missing from plan …`), or, when the spec in between had a field of the same name, showed the unit at that field's value and dropped it when the field was not supplied. In a command over the rows, `amount as steps.weight.delivery` and `1 steps.weight.delivery` took such a field of the spec holding the list instead of the row's.
- **A compound unit built on a unit of an extended imported measure**: `eur_per_pallet/week`, with `eur_per_pallet` added by `data price: other.price` and sized by data, dropped that size, so a value 100 times too high was returned for a 100 kilogram pallet. A compound unit now has no factor until it is resolved.
- **Types derived from a named range**: with `data wage_band: rate range`, a `data band: wage_band`, local or imported, did not take the range's resolved units or its constraints. Over a compound measure it panicked (`BUG: compared incompatible measure types`) or read `24 eur_per_day` as 86400 times `eur_per_hour`; over any measure it ignored the range's `-> minimum`, `-> maximum` and `-> with`. It takes them all, so a value outside an inherited bound now vetoes.
- **`lemma format` keeps compound units**: `eur/pallet/week` was written as `eur/pallet * week`, which multiplies by `week`, and `week^-1` as `/week`, which does not parse. Every divided factor keeps its own `/`, and a leading negative factor keeps its exponent.
- **A unit of a list's rows inside a command over the list**: a literal or conversion in that unit that read no field of the row (`lines -> sum((1 lines.money.usd) as eur)`, `lines -> sum(total as lines.money.usd as number)`), also with a unit the row spec imports or sizes by a rule, panicked (`BUG: data path … has no data_leaf entry`, `BUG: rule … missing from execution plan`). It takes each row's rate now.
- **Output nobody reads**: `lemma show shop | head` aborted when the reader stopped early, and with a closed stderr (`lemma format . 2>&1 | head`) formatting stopped before the last file. A command whose stdout is closed ends with exit code 0, a message for a closed stderr is skipped without changing the work or the exit code, and a full disk is an error with exit code 1.
- **A type path with an empty name**: `data x: units.`, `units..second` and `.second` parsed as a type without a name. They are parse errors now.
- **A value in a unit of an extension, held by the base type**: a value in a unit only an extension of its type declares (`data price: base.price -> unit per_lap: 0.02`) panicked with `BUG: measure display binding … is not a declared unit` when a rule, a sum, a branch or a slot of the base type held it: in arithmetic, through `uses … -> with`, or in a list row. It is now a value of the type that holds it, and reads in every unit of the family.
- **A unit named where it is written**: `(lines -> first).price as usd`, with `usd` sized by `uses exchange` in the row spec, showed the row's rate, also when written `as line.exchange.usd`; the conversion used the unit in scope and the result was then shown with the row's factor. It is shown in the unit it was converted to: a bare unit is the one in scope where it is written, `lines.exchange.usd` the row's.
- **A value list row that names a rule**: `data fees: money list -> with fee` with `fee` a rule was reported as "value lists are numbered; `-> key` is for instance lists", and planning then panicked (`BUG: Show read of data 'fees' missing from the plan`) when the list was bound to a `uses`. It is the planning error "a row of value list `fees` is a value (`-> with 2 eur`), not a reference: `fee`".
- **A row's value converted outside the list, with the row's rate missing or 0**: `(lines -> first).price as lines.money.usd` panicked (`BUG: data path 'eur_per_usd' has no data_leaf entry`) when that row gave no `eur_per_usd` or gave 0. It is now missing data, and a 0 is the veto `unit conversion factor must be greater than zero`, as inside `lines -> sum(...)`. A row appended by `lines -> with price: 4 eur, eur_per_usd: 2` panicked the same way whatever its rate; it converts at the rate it is given.
- **Rows that use a spec their reader does not**: with `spec line` using `rates`, `spec order` summing a `line list` and `spec archive` reading `order.total`, planning panicked (`BUG: 'uses' hop 'rates' is not a 'uses' slot`). `archive` now plans and gives what `order` gives.
- **A branch over rows beside data in the rows' measure**: `lines -> sum(price) unless (lines -> count) > 1 then lines -> sum((2 lines.money.usd) as eur)` panicked (`BUG: member target resolved before its cell was evaluated`) in a spec that also declares `data total: line.money`. The result is shown in the units whose rate the evaluation reached.
- **A unit written without its type is checked across versions**: with `uses fx -> effective booking_date` or an unpinned `uses fx` that spans versions, `5 eur as usd` was never compared across the versions: every date got the units of one version, so a date selecting a version with another `eur` gave a wrong amount, and a version without `eur` was accepted. A unit a consumer writes in a literal or `as` now reads the dependency's type that declares it: a type that changes between the versions a date can select is the same planning error as for `data price: fx.money`, and a version that does not declare the unit is a planning error naming it.
- **Show lists the scales of units rows can carry**: data that sizes a unit of a row's field (`data price: rates.money`, `unit usd: eur_per_usd`) or of a literal in a rule of the row was missing from Show when only list rows read it, bound by the parent (`uses line -> with rate: rate`) or in rows of the own spec, although evaluation asked for it. Show lists it once, with the rules that need it.
- **A slot bound through a slot to a rule**: with `uses inner -> with x: x` in `middle` and `uses middle -> with x: x` in `outer`, where `outer.x` is a rule, a rule that read `inner.x` without `outer.x` being requested, or read something else of `inner` first, reported `middle.x` as missing data, although it is bound.
- **An always-true `unless` that vetoes**: `rule r: x` with `unless 2 > 1 then veto "closed"`, a default veto under an always-false `unless`, and a rule of which only vetoes are left, panicked in planning (`BUG: Piecewise collapse survivor value type differs from destroyed Piecewise`). The rule is now that veto and keeps its type.
- **`missing_data` names only what can still be read**: a condition that is already decided below an undecided one now counts (`unless c then 5` / `unless b then 7` with `c` true misses `b`, not `x`), also through rules, `uses` and rows, and a branch that has its value or its veto needs nothing more. A rule `base + 0` (or `- 0`, `* 1`, `/ 1`, `^ 1`, `-(-base)`) over an `unless` panicked with `BUG: OrderedDispatch origin must be Piecewise` when data was missing, and data behind a branch planning drops was listed.
- **`unless key is K and c` with a missing key**: two or more such branches demanded the key although a false `c` decides every condition. They now give the value the other branches give, as one such branch did.
- **Rows as a result, bound by the evaluated spec**: a rule yielding rows whose nested slot is bound by the evaluated spec panicked (`BUG: rule … missing from execution plan`, `BUG: data path … has no data_leaf entry`).
- **Missing data behind a binding to a rule of an import** panicked with `BUG: deferred rule target … missing from its owner plan`.
- **Unit whose size does not resolve**: `-> unit lap: track_length`, where `track_length` is no unit, data or rule, panicked in planning (`BUG: dynamic unit 'lap' on 'distance' must be Reference-scaled before compounds that inherit it resolve`) when a compound unit used `lap`, and reported the error again for every extension of the measure. It is now the one planning error.
- **Units of a list of ranges**: `data p: money range list` lost the family of its element.
- **Cycles through a key scan**: a row whose key field is bound to a rule that scans that list's keys (`-> with code: r` and `rule r: … items -> key code -> count`, or a keyed `find` after `top`, `where`, `sort` or `with`) passed planning and panicked at evaluation with `BUG: cyclic rule reference`. It is now the planning error `Circular dependency (rules: r)`, also when the scan sits in a used spec over rows the evaluated spec hands it. A keyed `find` straight over a list with a declared key, or right after `-> key`, probes the index and reads no key field, so it adds no dependency.
- **Cycles through a rule that yields stored rows**: `rule selected: items -> find wanted` with `rule total: selected.price` and a row of `items` writing `price: total` passed planning and panicked at evaluation with `BUG: cyclic rule reference while ensuring values for 'total'`. Planning now follows the rows a rule yields, of the evaluated spec and of the specs it uses, and reports `Circular dependency (rules: total)`.
- **Missing data through a deferred binding**: `uses i: inner -> with x: rate`, where `rate` misses several inputs, listed only the first of them for a rule that reads `i` (`rate: base + extra` gave `["base"]`). Every input the rule still needs is listed now (`["base", "extra"]`), in a list row too (`["lines.1.base", "lines.1.extra"]`).
- **`-> find` on a list keyed by a rule**: `items -> key key_code -> find "a"`, where `key_code` is a rule, panicked in planning (`BUG: row data end must be typed data of the row spec`). It is the planning error `-> key` already gives for other commands: `` `-> key` field `key_code` must be data on `item`, not a rule ``.
- **A per-row command on a value that is no list**: `rule high: ordered -> where >= "b"`, where `ordered` is text, panicked in planning (`BUG: list_element_lemma_type on non-list type`). It is now the planning error `` `->` commands require a list, got ordered ``.
- **Compound unit with an unknown factor on an imported measure**: `data pack_mass: units.mass -> unit kilogram_per_crate: kilogram/crate`, where `crate` is no unit in scope, panicked in planning (`BUG: compound factor 'crate' on unit 'kilogram_per_crate' must resolve`). It is now the planning error a measure declared in the spec already gave: `unit 'kilogram_per_crate' in measure type 'pack_mass' references 'crate': Unknown unit 'crate'`.
- **Ratio arithmetic on a custom ratio unit**: with `data spread: ratio -> unit basis_point: 10000`, `rule half: 50 basis_point / 2` panicked at evaluation (`BUG: ratio display unit 'basis_point' is not declared on type ratio`), also through `uses` and in an `unless` branch. Ratio arithmetic gives the primitive `ratio`, which declares only `percent` and `permille`. A `ratio` result now reads in every ratio unit in scope, as a measure result reads in every unit of its family: `half` is `25 basis_point`, with `basis_point: 25`, `percent: 0.25`, `permille: 2.5`. A unit name that two ratio types in scope give different factors reads under each instance's `alias.Type.unit` name (`wide.spread.point`, `narrow.share.point`), and a value in that unit displays in percent.
- **Formatting `as` under `^`**: `lemma format` wrote `(2 as number) ^ 1` as `2 as number ^ 1`, which does not parse. `as` converts a term of a product after its powers, so a conversion under `^` keeps its parentheses.
- **Formatting a text with a backslash**: `lemma format` doubled every backslash in a text literal on each run (`"a\b"` became `"a\\b"`, then `"a\\\\b"`), changing the value. A Lemma text literal has no escapes, so its content is now written as it is.
- **Formatting `not` in the middle of `and` / `or`**: `lemma format` wrote `a and not(b) and c` as `a and not b and c`, which does not parse (a bare `not` takes one operand). A `not` operand another operand follows keeps its call form `not(b)`, also when a long chain wraps.
- **Formatting a comparison inside a comparison**: `lemma format` dropped the parentheses of a comparison that is an operand of another comparison or of `is veto` / `is not veto`. `(a is b) is veto` became `a is b is veto` and `a is (b is true)` became `a is b is true`, which no longer parse. Comparisons do not chain, so those parentheses are kept.
- **`-> with` on a list keyed by something other than a data field**: `items -> key absent -> with name: "Ada"`, where `absent` is no member of the row spec (or is a rule, or a `uses` instance), panicked in planning (`BUG: key field must be row data`). It is now the `-> key` planning error alone, for example `` `-> key` field `absent` is not a member of `item` ``.
- **Explaining a keyed `find` stopped by a missing key**: with explain on, `(items -> key code -> find "c").price` over rows where an earlier row has no `code` panicked in narration (`BUG: narrated cell ... was never evaluated`). The explanation now narrates the list command's arguments only as far as evaluation read them.
- **Explaining a read through a `-> effective` rule pin missing its data**: with explain on, `uses r: rate -> effective chosen` where `chosen` reads missing data `when` panicked (`BUG: narrated cell ... was never evaluated`, or `BUG: missing-data veto on non-promptable path` from the CLI). A rule reading `r.amount` now vetoes with the missing data `when`, and the explanation narrates it.
- **`-> effective` date outside its options rule**: `uses r: rate -> effective when`, where `when` has `-> options allowed` and `allowed` is a rule, used a `when` outside the list to select a version (`r.amount` gave a value while `when` itself vetoed with `'2022-06-01' is not one of the allowed options`). The pin is now checked like any read of `when`, and a read through `r` vetoes with that reason.
- **A row read while it is being evaluated**: a nested row whose `-> with` reads a member of a row still being evaluated (a component reading its parent's `required`, or a list row reading another field of the spec that holds the list) opened a second context for that row and evaluated it again. A row now has one context: the read evaluates the member there, once.
- **Missing data behind a rule reference**: a rule reading another rule whose value came through nested `uses` rows (`rule unit_price: order_total / line.quantity`, with `order_total` reading `line.line_total`) panicked with `BUG: MissingData path … not in missing_data` when both had missing data: the reference cell holds the rule's value, and the row keys that rule found were looked up on the reference cell instead of on the rule's own.
- **Explaining a keyed `find`**: `--explain` on `items -> find wanted`, over an instance list with `-> key`, panicked with `BUG: row field narration … has neither a row context nor carried instance factors`. The row comes from the key index without a context, and a field without dynamic units carries no factors. Such a field now narrates without scales; a dynamic-unit field without either remains a bug.
- **Arithmetic on booleans and text**: `true + false`, `"a" + "b"`, or the sum of two `is not veto` probes passed planning and panicked at evaluation (`BUG: arithmetic Add for "boolean" and "boolean"`). Planning gave any operator on two identical types that type. Only number and ratio types keep their type now; arithmetic on any other type is a planning error (`Cannot apply '+' to boolean and boolean.`).
- **`missing_data` depended on the other requested rules**: a rule's `missing_data` was read from whatever cells the request had evaluated, so it changed with the other rules requested and their order. For `0 unless weight > 5 or distance > 5 then 10 unless express then 20` with `weight` 10, requesting the rule alone listed `express, distance`; requesting it beside a rule reading `weight > 5` listed `express`. Missing data is now read only after the decisions on the rule's live branches are evaluated, in the spec, in `uses` and list rows, and in the owners of deferred bindings, so it depends on the spec, the data and the rule alone: an input a decided branch makes irrelevant is not listed. Options rules are evaluated before their options are read, so `missing_data_options` does not depend on the request either.
- **Per-row literal in a unit sized by a row rule**: `lines -> sum (1 gbp + amount)`, where `gbp` is sized by a rule of the row's spec, panicked with `BUG: scale of unit 'gbp' … read before its scale dependency was evaluated` when nothing had evaluated that rule in the row yet (it did not when other rules of the request had). A per-row literal now evaluates its unit's scale in its row first.
- **Units of a list of a spec**: a list (`data lines: line list`) registered its rows' units for the whole spec, so beside `uses line` a bare `gbp` outside any list argument was ambiguous, and inside a list argument a literal bound the row's unit while an `as` target was ambiguous. A list now imports no units: outside its arguments `gbp` binds the `uses` instance's unit and `lines.money.gbp` the rows'; inside them literals and `as` targets both bind the row's unit first. Converting a value read from a row to an imported unit (`as line.money.gbp`) used that row's scale; it now uses the import's.
- **Ambiguous unit candidates**: a bare unit that reaches more than one instance listed every route to a declaring type, each in two forms. The error now lists one `alias.Type.unit` route per instance: the spec's own route if it has one, otherwise the shortest.
- **Coverage error for an undated consumer**: a spec without an effective date that uses a spec whose versions are all dated printed an empty date (`but no 'tarief' is active at `, `effective_from covering ,`). It now names the dependency's first version: `'regel' has no effective date and the first 'tarief' starts at 2020-01-01`.
- **Returned instance with a wired unset field**: a rule returning a `uses` instance whose field is wired to data its owner leaves unset (`-> with weight: base`, `base` unbound) panicked with `BUG: missing row field … not in missing_data` while publishing the instance. The field is left out of the published members, like an unset field.
- **`uses … -> effective` evaluation data**: a dotted key under a dynamic slot (`t.btw`) panicked with `BUG: dynamic import 't' hop without a selected body`. The value is now held for every body that has the field, including list fields, and the body the pin selects reads it.
- **`uses … -> effective` in a used spec**: a dynamic slot inside an imported spec panicked at evaluation, because only the evaluated spec selected bodies (and nested contexts reused its selection by slot name). Each instance now selects its body from its own pin when it first reads the slot. `missing_data_options` of a field under such a slot (`open.t.code`) lists the options of the body that slot selected, as it does for a static slot.
- **Show of `uses … -> effective`**: Show listed only one body's data, and not the pin. It now lists the data of every body the pin can select and the pin itself, at any depth.
- **Wired scale input read after another scale opened the row**: a nested `uses` row whose context was first entered for one dynamic scale (`usd` via `eur_per_usd`) settled every other data-slot scale of its template (`pack`) before resolving the deferred bindings those scales read. A wired input (`-> with scales.pack_weight: scales.pack_weight`) then vetoed as missing data, depending on alias order. A row scope now resolves the slots its template's local scale targets read before seeding the context.
- **Docs: `uses -> with` bindings are sealed**: `composing_specs.md` said evaluation data for a bound `i.x` replaces the binding, and the reference section on data values said callers may override literal `uses -> with` bindings at evaluation; the engine rejects both as sealed, Show does not list them as Data, and only unbound data can be supplied at evaluate.
- **Boolean cause lines**: boolean data and boolean rule results print `name: true` or `name: false`. Comparisons keep the authored operator (`flag is true`, `type is not purchase`). A not-taken `and` or `or` that is not a rule use-site stays `expression is false`. When the cause line is already `name: value`, the tree shows the rule body under that line instead of a second header.
- **Dropped measure scale**: a unit scale rule whose conversion already failed is skipped when checking the scale target's type, so load returns that conversion error. Another spec that `uses` the broken spec reports the same error.
- **Missing reference behind a `uses` row binding**: a rule bound into an imported list row (`uses label: part -> with price: label_price`) that fails to resolve now reports its planning error. The Show graph kept an edge to the dropped rule and planning panicked with `BUG: Show edge ... leaves the Show rules`.

## [0.11.3] - 2026-11-15

Instance-list slots on `uses -> with` accept one list-typed data or rule reference, the same wiring as scalar `-> with y: p.doubled`. Bare local `uses` aliases still copy rows. Contributors use `nix develop -i` (ignore host env) for the full toolchain. Maven builds and ships for JDK 26+; the NuGet package targets `net10.0` (usable from .NET 11+).

### Changed

- **Nix flake**: `nix develop -i` with a small `-k` keep-list is required so the shell does not inherit host/agent env. The flake supplies Rust (from `rust-toolchain.toml`, wasm32 + linked nightly via rustup), cargo-nextest, cargo-deny, cargo-fuzz, cargo-llvm-cov, wasm-pack **0.15.1**, `uniffi-bindgen-cs` `v0.11.0+v0.31.0`, Node 24, Elixir/Hex/rebar3, Temurin JDK 26, .NET 10 SDK, and git. `CARGO_HOME` / `RUSTUP_HOME` live under `~/.cache/lemma-*` so Cargo plugins are not taken from `~/.cargo/bin`. `AGENTS.md` and the README Contributing section document the keep-list.
- **Optional pre-push hook**: `git config core.hooksPath .githooks` runs `nix develop -i … -c cargo precommit` before every push (opt-in per clone; no skip env).
- **[breaking] Maven JDK 26+**: `maven.compiler.release` is 26; consumers need JDK 26+. Process flags live in `.mvn/jvm.config` (`--enable-native-access=ALL-UNNAMED`, `--sun-misc-unsafe-memory-access=allow`, `--enable-final-field-mutation=ALL-UNNAMED`); Surefire forks get native access via `argLine`.
- **NuGet `net10.0`**: package and tests target .NET 10 (final SDK in nixpkgs). Apps on .NET 11+ can still reference the package.
- **cargo-deny 0.20**: CI pin `0.20.2`; xtask runs `cargo-deny` on `PATH` with top-level `--config` (not `cargo deny`, which prefers `$CARGO_HOME/bin`).

### Fixed

- **`uses -> with` list slots from list-typed references**: `-> with rows: catalog.rows` (list-valued rule) and `-> with items: holder.items` (data list) seal the slot via `BindingValue::Reference` / deferred resolution. Comma-separated local `uses` aliases keep copy semantics. Wrong row Spec is a planning Error; evaluation data cannot override a wired list.
- **Maven warning gate on JDK 26+**: Maven Wrapper 3.9.16; JNI `System.load` goes through one `@SuppressWarnings("restricted")` helper; `maven-jar-plugin` `forceCreation` so a second `verify` does not shade an already-shaded jar and emit overlapping-resource `[WARNING]` lines.

## [0.11.2] - 2026-11-12

`--explain` lists both premises when a full `or` holds false. Irrational `^` uses the documented 28dp Decimal fallback for general exponents, not only square roots. Compound units may combine multiple distinct dynamic scales.

### Fixed

- **`--explain` identity `or`**: when the full authored `or` is false (neither operand absorbs), both walked operands appear as premises instead of short-circuit children.
- **Irrational `^` fallback**: non-exact powers such as `1.04 ^ (28 / 365)` and `1.04 ^ (1 / 3)` use the documented `Decimal::MAX_SCALE` (28dp) approximation, not only square roots. Exact ℚ powers are unchanged. Negative base with a non-integer exponent still vetoes.
- **rustix 1.1.6**: clears RUSTSEC-2026-0486 (unsound zero-length xattr buffer) so `cargo deny` passes.
- **Docker image CA store**: scratch image includes `/etc/ssl/certs/ca-certificates.crt` so `lemma mcp` / `lemma mcp --http` no longer panics at startup with `No CA certificates were loaded from the system`.
- **Multi-dynamic compound units**: a compound may combine distinct dynamic bases (`usd/pack`). Effective scale is `coefficient * Π settled(t_i)^e_i`. The MeasureUnit wire drops singular `reference` / `scale_exponent` for `scale_factors: [(path, exponent)]` plus optional `factor` coefficient (required when `scale_factors` is empty).

## [0.11.1] - 2026-11-10

Dynamic measure units work through `uses` and in compounds; OpenAPI /docs and interactive prompts keep list and measure inputs usable; `--explain` expands deferred rule wires.

### Fixed

- **Explain after identity elim** (`x * 1`, `x + 0`, `x / 1`, `x ^ 1`): the data binding slot stays on the origin-free DataPath leaf, so exhaustive eval still visits the fold pre-image and narration no longer panics on the eliminated literal.
- **Formatter wraps long `uses -> with` reference lists** at `MAX_COLS`, with the same trailing-comma / deeper-indent layout as value-list comma continuations.
- **OrderedDispatch expression scrutinees keep gated inputs**: unbound `unless 5 * x > 3 then y` (also `+`, `-`, `/`, `^`, `-x`, `abs`, `-> floor`, mirrored `3 < …`) lists `x` and `y` on `missing_data` until the condition decides; bare / `is` / `in` / `and` parity unchanged. A definitive scrutinee Computation veto still settles without asking for the then-arm.
- **Dynamic measure unit factors**: a unit factor is set per instance (`uses` alias or list row), never shared. Write, convert, read, and display through `uses` like a literal unit; a value from a row keeps that row's factors, and values combined across rows keep only agreed factors. Dynamic units may appear in compound expressions (`gbp/kilogram`, `0.001 gbp/kilogram`) and in `minimum`, `maximum`, `suggest`, and `option`. The MeasureUnit wire may carry `reference` alone, or `reference` plus a constant `factor` coefficient (and optional `scale_exponent`) for compounds that inherit a dynamic base. A measure with no expressible unit vetoes.
- **OpenAPI `/docs` kept list inputs**: evaluate bodies with a list no longer advertise `application/x-www-form-urlencoded`. Form cannot carry lists, and the old form schema dropped every array property, so Scalar's default tab hid inputs such as `ingredient.componenten`. Those operations document JSON only.
- **OpenAPI `x-disabled: false`** on `rules`, `Accept-Datetime`, and `x-explain`: Scalar leaves optional params off by default, so Try Request showed filled examples but sent neither `?rules=` nor the datetime header.
- **Interactive measure/ratio**: one magnitude+unit prompt (Tab switches focus, arrows change unit, help stays visible) instead of Select-then-Text.
- **`lemma server --help`**: drop stale `/{spec}/{rules}` routes. Rule selection is `POST /{spec}?rules=a,b` only (as in OpenAPI and `cli.md`).
- **`--explain` deferred `uses -> with` rule wires**: a slot bound to another rule narrates as `RuleRef` to that rule (including root-local and cross-instance wires, and through cycles such as a deferred pin that reads back into the same instance).
- **LSP `-> with` field values**: bare instance names after the colon are `reference` tokens (literals stay `dataBody`).

## [0.11.0] - 2026-11-06

Lists are `data`, `uses` bindings are sealed, `or` joins `and`, `->` binds below arithmetic, rounding is postfix-only, measure units can take a number scale, and `uses` can pin dynamically with `-> effective`.

### Added

- **`or` operator**: binds looser than `and`; a `true` operand decides wherever it appears. Works in call-form predicates: `fares -> where(> 5 or is 3)`.
- **Rounding**: `x -> round` rounds a number to an integer; `price -> round 0.05 eur`, `duration -> ceil 15 minute` and `x -> floor 0.01` round to a step. The step is a positive literal of the same kind, the result has the step's unit, and an exact half goes away from zero.
- **Options on any type**: `-> option` / `-> options` constrain measures, numbers, ratios, booleans, dates and list elements, or name a list-valued rule. Results carry `missing_data_options`.
- **Sealed list slots from aliases**: `uses mix: node -> with children: left, right`.
- **Dotted list patches** in evaluate data: `{"staff.2.salary": "8000 eur"}`.
- **Show**: `x-lemma-row-field-needed-by-rules` names the row fields that parent rules need.
- **Dynamic measure unit scales**: `-> unit gbp: rate` where `rate` is number `data` or a `rule`. Scales evaluate before every rule that holds a value of that measure. Unbound scale data is missing data, a vetoing scale passes through, and a non-positive scale vetoes. Each `uses` instance and each list row keeps its own scale. An importing spec cannot write or convert to that unit (planning error); a value whose only units are dynamic is a veto there. Dynamic units cannot appear in compound unit expressions, or in `minimum`, `maximum`, `suggest`, or `option`. `ratio` units stay literal-only. The MeasureUnit wire carries exactly one of `factor` or `reference`.
- **`uses … -> effective <date>`**: a local date or datetime `data` or `rule` selects the dependency body at evaluation. Dependency version dates do not split the consumer. Option sets may differ across versions; other interface drift is still a planning error. Do not combine with a trailing literal pin. If no version is active at the pin instant, evaluation vetoes.
- **Plan IR**: `Engine::plan` and the execution-plan normal-form types (`ExecutionPlan`, `NormalForm`, `EvaluateData`, arithmetic/comparison operations, dispatch regions, piecewise decisions) are public on `lemma-engine`.

### Changed

- **[breaking] Instance lists are `data`**: `uses employee` then `data staff: employee list`. A sealed catalog is a list-valued rule.
- **[breaking] `uses -> with` is sealed**: evaluate data for those slots is a request error.
- **[breaking] `->` binds below `+ - * / mod ^ as`** and above comparisons, `in`, `not`, `and`, `or`. Write `own_cost + (parts -> sum cost)`.
- **[breaking] Prefix `round`, `floor`, `ceil` are removed**: write `x -> round`, or `x -> round 0.05 eur` for a measure or ratio. An exact half goes away from zero.
- **[breaking] `decimals` is number only.** Results no longer pad zeros: `0 eur`, not `0.00 eur`.
- **[breaking] `mod` takes numbers only.**
- **[breaking] `or` and `that` are reserved names.**
- **[breaking] Show.rules and rule selection are this spec's own rules only**: `x-lemma-rules` / `--rules` / `?rules=` / SDK `rules` no longer include or accept reachable `uses` import keys (`child.y`, `src.computed`). Nested data keys and `x-lemma-needed-by-rules` naming local parents stay. Branch Rule leaves may still name imports; follow those via `show` on the imported spec. Public `depends_on_rules` lists local catalog keys only.
- **[breaking] Show/OpenAPI omit number/measure/ratio `pattern`**: those inputs stay plain strings; the engine validates on evaluate. Boolean text still has its short `pattern`. Date inputs are `oneOf` `date` | `date-time`; time inputs use `format: time`. `ShowConversionTarget` type arms are boolean, measure, number, ratio, date and time only (no ranges or text).
- **Quantity powers land on a declared unit**: `2 meter ^ 2` is `4 square_meter`.
- **Large list workspaces are faster**: the enterprise logistics benchmark loads in 1.6 s (was 2.7 s) and evaluates in 9 ms (was 666 ms).
- **OpenAPI**: `Accept-Datetime` documents Lemma date forms (year through datetime) as a plain string. Spec tags use the spec commentary when present. `/docs` serves a Lemma favicon and a refreshed Scalar bundle.

### Removed

- **[breaking] Engine binary snapshots**: `snapshot` / `from_snapshot` in Rust, npm, Maven, Hex and NuGet. Load sources instead.
- **[breaking] `ErrorKind::Inversion`**: leftover inversion error kind and `Error::Inversion` variant. Unsupported invert cases live outside this crate.

### Fixed

- `--explain` no longer panics on a named import whose list reduces over a row rule.
- Self-list rollups, row-bound `uses` values and cross-scope row field reads no longer panic or report false cycles.
- The interactive ratio prompt requires a unit.
- Interactive ratio and measure prompts validate against the selected unit’s bounds (for example `100` is allowed for `percent` when the maximum is `100%`).
- Interactive follows the live `missing_data` frontier: a settled Computation clears sibling keys that cannot un-veto, and no longer blocks later prompts for other unsettled rules.
- Row-bound fields resolve after a pass that skipped them: a later filtered or full sum over a rule-bound row field no longer sees an empty slot left by an earlier selected rule.

## [0.10.2] - 2026-10-15

Compound unit planning: same-family scale units and imported compound units of measure.

### Fixed

- **Same-family scale units on extensions**: after `uses lemma units`, `data worktime: units.duration -> unit workday: 8 hour` plans. Resolve expands the factor through `hour` and stores `workday` as a simple identity unit. Bare `hour` still binds `duration`; `as workday` / `as hour` convert in family.
- **Imported compound measure factors**: typed `data rate: dimensions.wage_rate` keeps the defining conversion factor, so `14.80 eur_per_hour * 8 hour` is `118.40 eur` (was off by 3600). Additive units on the import still resolve once.

## [0.10.1] - 2026-10-15

VS Code publish and highlighting, .NET NuGet SDK, overridable `uses` wire bindings, and clearer `--explain` narration.

### Added

- **VS Code extension publishes on release again**: Marketplace and Open VSX jobs run after a successful release when the version changed.
- **.NET NuGet SDK (`Lemmabase.Lemma.Engine`)**: UniFFI `lemma_dotnet` native, C# host over serde JSON, `dotnet test` in precommit, and NuGet.org publish on release (OIDC login).

### Changed

- **[breaking] Reference `-> with` on `uses` is overridable again**: evaluate data for a nested key bound by `uses i: inner -> with x: base` (or a rule) overrides the wire, like a literal default. Show lists the nested key as optional (`x-lemma-value.reference` names the wire source).
- **VS Code / TextMate highlighting matches current Lemma**: case-insensitive keywords; `mod`, `%%`, `as`, `range`, `trait`, and `...`; fractional seconds on date/time literals; obsolete `[...]` type-annotation coloring and `==` / `!=` scopes removed; `[]` auto-close dropped from language config.
- **`--explain` narration is tighter**: held `and` / `is` causes stop at rule refs and omit restated data-vs-literal bindings; not-taken `is` keeps the actual value; imported rule bodies show the underlying expression.
- **Show `description` is author help only**: text, date, and time properties no longer append engine format notes.
- **CI fuzz budget is 5 minutes**: `cargo precommit --fuzz` splits 5 minutes across `engine/fuzz` targets (was 30).

## [0.10.0] - 2026-10-13

Lists, Show as a JSON Schema for evaluation data, exact-arithmetic hardening, and the `run` API has been renamed to `evaluate`.

### Fixed

- **Interactive enter-own items on a declared instance list**: choosing "Enter my own items" after defaults no longer re-asks to replace those defaults (or bail with `field of a default item`). New rows prompt fields from the row Show, including specs whose fields live only in Types.
- **Bare `in past` / `in future` before the next declaration**: a rule body ending in `event_date in past` (no offset) no longer requires parentheses when the next token is `rule` / `data` / `uses` / `meta` / `spec`. Fixes `lemma format` round-trip that dropped those parens.

### Changed

- **`lemma format` rewrites `` ```lemma `` fences** in `.md` / `.txt` (same canonical layout as `.lemma` files). `` ```lemma-skip `` is unchanged. `--check` covers docs too; CI asserts repo fences stay formatted.
- **Evaluate is the canonical verb**: `lemma evaluate`, `Engine::evaluate`, SDK `evaluate`, MCP tool `evaluate`. User phrasing **ask Lemma** means evaluate.
- **[breaking] `%` is percent-only**: infix `%` modulo is removed. `value % 7` and `7 % 3` are parse errors; the message points to `mod`. `50%` is still the percent literal.
- **[breaking] `mod` is the remainder operator, floored**: `a mod b = a - b * floor(a / b)`, so the result takes the divisor's sign (`-7 mod 3` = `2`, `7 mod -3` = `-2`). Previous `%` truncated toward zero. `mod` is a reserved keyword.
- **[breaking] `is`, `past`, `future`, `permille` and `mod` are reserved**: they cannot be data, rule, spec, alias or unit names.
- **Numbers are capped at 32,768 bits**: the numerator and the denominator of every operator result (`+`, `-`, `*`, `/`, `%`, `^`) hold at most 32,768 bits each. A larger result vetoes with `numeric result exceeds the maximum of 32768 bits`; a power that provably exceeds the cap vetoes before it is computed. Integer exponents and root degrees of any size are accepted (the `overflow` veto for exponents beyond `i32` and root degrees beyond `u32` is gone). See [precision.md](cli/documentation/learn/precision.md).
- **[breaking] Constant number expressions that cannot be computed are planning Errors**: a constant beyond the cap (`2 ^ 32768`, `2 ^ 32767 * 2`) no longer loads, like `1 / 0`. Only irrational constants (`2 ^ 0.5`) are left to evaluation, which approximates them.
- **[breaking] Unit exponents are limited to 64**: written exponents (`meter^65`), compound units of compound units, and measure products whose combined unit exceeds 64 in any dimension are planning Errors.
- **[breaking] Show chains are n-ary**: `and` is `{"type":"and","operands":[...]}` (was binary `left`/`right`). Arithmetic is `{"type":"arithmetic","first":...,"steps":[{"op":...,"operand":...}]}` (was binary `op`/`left`/`right`). A chain of any length is one node, so Show no longer nests one level per operator. npm `ShowArithmeticStep` is exported.
- **[breaking] `max_normal_form_depth` is removed**: expressions live in flat id tables and every walk is iterative, so no normal-form nesting limit applies. Remove the key from `ResourceLimits` overrides on every surface (`apply` rejects it). `max_normalized_expression_nodes` and `max_expression_depth` remain.
- **[breaking] No unit rows on ranges**: `measure range` and `ratio range` reject `-> unit` (planning Error). Declare units on a `measure` or `ratio` type and write `data band: <type> range`. Units of a range come from its element type.
- **`Response.rows` / `SpecResult` member maps keep plan order**: `data` and `rules` on `RowResult` and nested `SpecResult` are `IndexMap` (declaration / plan rule order). Was `BTreeMap` (alphabetical keys in JSON).
- **Row `$defs` `x-lemma-needed-by-rules` are parent consumers**: instance-list row properties list `x-lemma-rules` keys that transitively need that field through the parent list (same normalize / rule-ref semantics as top-level `Show.data`). Empty means not needed by remaining rules — clients can omit unused columns from intake. Live `missing_data` unchanged.
- **Builtin `percent` / `permille` are primitive ratio units**: bare `%` / `percent` / `%%` / `permille` always bind `PrimitiveRatio` (never ambiguous with named ratio fields). Named types keep them on their unit lists for `Type.unit`. `as percent` / `as permille` always; `as` into a uniquely in-scope custom ratio unit (e.g. `basis_points`) works from any ratio. Named types no longer displace the primitive owner.
- **[breaking] Show `type` is stripped `ShowPropertyType`**: Java/Hex no longer reassemble a full `LemmaType` with invented empty `help` / `options`. `ShowData.type` is the wire `x-lemma-type` (npm `ShowPropertyType`); help / text options / length stay on the property schema (`description`, `enum`, `minLength` / `maxLength`). Java exposes typed `ShowPropertyType` / `ShowPropertyElementType`.
- **[breaking] Imported types need the alias**: write `data weight: lu.mass`, not bare `mass`. A bare name that an import declares is a planning Error naming the qualified form(s).
- **[breaking] Unit paths follow imports**: owners carry an `import_path`; bare units chain through each import's full unit scope. `alias.unit` / `alias.Type.unit` / nested paths resolve as that spec sees them; `Type.unit` is for local types only. Ambiguous bare names list path-qualified forms.
- **[breaking] Unit families are versioned**: `TypeFamily` includes the declaring spec's `effective_from`. Values from two pins of different versions do not mix; display is `pricing 2024-01-01.money` when dated. Interface drift compares structure with version erased (`same_interface`).
- **[breaking] Show Types + inputs-only Data**: `Show.types` / `x-lemma-types` lists local data declarations; `Show.data` / `properties` lists only inputs rules need (`needed_by_rules` non-empty). Text `Types:` section after Meta. npm / Java `types()` / Hex `Lemma.Show.types/1`.
- **[breaking] Text-key lists need not cover every option**: source rows with a key field that has options no longer require a row for each option (or combination). Options still constrain legal key values; `find` for a missing option vetoes.
- **Conversion explanation Rule steps use declared factors**: each non-reference unit is stated against the type's reference unit (`1 gram is 0.001 kilogram`, `1 usd is 0.84 eur`). One endpoint vs reference yields one line; both non-reference yields two (source then target). Identity conversions omit Rule steps. No source→target reciprocal.
- **[breaking] Explanations share a `rules` table**: each `results.<rule>.explanation` root stays `"type":"rule"` and gains `rules` (reachable narrated bodies, dense `id` from 0 in first-reach order). Nested rule uses are `"type":"rule_ref"` (`id`, `name`, `result`) instead of nested `"type":"rule"` trees. List command narration adds `"type":"row"` and `"type":"filter"`; ASCII expands a rule id once and later uses print `(see above)`, with row-local names under connector-less row labels.
- **Formatter**: one blank line between data and rules (`lemma format`; was two). Specs still get two blank lines between them.
- **Units qualify when ambiguous**: independent types may declare the same unit name again, locally or through imports (a local `kilogram` beside `uses lemma units`). A bare use of a name with several declarers in scope is a planning error listing the qualified forms (`bag.kilogram`, `units.mass.kilogram`); compound unit factors follow the same rule. Types of one family must still give a shared unit name the same value.
- **Unit families are per declaring spec**: same-named root types in different specs (`pricing.money`, `shop.money`) are distinct families; their values do not add or convert into each other.
- **[breaking] `decomposition` keys name the declaring spec**: a family dimension is `<spec>.<type>` (`a.money`, `b.money`), with the repository first when there is one (`lemma units.mass`, `@acme/catalog item.money`); `duration` and `calendar` stay bare. Applies to `x-lemma-type`, `rule_type` and unit entries on every surface. Two same-named families in one compound type no longer panic Show.
- **[breaking] Spec identities display as `<repo> <spec>`**: row schema titles and messages write `@acme/catalog item` (was `@acme/catalog/item`), matching `uses` syntax.
- **[breaking] Range type `kind` is snake_case**: LemmaType / TypeSpecification / `x-lemma-type` use `number_range`, `ratio_range`, `date_range`, `time_range`, `measure_range` (were `numberrange`, …). Old concatenated tags are invalid.
- **[breaking] `-> fill` is removed**: committed values use `-> with`. `fill` is an unknown data command.
- **[breaking] Standalone `with alias.field: value` is a parse error**: nest under `uses alias: spec -> with field: value`.
- **[breaking] Comma is only a list separator**: `1,000` is a parse error (write `1_000`). `-> options` is comma-separated (`-> options "a", "b"`). Several `-> with` field pairs on one line are comma-separated (`-> with qty: 3, sku: "latte"`). Space-separated options or field pairs are a parse error. Extra items after a single-value command (`-> minimum 5 6`) are a parse error.
- **[breaking] Run data is a typed tree**: `Engine::run` takes `IndexMap<String, RunDataValue>` (`Literal | Boolean | Map | List`; `Map` is an `IndexMap` too, `lemma::IndexMap` is re-exported). Keys resolve in caller order: with several bad keys or row fields, the first one given is reported. `max_data_value_bytes` applies to each value-list item, not the list total. JSON numbers, JS `number`, Java `Float`/`Double`, and Elixir floats are request errors (`pass as string: "84"`). Exact native numbers (JS `bigint`, Java integers/`BigDecimal`, Elixir integers) stay. Multi-key unit maps are request errors; a single-unit map (`{"eur": "84"}`) binds measure/ratio data. An object or array on a `uses` alias key is a request error (use dotted keys). Keys differing only in case are request errors at every depth. Run-data rejections are request `EngineError`s with `related_data` on every surface: WASM throws the object (was a string), Hex returns `{:error, error}` (was a raise). Elixir integers of any size are exact; atoms other than `true` / `false` / `nil` are rejected (were coerced to text). Java map keys must be `String`; nested Java `null` map values are omitted.
- **[breaking] Prefix operators and `not` take one operand or parentheses**: `floor x + 1` is a parse error; write `floor(x) + 1` or `floor(x + 1)`. The same holds for `sqrt`, `round`, `abs`, ..., `lower`, `upper` and `not` (`not x > 3` becomes `not(x > 3)`, `not a and b` becomes `not(a) and b`). A bare argument cannot start with a sign (`abs(-1)`). `floor x`, `not express` and `floor abs x` stay valid. The formatter writes `floor(x) + 1` instead of `floor x + 1`. The quality check no longer flags `not(x) and y`.
- **[breaking] HTTP `GET /{spec}` rejects query parameters**: GET only shows the interface; `?x=42` was silently ignored and is now a 400. POST data as a JSON or form body to evaluate.
- **[breaking] List keywords are reserved**: `list`, `key`, `find`, `first`, `last`, `sum`, `avg`, `product`, `count`, `min`, `max`, `any`, `all`, `where`, `sort`, `top`, `asc`, `desc` (any case) cannot be data, rule, spec, alias or unit names.
- **[breaking] `SpecResult.path` is required**: a spec-valued result lists each `uses` hop (`{uses, repository?, spec}`). Java `SpecResult.path()`, npm `SpecResult.path`.
- **[breaking] `RuleResult::is_missing_data` includes missing row fields** (`VetoType::MissingRowData`, keys such as `lines.2.qty`).
- **[breaking] Show is a JSON Schema for the run data**: `lemma show --json`, HTTP `GET /{spec}`, MCP `show`, WASM, Java and Hex return a Draft 2020-12 JSON Schema; validate a run-data payload against it as is. `title` is the spec name, `description` its commentary, `properties` one entry per input key (dotted keys included), `required` the sorted inputs a rule needs that have no value, `$defs` the instance-list row schemas (`LemmaRow_*`, injective names). Properties carry `type`, `pattern` (number, measure and ratio literals), `enum`, `minLength` / `maxLength`, `description` (help), `default` (spec value), `examples` (the `-> suggest` hint), `items` and `maxItems`. Lemma metadata moves under `x-lemma-*`: `x-lemma-type` (help and text options/length are stated by the standard keywords instead), `x-lemma-path`, `x-lemma-needed-by-rules`, `x-lemma-value`, `x-lemma-suggestion`, and per document `x-lemma-repository`, `x-lemma-effective-from` / `-to`, `x-lemma-start-line`, `x-lemma-source-type`, `x-lemma-meta`, `x-lemma-rules`. `api::Show` / `api::ShowData` are replaced by `api::show_document`. npm `Show` / `ShowProperty` / `ShowRowSchema`; Java `Show` reads the document (`data()`, `required()`, `rows()`, `json()`; `ShowData.type()` is stripped `ShowPropertyType`); Hex `Lemma.Show.from_map/1` likewise (`required`, `rows` as `Lemma.ShowRow`, `schema`; `type` is raw `x-lemma-type`). Show no longer lists temporal versions: Java `Show.versions()` / `Show.ShowVersion` and Hex `Lemma.Show.versions` / `Lemma.ShowVersion` are removed; `specs` lists loaded versions.
- **[breaking] OpenAPI request bodies come from the Show document**: the GET response is `$ref` to `#/components/schemas/Show` (the `api.v1.json` `$defs/Show` object, without the JSON Schema metaschema `allOf`). The POST JSON body is the document's `properties` and `required` (`additionalProperties: false`), row components are its `$defs`. A suggestion is `examples` (was `default`); a spec value is `default`, measure and ratio literals keep their unit (`"10 eur"`, was `"10"`). Dotted `uses` keys are top-level properties. Number inputs have a literal `pattern`.
- **[breaking] `list` operation renamed to `specs`**: `list` now only means the language list type. `lemma list` is `lemma specs`; `Engine::list()` is `Engine::specs()`; npm `engine.specs()`, Java `Engine.specs()`, Hex `Lemma.specs/1`; MCP tool `list` is `specs` (Hex `Lemma.Mcp.specs/2`); OpenAPI `GET /` operationId `specs`. Types: `ListedSpec` is `SpecVersion`, `ResolvedRepository` is `Repository` (Rust, npm, Java, `api.v1.json`). No aliases.
- **[breaking] CLI `--prefix` is `--path`**: workspace directory or `.lemma` file. No alias.
- **[breaking] `lemma specs` lists local specs and their `uses`**: default text/JSON is workspace (and other local `repo`) specs; each version lists `dependencies` (the `uses` targets). `lemma specs --all` (MCP `all: true`) is every loaded repository including lemma and lemma_deps, without nested uses. HTTP `GET /` stays the full catalog (`lemma specs --all --json`).
- **[breaking] `lemma specs` text lists each temporal version**: one line per `SpecVersion` with the same `from...to` window as `lemma show`. Duplicate names are one line each. JSON unchanged.
- **[breaking] Slots bound to data or a rule are wiring**: run data for a slot bound by `uses i: inner -> with x: base` (or `x: src.total`) is a request error (`data 'i.x' is bound to 'base' by the spec and cannot be supplied`); it was silently overridden. Slots bound to a value (`-> with x: 42`) stay overridable defaults.

### Added

- **`cargo benchmarks engine` external-catalog logistics ladder**: same 1050 / 6300 / 18900 / 126000 rate-cell rungs with empty keyed lists in source and catalog rows as JSON run data (`logistics_external` bench). Report section "Snapshot / eval (logistics ladder, external catalog)" covers skeleton load / snapshot / restore plus eval median (JSON parse + `run` to `cheapest`).
- **Interactive list rows**: `lemma run -i` prompts instance lists the selected rules need. Declared rows: keep / clear / enter own (no row dump). Empty lists: add an item. Labels are breadcrumbs (`items › item 1 › processing`), not dotted keys. Nested lists on a new row follow the same steps. A missing field on kept defaults offers enter-own.
- **Lists**: `data fares: money list` (value rows) and `uses staff: employee list` (instance rows; the row spec's `data` are columns, its rules computed per row). Rows are added with `-> with`, comma-separated values or `field: value` pairs. A list without rows is empty, never missing data. `-> key field, ...` identifies instance rows by fields (range fields match by containment); otherwise rows are numbered `1` to `n`. Duplicate source keys and overlapping range keys are planning errors; an invalid option on a key field is a planning error (source) or vetoes the list (run data); `find` for a missing option vetoes. `list` follows a pinned spec reference (`uses brackets: tax_bracket 2024 list`).
- **List commands** in rule expressions: `find`, `first`, `last`, `sum`, `avg`, `product`, `min`, `max`, `count`, `any`, `all`, `where`, `sort ... asc|desc`, `top n`, `with`. Bare form for one operand, call form otherwise (`lines -> sum(qty * price)`); `->` binds tighter than operators. `(expr).field` reads a member of a parenthesised row. Empty `sum` / `count` are 0, `any` false, `all` true; `avg`, `product`, `min`, `max`, `first`, `last` and an unmatched `find` veto.
- **Self-lists**: `uses components: part list` inside `spec part` builds trees from run data; rules recurse through child rows and evaluate bottom-up.
- **List run data**: one key, one array that replaces every source row (strings for value lists, row objects keyed by row data names). `name=value`, form bodies, per-row keys (`staff.2.salary`) and `null` / `nil` / `undefined` list items (`list item 2 is null`) are request errors; `null` object values stay omitted. New limits `max_list_rows` (1024), `max_list_depth` (32), `max_list_nodes` (4096), checked when run data is bound.
- **Row and list results**: a list-valued result carries `list`; a row-valued result carries `row` (`spec`, `effective`, `instance`, `index`). `Response.rows` holds each referenced row once with its `data` and `rules`; `index` points into it. Missing row fields are reported by row number (`menu.2.price`).
- **Show and OpenAPI**: types gain `kind: "list"` (`element`, `key`: `"numbered"` or `{"fields": [...]}`); show expressions gain `member`, `row_field`, `row_value`, `row_field_value` and `list_command`. OpenAPI emits list data as an array of a row component (`LemmaRow_*`, recursive `$ref` for self-lists, fields of the row spec's `uses` included) and the response gains `rows`; lists are never form fields. An instance list with source rows has an `x-lemma-value` whose `list` items, in row order, carry the `fields` the row sets; a row field that references data carries `"reference"` (the input key) instead of a typed value. `default` is omitted when any field is a reference (a partial default would replace source rows and drop those bindings); otherwise `default` is row objects of the literal fields.
- **SDKs**: Java `LemmaType.ListType`, `RuleResult.Row` / `ListResult`, `RuleResultValue.Row` / `ListValue` / `SourceRow` / `Reference`, `Response.rows()`; npm `RowReference`, `RowResult`, `RuleResultValue.row` / `list` / `fields` / `reference`, `Response.rows`; Hex `RuleResult.row` / `list`, `Response.rows`.
- **`Engine::show_spec`**: Show for a resolved `SpecIdentity` (now exported).
- **MCP `text` argument**: `specs`, `show` and `check` take `text: true` for the human-readable view (`specs` and `show` as `lemma specs` / `lemma show` print them, `check` one recommendation per line or `No recommendations.`). `specs` also takes `all: true` (`lemma specs --all`). Default stays JSON; a non-boolean `text` or `all` is an invalid-arguments error. `lemma::format_repositories` is the `lemma specs` text formatter.
- **`lemma run <spec> -`**: read a JSON data object from stdin (`cat order.json | lemma run pricing -`) through the same boundary as HTTP POST and MCP. Combines with `name=value`; a key given twice is an error. With `-i`, stdin/`name=value` keys are already bound and not prompted. Without `-`, stdin is not read.

### Fixed

- **Errors in an imported spec are reported once**: a planning error in spec `production` was repeated as `In spec 'manufacturing': …` (same location) for every spec that imports it. It now appears once, attributed to the spec it arose in.
- **Schema regeneration test no longer races**: `engine/tests/api_schema.rs` runs `cargo run -p xtask -- schema --check` (compare, never write) instead of rewriting `api.v1.json` while sibling tests read it.
- **Deep host data no longer overflows the stack**: run data nested at any depth from Maven, Hex, npm, JSON, or the CLI is walked and dropped iteratively. `RunDataValue` clone, debug, equality and drop no longer recurse. `recursion-check` (xtask) runs in precommit over engine, LSP, CLI, the Maven and Hex native crates, and OpenAPI.
- **Nested wrong-shape run data**: a list item of the wrong shape at any depth (e.g. `true` or `[["1 eur"]]` in a `money list`) is a request Error naming the data key, not a process panic. Literal items nested under a list type are request Errors too.
- **`atan` near `|x| = 1` no longer hangs**: argument reduction to `|y| <= √2−1` before the series. `atan(1)`, `atan(-1)`, and `asin` / `acos` near `±√2/2` return in bounded time.
- **`tan` at 28 digits**: computed as `sin / cos`. The previous polynomial was accurate to about 1e-9. Vetoes where `cos` is exactly zero. See [precision.md](cli/documentation/learn/precision.md).
- **Edited instance-list keys replan**: changing `-> key`, a row value, or an element field in the same engine no longer aborts with `interned list key mismatch`, and no longer keeps stale row values. Rows that reference a removed element field or repeat a key are planning Errors, not an evaluation abort or a silently dropped row. Committed list bodies are seeded only for owners the pass does not rebuild.
- **Cross-version unit family mix**: pinned imports of two versions of the same measure no longer share one family (was a silent wrong value). Unit owners match by path identity, not bare parent name.
- **`show --json` serializes measure decomposition as string keys** (`{"pricing.money": 1}`). Domain vectors are keyed by `Dimension`; JSON requires string keys, so Show panicked on every measure type.
- **OpenAPI GET show schema is local**: `#/components/schemas/Show` hoisted from `api.v1.json` (no JSON Schema metaschema `$ref`). Scalar `/docs` no longer waits on an external schema URL.
- **`api.v1.json` `$id` is the GitHub schema URL**: `https://github.com/lemma/lemma/blob/main/engine/schemas/api.v1.json`.
- **Custom ratio unit results display in that unit**: `500 basis_points` displays as `500 basis_points` (was `0.05 basis_points`). Percent and permille no longer fall back to the raw ratio on overflow.
- **Named range over an element with `suggest` / `with`**: `data band: price range` no longer fails planning with a `BUG:` validation error; the range does not inherit the element's scalar value.
- **`and` is order-independent**: a `false` operand decides `and` whatever the other operands are. A missing or vetoed left operand no longer hides a `false` on the right (`flag and (1 > 2)` is `false`, was missing data on `flag`). Folded and unfolded forms agree on value, veto, and missing data. `and` explanations narrate every operand the walk visits, up to the first false conjunct, which decides the cause.
- **OrderedDispatch conjunctive LUTs with non-foldable residuals no longer panic**: a residual above the winning key (`unless flag_c and model is "c"`) evaluates the decided region only; the walk and narration agree with the dispatch.
- **Negative timezone offsets keep their sign**: `-03:30` was treated as `-02:30`, `-00:30` displayed and behaved as `+00:30`, and `-03:30` ordered after `-03:00`. Offsets are one signed minute count.
- **Values near 2^127 are exact**: magnitudes in [2^127, 2^128) wrapped to negative, so `2 ^ 127 > 0` was `false` and `2 ^ 32767 / 2 ^ 32766` was `-2`. An intermediate of exactly `-2^127` no longer vetoes with `out of memory`.
- **Fraction arithmetic does less gcd work**: powers of a fraction need no reduction, products and quotients cancel across operands first, and gcd is binary, so powers and products of large fractions take less time.
- **Panics reachable from user input are errors or vetoes**: a time value whose first character is multibyte, a corrupt engine snapshot, and a registry response without a pending fetch no longer panic. Release builds keep integer overflow checks.

## [0.9.12] - 2026-10-03

Rules can return a spec instance, ranges get `lower` / `upper`, and unpinned `uses` only checks what the consumer reads.

### Added

- **Spec-valued rules**: a rule may return a `uses` alias (`rule top_bracket: basic unless high_income then higher`); `top_bracket.rate` reads the chosen instance. Every branch must be the same spec and resolved version. Arithmetic, comparison, and `-> with` reject a spec instance; `is veto` is allowed. Results carry `spec`: repository, spec name, effective date, instance path, every data value as run-data text, and every rule result. Running that spec with those values at the same instant reproduces the rules. Types gain `kind: "spec"`; `show` expressions gain `spec_member`.
- **Range endpoints**: prefix operators `lower` / `upper` return the included / excluded end of a range, keeping the endpoint's unit. `lower 5...10` is `5` because `...` binds tighter. `show` expressions gain `range_bound`.
- **Per-endpoint units**: a measure range may mix units (`10 eur...20 usd`); each endpoint keeps its written unit. Result values, range endpoints, and measure / ratio value types expose `unit`.

### Changed

- **[breaking] Prefix operators take one range operand**: `floor x + 1` is `(floor x) + 1`, `sqrt x ^ 2` is `(sqrt x) ^ 2`. Parentheses widen the operand (`floor (x + 1)`). `past` / `future` are unchanged.
- **[breaking] `lower` and `upper` are reserved names**. The `-> lower` / `-> upper` constraint commands are unchanged.
- **[breaking] Conversion traces drop the `source` step**: `ConversionStep.role` is `outcome` or `rule`.
- **Unpinned `uses` checks only what the consumer reads**: names written after the alias in rules, `data x: alias.type`, and `-> with`. Unread names may change and new names are fine. A bare alias reads the whole spec.
- **Drift errors name the member and both rows**: `data 'amount' has type number in amounts and text in amounts 2025-06-01`. A dependency with no active row gets its own message; one alias no longer reports the same drift twice.
- **Faster planning**: only rules reachable from the spec's own rules are normalized (enterprise ladder 20.2 s to 16.5 s, snapshot 181.4 MiB to 167.6 MiB). Unreachable imported rules are still type checked.

### Fixed

- **`-> with` literal type checks**: `-> with weight: 10` into a `5 kilogram` slot, or text into a number slot, is rejected; a foreign unit lists the valid units.
- **`-> with` errors follow binding order**, not the target spec's declaration order.

## [0.9.11] - 2026-09-22

`show` now names where imported data and rules live. The result string field is `result`, not `display`. Bare `uses` takes the target name as the alias.

### Added

- **Import paths on `show`**: each data slot and rule has `path`: a list of hops `{ uses, repository?, spec }`. Empty `path` means this spec. `Show.repository` is set when the spec lives in a named repository. `Show.rules` includes rules you can reach through `uses`, not only rules written in this spec. Keys look like `src.computed`. Same shape in the SDKs, schema, MCP, and HTTP JSON.
- **Large integers on npm**: pass integers bigger than `Number.MAX_SAFE_INTEGER` as a digit string or `bigint` (up to 28 digits). Small integers may still be JS numbers. Decimals stay strings. Unit maps (`{ eur: 84n }`) follow the same rule.
- **Typed explanation nodes**: rule and data nodes carry the same typed fields as a rule result (`result`, plus `measure` / `ratio` / `number` / …). Arithmetic compose nodes include `operator` (`add`, `subtract`, `multiply`, `divide`, `modulo`, `power`).

### Changed

- **[breaking] `display` is now `result`**: JSON, Rust `RuleResult::result()`, Hex, npm, and Java. Same one-line string as before.
- **[breaking] `run` rule names match `show`**: omit `rules` to evaluate this spec's own outputs. Pass `rules: ["src.computed"]` (or CLI `--rules`) to evaluate an imported rule. Response keys use those names.
- **[breaking] Bare `uses` alias is the target name**: `uses premium_membership` then `premium_membership.discount_rate`. Explicit: `uses membership: premium_membership` then `membership.discount_rate`.
- **Result units follow what you passed**: if you bind `84 eur`, the one-liner stays in `eur`, not another unit of the same type. A spec `as` clause still wins. On `+`/`-`, the left operand's unit wins when they disagree.
- **CLI `--explain`**: one reasoning table per rule. Missing inputs show in that table when the rule is waiting on data. The extra "Missing data" block at the top is gone.

## [0.9.10] - 2026-09-14

Show rule graph on `Engine::show`, MCP Streamable HTTP, and evaluation that walks only live `rule_ref` (the 0.9.9 authored schedule is gone).

### Added

- **Show rule graph**: `Show.rules` is `ShowRule` with `type`, `branches` (default then each `unless`), and `depends_on_rules` (stored local planning topo). Follow `rule` leaves across `Show.rules` for the static decision graph; not an inlined mega-tree. SDKs, schema, and MCP/HTTP JSON follow.
- **`lemma mcp --http`**: Streamable HTTP transport (MCP `2026-07-28`) on `POST /mcp` (default `127.0.0.1:8013`). Flags `--host`, `--port`, `--cors`. Stdio remains the default. JSON-only responses (no SSE). Separate from `lemma server` REST evaluate API.

### Changed

- **[breaking] `Show.rules`**: values are `ShowRule` objects, not bare `LemmaType`. Rule units live under `type` (e.g. `rules.total.type.units`).
- **Evaluation walks only what the requested rule needs**: a rule runs when a `rule_ref` is visited. The 0.9.9 authored dependency schedule is gone. Dead `unless` arms, unused OrderedDispatch regions, and `and` short-circuit no longer force other rules. Requested-rule `missing_data` is for that walk only.
- **OrderedDispatch for conjunctive LUTs**: `unless key is K and residual then body` chains (e.g. logistics `zone is Z and billable_lb >= L`) fold to a nested OrderedDispatch — outer point table on the shared `Is` key, inner tables on the residuals — so evaluation is binary search instead of a linear arm scan. Region painting is O(n α(n)); boundaries ship as `Arc<[DispatchKey]>`. Scrutinee typing uses the stamped NormalForm type, so determined expression scrutinees fold too.
- **`--explain` last-wins causes**: unless narration lists later not-taken arms then the winner (matching evaluation). Exclusive `scrutinee is K` OrderedDispatch tables keep only the winning cause; on the default they attach the scrutinee and omit the `is not` dump. ASCII omits a Data child that only restates a `name is display` cause line (JSON keeps it). False `and` causes state the short-circuit deciding conjunct (flipped like a lone condition), not the authored `and` tagged `is false`. Exhaustive walks still visit rewrite pre-images and arithmetic siblings after a definitive veto; values are unchanged. `and` still short-circuits.
- **One arithmetic typing scope per plan**: validation, NormalForm stamping, and evaluation share one measure scope (main spec unit index, imports merged) and the same promotion rules. MathOp (`ceil`/`floor`/`round`/`abs`) result types are planned, including named units for measure magnitude ops.
- **Engine snapshots**: plan layout changed (Show rule graph cache, Sum/Product fold types). `from_snapshot` rejects bytes from other engine versions.

### Removed

- **`ExecutableRule.depends_on_rules`**: evaluation no longer ships an authored rule-dependency list on the plan (Show still exposes the planning list on `ShowRule`).
- **`UnitResolutionContext`**: dead unit-resolution switch removed from the computation API.

### Fixed

- **`and` right operand must be boolean**: validation already required a boolean left; a non-boolean right slipped through and is now rejected, matching documented Logical AND.
- **Rule reference as `and` left conjunct with unbound right**: no longer panics with `BUG: MissingData path … not in missing_data []`; `missing_data` matches the evaluator.
- **Hex `hex.audit` in precommit**: vulnerable Hex deps fail the gate. `mint` 1.9.3 → 1.10.0, `ex_doc` 0.40.3 → 0.40.4.
- **Nested `-> with` reference paths**: wrapping a spec that itself `uses` and binds data no longer panics at planning. Binding RHS targets keep ancestor spec names, matching the walk `add_data` already stored.
- **`RationalInteger` compare OOM**: removed `Ord`/`PartialOrd`. Planning sorts and bound checks use `try_cmp` → `Error`; explain conversion-trace reorder after a successful span is `unreachable!` on compare failure. Named-range default refresh and measure recanonicalization push validation `Error` instead of panicking.

## [0.9.9] - 2026-09-05

Sans-IO registries and SDK `install`, engine binary snapshot across Rust/npm/Maven/Hex, rule-embed evaluation boundaries, Java SDK sealed results and native cache, scoped replanning, unqualified imported types, and inline rational arithmetic.

### Added

- **Sans-IO registries**: `Registry` trait, hard-bound `LemmaBase` (`https://lemmabase.com`), `Registries` catalogue, `Header` / `Fetch` / `HttpResponse` / `TransportFailure`, exhaustive `InstallStep` / `ResolveStep`, `Install` and `Resolve` step machines, sync `HttpTransport` plus `Install::run` / `Resolve::run`, `RepositoryInstallResult` / `RegistryBundle` / `RegistryError` in the engine.
- **SDK `install`**: Hex `Lemma.install/2-3` (optional transport fun; default Req), Maven `Engine.install(String)` and `install(String, HttpClient)`, npm `Engine.install` (wasm over host `fetch`). Download only (`{ source, id }`); no load, no `lemma_deps/` write. Wire shape in `api.v1.json`.
- **CLI `ReqwestTransport`**: reqwest with `rustls` + `system-proxy`; MCP `McpServer` parameterized by `HttpTransport`.
- **Offline fixtures**: `__test_support::FixtureTransport` over `engine/tests/registry_fixtures` (native).
- **Unqualified imported type**: `data x: TypeName` resolves to an imported type when exactly one `uses` import exports that name. Ambiguous names error with `"Qualify as alias.TypeName"`.
- **Engine binary snapshot**: `Engine::snapshot()` / `Engine::from_snapshot(&[u8])` encode Context AST + execution plans + limits as compact postcard bytes (whole-slice CRC32C + engine-version header). Same sources → identical bytes. Stale version / corrupt bytes return `Error`. JSON API documents (`Show`, `Response`, `LemmaType`, …) serialize through `lemma::api` only; domain types use exact postcard-safe serde. SDKs expose the same opaque bytes: npm `snapshot` / `fromSnapshot`, Java `snapshot()` / `fromSnapshot(byte[])`, Hex `Lemma.snapshot/1` / `Lemma.from_snapshot/1`.
- **`cargo benchmarks engine` snapshot table**: logistics ladder (1050 / 6300 / 18900 / 126000 rate cells, byte-identical to the Java `SpecGenerator.logistics` fixtures) reporting load, loaded heap, snapshot bytes, encode / restore medians, allocations per restore and restored heap; written to `engine.md` as "Snapshot (logistics ladder)".
- **Java `ResourceLimits.builder()`**: named limit overrides for `Engine.create(Builder)`. Unset keys keep engine defaults (numbers live in Rust only). `Engine.create(ResourceLimits)` still accepts a full limits copy from `limits()`.
- **Java sealed `RuleResult` / `RuleResultValue`**: pattern-match variants (veto, missing data, number, text, boolean, date, time, measure, ratio, calendar, range). Dates/times are `java.time`; literal booleans are `boolean`.
- **Java `LemmaNativeException`**: deploy-time native load failures (missing `.so`, unsupported arch, cache). Use-after-close stays `LemmaBugError`.
- **Java native cache**: `~/.cache/lemma-jni/{version}-{triple}/{sha256}/` so same-version rebuilds pick up new natives.
- **Java `Engine.load(Path)` / `loadResource(Class, String)`**: file and classpath load helpers.
- **Java schema package**: `LemmaType`, `TypeExtends`, `LiteralValue`, `ExplanationNode` live under `com.lemmabase.lemma.schema`.

### Fixed

- **Linear rule-chain stack overflow**: load and tip-only run of long `r_i: r_{i-1} + 1` chains no longer abort the native process. JNI, npm, and Hex hosts get results or a structured `Error`, never SIGSEGV.
- **Maven natives**: `xtask maven-natives` and precommit build `lemma_jni` with `--release` and package only `target/release`; a stale `target/debug` library is no longer picked up, so the Java package and `benchmarks/java` measure release code.

### Changed

- **Snapshot codec**: body is checksummed once as a slice with hardware CRC32C (`crc32c`) instead of one digest update per varint byte inside the postcard flavor; `RationalInteger` serializes its native representation (two `i128` varints for the inline case, bignums only when the pair does not fit) and rejects unreduced, non-positive-denominator or `Big`-that-fits-`Small` input; `DispatchKey::Text` deserializes straight into `Arc<str>` without an intermediate `String`. On the 126000-cell logistics fixture (10.1 MiB source): restore 766 ms → 559 ms, encode 439 ms → 291 ms, allocations per restore 11.43 M → 8.95 M.
- **Rule embeds are evaluation boundaries**: a run evaluates the requested rules' dependency closure in plan topological order; embed cells read the stored rule value. Tip-only `missing_data` matches full-run `missing_data` and is ordered by the evaluation tree. `max_normal_form_depth` and `max_normalized_expression_nodes` count rule embeds as one cell (intra-rule nesting / IR size only). Show `needed_by_rules` is stored as rule positions per data slot on the plan, built eagerly in `build_execution_plan` with bitset unions over embeds (no per-entry `DataPath`/`String` clones or per-list sorts). Data-reference chains resolve once in planning (`ReferenceEnd` on the graph/plan); evaluation no longer walks them.
- **MCP `run`/`evaluate`**: success text is `format_explanation` ASCII trees plus a `Missing data` block when inputs are unbound (not Engine Response JSON). Args unchanged; `list`/`show`/`check` still JSON.
- **`Engine::update`**: `update(repository, code, source_type)` — identities come from parsing `code` (upsert). For `Path` / `Dependency`, live specs with that `source_type` absent from `code` are removed in the same apply — including when `code` has zero specs (prune every live row of that source). `Volatile` never prunes siblings and still requires at least one spec. Dropped `spec` and `effective` parameters (they disagreed with `code`). Bindings: npm/Java/Hex/MCP same arity change.
- **`Engine::remove`**: public signature unchanged; resolves active-at then removes by exact `effective_from`.
- **First-pass planning**: no-op normalize rewrites no longer clone and re-hash wide Piecewise nodes; type inference caches within a graph build (cleared between rule-reference resolve and type check); OrderedDispatch text keys use `Arc<str>`; one normal-form interner is shared across temporal slices of a spec set in a planning pass. Large unless-chain fixtures plan substantially faster on a cold load.
- **Parse**: string literal tokens carry unquoted content (no quote round-trip); keyword and constraint-command matching folds ASCII without allocating. LSP semantic tokens reconstruct quotes for `StringLit` highlight lengths.
- **Scoped replanning**: `load` / `update` / `remove` replan only the spec sets the batch touched plus their transitive consumers; every other spec set keeps the plans it already had (moved, not rebuilt). Editing one file in a 257 spec set workspace: 42.2 ms → 0.22 ms. `apply` stays all-or-nothing, so a batch that fails leaves the previous plans in place.
- **HTTP `--watch` refresh**: builds a scratch engine outside the write lock and swaps only on success; failure keeps the previous engine (never emptied, never partially refreshed).
- **LSP workspace**: initial / multi-file validation batch-loads (order-independent, sorted attributes); single-file edits use per-file `update` and keep the attribute dirty on failure. Disk delete/rename queues an empty Path/Dependency prune applied on validate (planning failures surface as diagnostics, not panics).
- **CLI / MCP wording**: install repositories from LemmaBase (arg `repository`), not “dependencies from the registry”.
- **LemmaBase / registries**: engine owns registry policy and performs no I/O; hosts supply the socket only. LemmaBase is hard-bound to `https://lemmabase.com` (not overridable). Request and response headers on `Fetch` / `HttpResponse`. Install ids use the repository-qualifier grammar (rejects URL/path injection).
- **Maven install**: step protocol over JNI (`installStart` / `installStep` / `installRespond` / `installFail` / `installFree`); Java HTTP loop uses injected or default `HttpClient`; does not hold the engine lock across the download; handle always freed in `finally`.
- **Hex install**: default Req transport uses `decode_body: false`; `lemma_install_respond` on DirtyCpu; success payload is engine JSON (`Jason.decode!`) with string keys.
- **Scoped replanning `PlanView`**: slice-mode members expose committed slices outside the dirty ranges plus replanned dirty slices (fixes spurious/missed interface-drift checks and mid-edit panics).
- **Result/show rule unit maps**: `results.<rule>.measure` / `.ratio` and `show.rules.<rule>.units` list every unit in the measure/ratio family (including units declared on extending types), from a plan-time family unit catalog. Show data input types stay declared-only.
- **Show data catalog**: `Show.data` lists every declared promptable slot (not only rule-used). Empty `needed_by_rules` means offered for reuse (`data x: alias.slot`). OpenAPI request bodies still include only slots with non-empty `needed_by_rules`.
- **`Show.meta`**: values are literal JSON (`{"text": "..."}`, `{"number": "1"}`, etc.), not the former `MetaValue` wrapper (`literal` / `unquoted` tags). Any literal form is valid; `meta title` is no longer restricted to text.
- **Rational arithmetic**: inline `i128` fast path for small numerator/denominator pairs (zero allocation); promotes to heap `BigInt` only on overflow. Reduces allocation pressure in arithmetic-heavy specs.

### Removed

- Engine HTTP stack and old registry helpers: `reqwest`, `async-trait`, `gloo-net`, `registry` feature, `LEMMABASE_URL`, `lemmabase_source_url` / `lemmabase_navigation_url` / `lemmabase_install_failure`, callback `resolve_registry_references`, `RegistryFetchFailure`, `LEMMA_BASE_URL`, debug-build `localhost:4222`, `LemmaBase::test`.
- **npm** JS `LemmaBase` helper / env / `Engine.prototype.install` patch (wasm `Engine.install` is the surface).
- **npm `Engine.fetch`**: renamed to `Engine.install` (same download-only contract).
- **`MetaValue` wire tag** and unquoted meta identifiers in source.

## [0.9.8] - 2026-08-26

0.9.8 aligns MCP with SDK `run`, requires one declaring type per unit name, and unifies HTTP explain with CLI `--explain`.

### Added

- **Hex `Lemma.Mcp.run/2`**: same catalog as CLI MCP `run`. `evaluate/2` remains as a deprecated alias.
- **MCP `repository`**: optional on `run`, `show`, and `source` (with `spec` for a repo spec, or `repository` alone for a whole repo).

### Changed

- **Unit uniqueness**: a unit name may be declared on only one type in scope. A second independent `-> unit` with the same name is a planning error. Extensions inherit; bare binds the declarer; use `Type.unit` or `alias.Type.unit` for the extension.
- **Import-alias unit sugar**: `alias.unit` (e.g. `units.kilogram`) is rejected. Write `alias.Type.unit` (`units.mass.kilogram`).
- **Custom ratio units**: same uniqueness as measures. Builtin `percent` / `permille` stay shared across named ratio types when factors match.
- **MCP `run`**: renamed from `evaluate` (deprecated alias kept). Args match SDK `run`: `rules` (string or array; `rule` rejected), JSON `data` object (not `name=value` strings). Returns Engine `Response` JSON; explanations always on (no `explain` arg).
- **MCP `--write`**: replaces `--admin` for write tools (`add_spec`, `update_spec`, `remove_spec`, `clear`, `install`). `attribute` replaces `source_id`.
- **MCP `check`**: success is `quality()` JSON array. Engine failures on `run` / `show` / `source` return `EngineError` JSON with `isError`.
- **HTTP `--explain`**: `lemma server --explain` and client header `x-explain` replace `--explanations` / `x-explanations`. Hex `Lemma.OpenAPI.generate_openapi` option is `:explain`.
- **HTTP GET `/{spec}`**: body is `Show` JSON (no `spec_set_id` wrapper).
- **Runtime data vetoes**: reasons are `Data field [type]: …`. Empty non-text input vetoes before parse. Interactive prompts use the same field `[type]` labels.
- **LLM authoring method**: Method fragment rewritten (inventory then distill, hard stop before write, resources of truth).

### Removed

- **`lemma mcp --admin`**: use `--write`.
- **`alias.unit` qualification**: use `Type.unit` or `alias.Type.unit`.
- **`lemma server --explanations`**: use `--explain`. Header `x-explanations` → `x-explain`.

## [0.9.7] - 2026-08-23

0.9.7 aligns Learn docs with the LLM authoring guide, fixes release packaging for crates.io and Open VSX, and corrects SDK and reference documentation.

### Changed

- **Learn veto pedagogy**: bounds on `data` (`-> minimum` / `-> maximum`), boolean denial, lookup default `veto` + `unless` arms; removed veto-for-bounds and "place Veto last" guidance.
- **SDK docs**: JavaScript `run({ spec, data, … })` options object; `quality()` on npm, Java, Elixir, and package READMEs; Hex `limits` / `update` on Hex README.
- **READMEs**: root and engine README add Elixir; npm section titled JavaScript/TypeScript (not WebAssembly); Rust shipping examples use `uses lemma units`.
- **Reference**: `year` / `month` calendar literals (`units.calendar`, not `units.duration`); workspace deps in `lemma_deps/`; API schema links point at `engine/schemas/api.v1.json`.
- **LLM guide**: `10_syntax.md` opening order is formatter convention; parser still allows any order after commentary.
- **Site home**: planning-time errors vs veto; typo fix.

### Removed

- **`cli/build.rs`**: generated `llms.txt` at compile time from a sibling engine path not present in the crates.io tarball.

### Fixed

- **Crates.io `lemma` publish**: removed `cli/build.rs`; `llms.txt` is generated via `cargo run -p xtask -- llms` and checked in.
- **Open VSX publish**: `npm ci` no longer omits optional deps (which dropped `@node-rs/crc32` required by `ovsx`); precommit smoke-loads `@node-rs/crc32`, `ovsx`, and `@vscode/vsce`.

## [0.9.6] - 2026-08-23

0.9.6 moves the MCP tool catalog into the engine, refines import and unit syntax, and tightens Java and npm release gates.

### Changed

- **MCP tool catalog**: `lemma::mcp` (`evaluate`, `list`, `show`, `source`, `check`, `guide`, resources). CLI MCP and Hex `Lemma.Mcp` use the engine module; JSON-RPC stays in the CLI.
- **Formatter**: `lemma format` puts the rule body on the line after `rule name:` (CLI, LSP, MCP `source`, SDKs).
- **Import bindings under `uses`**: canonical form is `uses alias: spec` with nested `-> with path: value` (paths relative to the imported spec). `lemma format` emits this block form.
- **Deprecated standalone `with`**: `with alias.field: …` still parses when a matching `uses` exists; bindings merge into the import. `Engine::quality` recommends nesting as `  -> with field: …`. `lemma format` does not emit standalone `with`.
- **`-> unit` syntax**: canonical `-> unit <name>: <value>`; legacy `-> unit <name> <value>` still parses. `Engine::quality` recommends the colon form; `lemma format` emits colon syntax.
- **Authoring guide**: tightened LLM guide fragments (one owner per fact, less repetition, veto default-vs-last clarified); Markdown fragments under `engine/documentation/`.
- **Java Maven SDK**: shaded jackson-core no longer contributes `META-INF/MANIFEST.MF` or JPMS `module-info`; published manifest is Lemma's. JNI native cache key reads package `engine.version` resource instead of classpath `META-INF/MANIFEST.MF`. Maven build treats warnings as errors: `javac -Werror`, compiler `failOnWarning`, javadoc `failOnWarnings` with `doclint=all`, and xtask `[WARNING]` gate on `./mvnw verify`.
- **Precommit warnings**: xtask treats `npm warn` on `npm ci`, `npm run compile`, and `npm install --package-lock-only` as errors. VS Code extension build uses Node.js 24 (same as CI and Nix dev shell).

### Removed

- **`lemma-mcp` crate**: deleted; was `publish = false` and blocked `cargo publish -p lemma`.
- **`DataValue::With`**: removed from the AST/serde surface; bindings live only on `DataValue::Import`.

## [0.9.5] - 2026-08-21

0.9.5 sharpens per-rule missing-data reporting, extracts a reusable MCP tool catalog (CLI + Hex), embeds authoring docs in the engine, and accepts the older MCP `initialize` handshake alongside modern per-request `_meta`.

### Added

- **`lemma-mcp` crate**: MCP tool catalog and handlers (`evaluate`, `list`, `show`, `source`, `check`, `guide`, resources) over an `Engine`, without JSON-RPC or session. The CLI MCP server uses this crate.
- **Hex `Lemma.Mcp`**: Elixir bindings for the same catalog/tools/resources path.
- **Engine-embedded docs**: authoring guide fragments, evaluate guide, examples, and `llms.txt` under `engine/src/documentation/` so MCP and SDKs can serve them without the CLI tree.
- **`RuleResult::awaits_missing_data()`**: true only when the rule result is a `MissingData` veto.
- **MCP `initialize`**: older clients that handshake with `initialize` / `notifications/initialized` (`2025-11-25`) can call tools without per-request `_meta`. Clients on `2026-07-28` still send `_meta.io.modelcontextprotocol/protocolVersion` on each request and may call `server/discover` first.

### Changed

- **[breaking] `missing_data` on rule results**: populated only when that rule's result is a `MissingData` veto. Settled answers no longer carry leftover unbound keys. Interactive `lemma run` follows the same rule.
- **MissingData vs definitive veto**: later siblings still evaluate after `MissingData` or a veto so nested control can record. For `and`, an unbound left stays `MissingData` even if a later conjunct definitively vetoes (`false` can still answer). Product and other both-operand operators settle on a later definitive veto and drop keys that cannot un-veto.
- **Veto-typed operands at plan time**: date/calendar sugar, past/future ranges, range literals/`in`, piecewise and unless accept a `veto`-typed operand (parity with AND/math). Runtime still propagates the veto.
- **[breaking] Duplicate type constraints**: `-> suggest`, `minimum`, `maximum`, and `decimals` may appear at most once per declaration (planning error). A child typedef may override an inherited bound or suggest.
- **Versions bump/verify**: path-dep pin tracking includes `mcp/Cargo.toml`.

### Fixed

- **Number scale**: literals and runtime number input with more than 28 fractional digits are rejected (no silent truncate).
- **`data x: <rule>`**: planning error names the rule and points at a type name or a reference expression, instead of a generic unknown-parent message.

## [0.9.4] - 2026-08-07

0.9.4 renames registry download to `install`, aligns SDK limit/update surfaces, reshapes structural quality recommendations, and exposes `Engine.quality()` on npm, Hex, and Maven.

### Added

- **`lemma install`**: download a registry package and persist it under `lemma_deps/` (replaces `lemma fetch`).
- **MCP `install`**: admin tool shares the same download/conflict helpers as the CLI.
- **SDK `update`**: Java and Elixir expose transactional `Engine::update`. Hex also exposes `limits/1`.
- **Named limit overrides**: `ResourceLimits::apply` is the single path; Hex/JNI/npm use it (Hex gains `max_normal_form_depth`). npm `Engine.withLimits(...)` takes named overrides without deserializing full `ResourceLimits`.
- **`Engine.quality()`**: npm, Hex, and Maven return structural quality recommendations (message, `effective_from`, repository, `source`).
- **Java / Kotlin docs** at `/tools/java` (Maven path is a hidden stub that links there).

### Changed

- **[breaking] CLI / MCP**: `fetch` renamed to `install`.
- **[breaking] `Recommendation`**: tagged `kind` removed; wire shape is advisory `message` plus `spec`, `effective_from`, `repository`, and `source`. Checks focus on missing `-> help`, open text without `-> option`, quantity bounds without `-> minimum`/`-> maximum`, and veto-as-rejection cascades (no longer flags missing commentary, effective date, or `-> suggest`).
- **LSP**: quality recommendations are no longer published as Hint diagnostics.
- **`LemmaBase`**: registry identifiers must start with `@`; corrupt `lemma_deps` files hard-error.
- **Release / precommit**: VS Code packaging via xtask (esbuild bundle, pinned vsce); wasm-pack 0.15.0; wasm32 clippy `-D warnings`.

### Fixed

- VS Code extension dependency / packaging build.

## [0.9.3] - 2026-08-05

0.9.3 makes engine mutations transactional, adds structural quality Recommendations, and expands the MCP authoring/evaluate loop (`update_spec`, evaluate guide, richer admin tools).

### Added

- **Transactional `Engine::update`**: replace a temporal spec slice with new source in one atomic apply (rollback on failure). Exposed on WASM/TS as `update(...)`.
- **MCP admin mutators**: `update_spec`, `remove_spec`, `clear`, and `fetch` (with `--admin`).
- **Structural quality**: `Engine::quality()` returns advisory `Recommendation` values (missing commentary/effective date/`-> help`, open text without options, open inputs without suggest, veto-as-rejection cascades). MCP `check` appends them on success; LSP publishes them as Hint diagnostics.
- **Evaluate guide**: MCP `guide` with no topic (and `lemma://guide`) returns the CS evaluate guide. Authoring uses `topic: "full"` / `lemma://guide/full`. New section topics: `method`, `natural_language`.

### Changed

- **`load` / `remove` / `update`**: share one transactional apply path; failed batches leave the engine unchanged.
- **MCP `source`**: available in read-only mode (no longer requires `--admin`).
- **Authoring guide**: refreshed fragments (rules method, anti-patterns, veto, data, composition) and `llms.txt`.

## [0.9.2] - 2026-08-03

0.9.2 strengthens the MCP authoring loop, relocates published docs next to the CLI, and exposes a single serializable `EngineError` wire type from the Rust engine.

### Added

- **MCP authoring loop**: read-only `check` (batch of labeled sources, non-mutating parse/plan with structured diagnostics) and `guide` (topic slices of the embedded authoring guide); `resources/list` and `resources/read` for `lemma://guide`, `lemma://guide/{topic}`, and `lemma://examples/...`.
- **Embedded authoring guide**: fragment files under `cli/documentation/guide/` (built into the CLI) plus refreshed `llms.txt` / `llms.md`.
- **`EngineError` / `EngineErrorSource`**: public Rust types matching `api.v1.json` / TS `EngineError`; WASM and MCP load failures serialize this shape instead of parallel hand-built projections.

### Changed

- **Documentation layout**: docs live under `cli/documentation/`; consumer wire schema at [`engine/schemas/api.v1.json`](engine/schemas/api.v1.json); agent rules at root [`AGENTS.md`](AGENTS.md).
- **MCP tool surfaces**: `show` returns JSON `Show` (rule units visible). `add_spec` returns a success confirmation. `evaluate` renders full measure/ratio unit maps. Load failures return `isError` tool results with `EngineError` diagnostics.
- **Quality CI**: pull requests run `cargo precommit`; push events still run `cargo precommit --fuzz`.

## [0.9.1] - 2026-08-01

0.9.1 consolidates the consumer API schema into a single `api.v1.json` document, completes the Java Maven SDK (typed Show/ExplanationNode/LemmaType, BigDecimal magnitudes, JDK 21, thread-safe Engine), aligns the TypeScript and Elixir SDKs to the canonical wire format, hardens release quality gates, adds qualified units, and folds long `unless` chains into ordered lookups.

### Added

- **Qualified units**: optionally qualify unit names (`Type.unit`, `alias.unit`, `alias.Type.unit`); must qualify when the bare name is ambiguous in scope. Cross-type duplicate unit names no longer block loading the spec: bare use sites report a planning error with legal qualifiers.

### Changed

- **API schema**: sole consumer wire schema is [`api.v1.json`](engine/schemas/api.v1.json) (Show, Response, list, errors, explanation trees). Removed standalone `explanation.v1.json`.
- **[breaking] NPM TypeScript SDK**: `Engine.run()` takes an options object (`RunOptions`) instead of positional arguments. Response type renamed `EvaluationResponse` → `Response`; adds `spec_effective_from`/`spec_effective_to`. Rule results extend `RuleResultValue` (flattened value fields). `TypeExtends` is now a discriminated union with `kind`. Temporal fields are ISO strings (removed `DateTimeValueJson`). Renamed: `DataEntry` → `ShowData`, `ExplanationCause` → `Cause`, `ListedSpecJson` → `ListedSpec`, `ResolvedRepositoryJson` → `ResolvedRepository`, `ResourceLimitsJson` → `ResourceLimits`, `UnitDef` → `MeasureUnit`, `RatioUnitDef` → `RatioUnit`. `EngineError` expands with `registry_kind`, `request_kind`, and resource-limit detail fields.
- **Hex Elixir SDK**: Error maps now include canonical fields (`source`, `related_data`, `registry_kind`, `request_kind`, limit fields). Added typed struct modules: `Lemma.EngineError`, `Lemma.Response`, `Lemma.RuleResult`, `Lemma.Show`, `Lemma.ShowData`, `Lemma.ShowVersion`.
- **Java Maven SDK**: typed `Show` / `ExplanationNode` / `LemmaType` surface on JDK 21; rule magnitudes and schema `DecimalString` fields map to `BigDecimal`; `RangeResult` endpoints are `RuleResultValueEndpoint` (no nested range); `RuleResult.explanation` is `ExplanationNode.Rule`; `Cause.value` is required `String` end-to-end; Engine is internally thread-safe (`ReentrantLock`); Maven Central / quality CI use JDK 21. Jackson-core is shaded/relocated; no transitive dependencies except `jspecify` (provided scope).
- **Native library loading**: Java SDK honors `lemma.native.library` system property and `LEMMA_JNI_LIBRARY` environment variable. Bundled natives are extracted to a version-keyed cache (`~/.lemma/native/{version}/{platform}/`) with atomic rename.
- **ExplanationNode**: removed dead `UnitEquivalence` variant from Rust, schema, TypeScript, and Java.
- **Performance**: engine evaluation ~10% faster, memory per evaluate call reduced ~15%, compile/plan up to 20% faster on complex specs.
- **Performance: long `unless` chains**: planning folds a chain of `unless` clauses that all test the same value into an ordered lookup, so evaluation binary-searches instead of testing every clause in turn. Applies when each clause compares one shared scrutinee against a literal text, number, measure, ratio, date, datetime or time, using `is`, `is not`, or an ordering operator; mixed scrutinees, mixed value types, and non-literal comparands keep the existing behaviour. On the engine evaluate fixtures, evaluation is about 3–7% faster. Explain mode still narrates from the original `unless` chain (so explanation text, vetoes and missing-data reporting stay the same) and therefore evaluates the lookup for the value and then replays the pre-image for narration: a small constant cost on the explain path.
- **Release CI**: each release quality gate runs `cargo precommit --fuzz`: 30 minutes of fuzz testing total, split across `engine/fuzz` targets.

### Fixed

- **Unary minus on numeric literals in expressions**: `rule x: -2` and `unless … then -2` format as `-2` again (parser keeps a signed literal). Explicit `0 - 2` is unchanged; non-literal unary minus (e.g. `-(a + b)`) still desugars to subtract-from-zero.
- **Source formatter dropped same-precedence parentheses**: left-associative arithmetic no longer loses required parens on the right operand (`a - (b + c)`, `a - (b - c)`, `0 - (a + b)`). Uses the same parenthesis policy as expression display.
- **`show` hid inputs that `run` still asked for**: if you filled a nested field via `with` from a local input (e.g. `with prev.code: code`), evaluation correctly said `code` was missing, but `show` listed no inputs and error text named the nested path instead of `code`. Interactive prompts and OpenAPI bodies built from `show` therefore could not ask for the right field. Fixed so `show`, missing-data lists, and veto messages all name the same caller-facing input.
- JS plain-object `load` no longer loses key order via `HashMap` (uses `IndexMap`); Hex map `load` sorts labels lexicographically so order is not VM-dependent. List/array forms already preserved caller order.

## [0.9.0] - 2026-07-25

0.9.0 cleans the public consumer API and replaces the compiled instruction VM with a shared **normalized graph** (NormalForm DAG). The evaluator walks that graph to evaluate rules, build explanations, and compute per-rule unbound inputs: one representation, several walks. Migration highlights: **`schema` → `show`**, **`get` → `list`**, repo text via **`Engine::source`**, unified **`load`**, **`-> suggest`** (was `-> default`), and **`accept`/`reject`** demoted from boolean literals. Overlay-aware unbound inputs live on each **`RuleResult.missing_data`** (`string[]` input keys); types, prefilled literals, and suggestions live on **`Engine::show`** (`Show.data`) only.

### Removed

- **`lemma units` plural and British spellings**: stdlib unit names are singular only (`8 hour`, not `8 hours`) and length uses American `meter` (not `metre`). Migration: rename plurals → singular; `metre*` → `meter*`.
- **`Engine::schema`**, **`Engine::inspect`**, **`Engine::inspect_repo`**: use **`Engine::show`** (interface + temporal window) and **`Engine::source`** (Lemma text).
- **JS `Engine.schema`**, **`Engine.inspect`**, **`Engine.inspectRepo`**: use **`Engine.show`** and **`Engine.source`**.
- **Hex `Lemma.schema/4`**, **`Lemma.inspect_repo/1`**, **`Lemma.inspect_repo/2`**: use **`Lemma.show/4`** and **`Lemma.source/4`**.
- **MCP `get_schema`**: use **`show`** (dropped dead `rule` param).
- **CLI `lemma schema`**: use **`lemma show`**.
- **`-> default` / `DataEntry.default`**: use **`-> suggest`** and **`DataEntry.suggestion`** (UI hint only; never commits). Same rename on Show data entries and measure/ratio unit magnitude fields (`suggestion` instead of `default`).
- **`accept` / `reject` boolean literals**: use `true`/`yes` or `false`/`no`; `accept` and `reject` are ordinary identifiers.
- **`Engine::get`**, **`Engine::get_repository`**: use **`Engine::list()`**.
- **`SourceType::Registry`**: use **`SourceType::Dependency(String)`** for dependency provenance.
- **`Engine::format_repository`**, **`Lemma.format_repository/2`**, JS **`format_repository`**: use **`Engine::source(...)`**.
- **`Engine::get`**, **`Lemma.get/2`**, **`lemma_get`**: use **`Engine::list()`** / **`Lemma.list/1`**.
- **`RunRequest`**, **`SchemaRequest`**: use flat positional args on **`Engine::run`**, **`Engine::show`**, **`Engine::remove`**.
- **`Lemma.execution_plan/3`**: serialized execution plans had no run path in any binding.
- **`collect_lemma_sources`**, **`Engine::load_from_paths`**, JS **`load(code, attribute)`**: host reads files and calls unified **`load`** (see Added).
- **`Lemma.load_from_paths/2`**, **`lemma_load_from_paths`**: use **`Lemma.load/2`**.
- **JS `Engine.loadBatch`**, **Hex `Lemma.load_batch/2`**, **`lemma_load_batch`**: use unified **`load`** (string/binary → volatile; object/map or `[label, code][]` → labeled). `null`/`undefined` rejected on JS (no silent empty load).
- **`DataEntry::supplied`**, **`SpecSchema`**, **`scope_to_rules`**, **`ExecutionPlan::schema_for_rules`**: static interface is **`show`**; overlay-aware unbound keys are per-rule **`missing_data`** on **`run`**.
- **`Response.data`**, **`DataGroup`**, **`Response::required_data_ordered()`**: overlay-aware input discovery is per-rule only via **`RuleResult.missing_data`**. Types, prefilled literals, and suggestions live on **`Engine::show`** only.
- **Compiled instruction VM**: register-based instruction streams, dual optimized/source streams, and recorded-execution explanation from VM traces are gone. Evaluation walks drift-free NormalForm cells by id.
- Explanation wire keys **`rule`** (identity), **`data_input`**, **`unbound_data_input`**, and identity field **`data`**: use **`name`**, **`data`**, **`data_unused`**.

### Added

- **Java Maven package** `com.lemmabase:lemma-engine`: JNI bridge (`lemma_jni`), `BigDecimal`-first API, `RunRequest`, AutoCloseable `Engine`, prebuilt natives in the JAR, Maven Central publish from release workflow. Docs: `cli/documentation/tools/java.md`.
- **Range endpoint and width constraints**: `* range` data accept `-> lower` / `-> upper` (endpoint envelope) and `-> minimum` / `-> maximum` (span width). Measure/ratio bounds use the same mixed declaring-unit model as scalar measure. Date range width is duration or calendar (not both on one type); time range width is duration only. Named element min/max inherit as range lower/upper.
- **`lemma units` catalog expansion**: SI scales (`nanosecond`, `nanometer`, …), derived compounds (`newton`, `pascal`, `joule`, `watt`, `hertz`, electrical), `area`/`volume`, imperial (`inch`, `pound`, `gallon`, …), and `information` (`bit`/`byte`/…); still no affine Celsius/Fahrenheit.
- **`Engine::show(repository?, spec, effective?)`**: returns **`Show`**: interface + temporal window (no Lemma text).
- **`Engine::source(repository?, spec?, effective?)`**: returns formatted Lemma **`String`** (repo-wide when `spec` omitted).
- **`Engine::list()`**: all loaded repositories with listed spec rows (replaces **`get`** / **`get_repository`**).
- **JS `Engine.show`**, **`Engine.source`**, **`Engine.list`**, **`Engine.remove`**, **`Engine.limits`**.
- **Hex `Lemma.show/4`**, **`Lemma.source/4`**, **`Lemma.list/1`**, **`Lemma.run/3`**, **`Lemma.remove/4`**.
- **`RuleResult.missing_data`**: overlay-aware unbound input keys for that rule (`string[]`; omitted when empty). Same keys as **`Show.data`**.
- **`SourceType::from_binding_label`**: decode JS/Hex batch labels (`path`, `@org/pkg`).
- **`Engine::load(sources)`**: single load verb; `(SourceType, text)` pairs; duplicate key rejection.
- JS **`Engine.load`**: string → volatile; object or `[label, code][]` → labeled batch. NIF / Hex **`Lemma.load/2`** same shapes (binary → volatile; map or `[{label, code}, ...]` → labeled).
- **`explain`** required on **`Engine::run`**; convention **`false`** (WASM/Hex default **`false`**; was **`true`** in bindings).
- **`lemma::resolve_effective`**: free function (lifted from `Engine::resolve_effective`).
- **`RegistryBundle { repository, source }`**: fetch result without duplicate provenance fields.
- Public re-exports: **`Explanation`**, **`Cause`**, **`ExplanationNode`**, **`DataPath`**, **`TimezoneValue`**. Rational helpers are not a supported consumer API (in-tree tests use a hidden module).
- Show `DataEntry` wire field **`lemma_type`** (was `schema_type` on older schema shapes).
- Registry feature also exports **`LemmaRepository`**, **`LemmaSpec`**, **`LemmaSpecSet`** for typed `Context` use.

### Changed

- **Evaluation architecture**: `ExecutionPlan` ships a dense shared NormalForm table; rules name roots; Rule references lower as Kind-sharing overlays (not closed per-rule Expression inlines). Runtime walks that DAG for evaluation (value memo by cell id; Rule embeds evaluate the named rule once), explanation (fill planning-time static trees when `explain` is set), and per-rule unbound-input discovery: no second instruction stream.
- **Resource limits**: `max_normalized_expression_nodes` counts **unique reachable NormalForm cells** per rule root (not tree-expanded size). `max_normal_form_depth` bounds DAG nesting for evaluation. Self-doubling rule chains stay linear under sharing and are not rejected solely for that pattern; non-sharing blowups still hit the cell budget.
- **Show vs run data**: **`show`** lists statically reachable data after normalize (all remaining unless arms; no caller overlay) with types, prefilled literals, and suggestions. Overlay-aware unbound keys for a concrete run are per-rule **`missing_data`** only: evaluate JSON has no top-level `data` array.
- **Evaluate JSON** (CLI `--json`, HTTP POST, WASM/Hex/JS `run`): each rule result may include **`missing_data`**. Human `lemma run` prints a **Missing data** section when any requested rule lists unbound keys.
- **Explanation wire**: every node uses language-facing `type` + `name`. Root `results.<rule>.explanation` is the same shape as nested rule nodes (`"type":"rule"`, `"name"`, …). Bound data is `"type":"data"`; cause paths never looked up are `"type":"data_unused"`. Documented in [`api.v1.json`](engine/schemas/api.v1.json) (`RuleNode` / `ExplanationNode`). No legacy aliases.
- **MCP:** `list_specs` → **`list`**, `get_spec_source` → **`source`**; **`add_spec`** returns structured JSON `{ message, specs: Show[] }`.
- **HTTP GET `/`:** returns **`Engine.list()`** JSON (`ResolvedRepository[]`); no per-spec show payloads or `?effective=` on the list route.
- **Static interface**: **`Engine::show`** lists only data used by the spec's rules (plus local rule result types). Rule-scoped unbound keys on a partial run come from each result's **`missing_data`**.
- **Evaluation**: `run` no longer aborts with `Err` for unknown input keys or per-field bind failures (size limits, import overrides); evaluation completes with computation vetoes on affected rules.
- **Overlay bindings**: bad Data overrides (parse, constraints, options, decimals, oversize) bind as `OperationResult::Veto` on that Data: no separate `violated` map. Import aliases are ignored like unknown keys. Duplicate canonical keys (`Age` + `age`) → request `Error`. `MissingData` may suggest a near match from ignored keys.
- **Provenance**: `SourceType` is the sole load-time provenance input. `Path` / `Volatile` = workspace; `Dependency(id)` tags repositories (including embedded stdlib bootstrap as `Dependency("lemma")` internally).
- **JS/Hex load API**: unified **`load`** / **`Lemma.load/2`** (string/binary → volatile; object/map or list → labeled). Empty-string volatile labels removed: use inline string/binary volatile load.
- **Hex/JS bindings**: batch load via `Dependency(id)` source labels (`@org/pkg` keys).
- **Calendar range slots**: declare `units.calendar range` (named-type `range` suffix). A range-shaped `-> suggest` on scalar `units.calendar` no longer promotes the slot to a measure range.

## [0.8.22] - 2026-07-09

0.8.22 adds Windows ARM64 release artifacts and published coverage reports, defines API wire format for ratio and measure literals (canonical in the VM, per-unit on schema and response JSON), sharpens schema/data overlay semantics for interactive and API prompts, defers decimal commit vetoes to response materialization, speeds up evaluation with shared VM values, and fixes range-containment parsing plus last-match-wins unless schema pruning.

### Added

- **Windows ARM64 prebuilt binaries**: release workflow builds CLI and Hex NIF for `aarch64-pc-windows-msvc` on `windows-11-vs2026-arm`; npm publishes `@lemmabase/cli-win32-arm64`.
- **Published test coverage reports**: `cargo coverage <engine|cli|all>` regenerates [`cli/documentation/reference/coverage/`](cli/documentation/reference/coverage/) from `cargo-llvm-cov` + nextest; `cargo coverage all --check` verifies reports match inputs; `cargo precommit` runs the check at the end.
- **`prefilled` / `supplied` / `default` schema fields**: API and interactive schema distinguish spec literals, caller overlay values, and `-> default` suggestions; only caller-supplied values decide unless-arm pruning.
- **API wire format contract tests**: `engine/tests/api_wire_format.rs` encodes ratio, measure, and range wire rules, plan-persistence separation, and overlay behavior; npm WASM tests mirror schema and response JSON serialization.

### Changed

- **API wire format for literals**: schema defaults and `response.data` emit per-unit magnitudes in `value` for measure and named-unit ratios (for example `"25"` for `eur_per_hour`, `"15"` for percent, `"500"` for basis_points); optional top-level `measure` / `ratio` unit maps mirror rule results when the type declares multiple units. Bare ratios stay canonical (`"0.5"`). Evaluation and VM plan constants keep canonical rationals in memory.
- **Wire serde boundary**: canonical `LiteralValue` serde restored for execution-plan constants; API-only wire adapters on `DataEntry` and response data values (`api_wire_literal`).
- **Decimal commit veto deferred to materialization**: evaluation keeps exact rationals in the VM; decimal-scale overflow vetoes happen when building the response, not mid-evaluation.
- **Shared VM operand values**: rule and intermediate results use `Arc<LiteralValue>` with borrow-based operand reads, cutting allocation churn on large specs (order_pipeline benchmark allocs roughly halved).

### Fixed

- **Ratio and measure JSON serialization**: global wire patching on `LiteralValue` leaked per-unit magnitudes into execution-plan constants and mis-serialized percent and basis_points; WASM `JSON.stringify(response)` no longer crashes or double-scales measure values.
- **Decimal prompt defaults**: `magnitude_suggestion_for_decimal_prompt` uses the same per-unit materialization as API wire (basis_points prompts show `"500"`, not `"0.05"`).
- **Measure overlay rejects double-canonical input**: per-unit API magnitudes supplied as full-precision canonical values are rejected at overlay resolution instead of silently evaluating wrong results.
- **Range endpoint parsing**: `start...start + length` binds `+ length` inside the range literal (matches expression precedence); parenthesized span-add with `in` is rejected at planning time.
- **Unless schema pruning respects last-match-wins**: `collect_needed_data_paths` walks unless arms in reverse source order, so a decided later unless arm no longer pulls in data only needed by earlier arms (fixes interactive over-prompting for imported spec fields).

## [0.8.21] - 2026-07-04

0.8.21 renames `quantity` to `measure` throughout the language and API, hardens all server boundaries against resource exhaustion, fixes the ISO-week rollover bug, guarantees deterministic planning order, and adds granular LSP semantic tokens.

### Added

- **`declarationKeyword` semantic token type**: `spec`, `data`, `with`, `rule`, `repo`, `uses`, and `meta` keywords now emit as `declarationKeyword` (index 12), allowing editors to style structural keywords independently from the names they introduce.
- **Granular data-body tokenization**: type keywords (`number`, `measure`, `text`, etc.) and constraint words (`minimum`, `unit`, `option`, etc.) after `->` now emit as `keyword` instead of `dataBody`.
- **Colored dots in reference paths**: dots within identifiers like `units.mass` now emit as `reference` tokens.
- **Legend sync test**: validates `monaco.js` and VS Code `package.json` semantic token definitions match the Rust legend.
- **Parse-time limits**: `MAX_NUMBER_DIGITS` and `MAX_TEXT_VALUE_LENGTH` enforced in the lexer with source-located errors.
- **Spec-dependency limits**: new `ResourceLimits` fields `max_spec_dependency_depth` (default 32) and `max_dag_specs` (default 4096); exceeded → planning error.
- **HTTP wall-clock timeout**: `--eval-timeout` flag; zero-budget requests return 503 with a JSON error.
- **MCP request timeout and line-length cap**: `--request-timeout` flag; oversized stdin lines rejected with JSON-RPC error.
- **Restrictive CORS default**: permissive CORS requires `--cors` flag; non-localhost bind logs a warning.
- **Plan determinism test**: repeated loads in one process assert byte-identical serialized plans.
- **NIF `max_normalized_expression_nodes`**: exposed in `Lemma.new/1` limits map.
- **NIF DirtyCpu scheduling**: `lemma_load`, `lemma_load_from_paths`, `lemma_load_batch`, `lemma_run` no longer block BEAM scheduler threads.

### Changed

- **`quantity` → `measure`** throughout the language, engine API, tests, and documentation. The keyword `measure` replaces `quantity` in specs; existing type semantics are unchanged.
- **HTTP server lock scope**: `Arc<RwLock<Engine>>` → `RwLock<Arc<Engine>>`; evaluation runs on a cloned Arc inside `spawn_blocking` so the lock is never held during work.
- **HTTP schema list surfaces errors**: per-spec `{name, error}` entries instead of silently dropping broken specs.
- **MCP `get_schema` propagates real errors** instead of mapping all failures to "spec not found".
- **NIF `lemma_list` error style**: plan/schema failures return `{:error, map}` instead of raising.
- **Documentation restructured**: learn guide, reference, tools sections; removed whitepaper, blueprint, old CLI docs.
- **Fuzz targets strengthened**: property assertions, depth range crossing limits, corpus rename.

### Fixed

- **ISO-week boundary rollover**: `calendar_boundaries` now uses `NaiveDate::from_isoywd_opt` with shifted week, handling year rollover (week 1 → prior year week 52/53) and 53-week year.
- **Deterministic planning order**: `sort_derived_measure_types_for_resolution` sorts type-name vecs; `TypeResolver::resolve_types_internal` sorts `data_defs.keys()` before Kahn queue; `HashSet` dependency sets replaced with `BTreeSet`.
- **Invariant enforcement**: soft-skip `continue` → `expect("BUG: ...")` in `check_rule_types` and `infer_rule_types`; dead `cast_ratio_to_unit` measure-family branch removed; AST `source_location` validated at `Graph::build` entry.
- **BigInt allocation**: removed `unsafe` block; uses safe fallible allocation.
- **Explanation causes**: flipped conditions state the true form; implicit unit reconciliation shown as equivalence facts.

## [0.8.20] - 2026-06-19

0.8.20 CI-gates every ```lemma fence in the repo and adds offline registry fixtures for tests.

### Added

- **`documentation_fences` integration test**: parses, loads, and runs every ```lemma fence in repo `*.md` / `*.txt` files.
- **`LemmaBase::test()` / `with_fixture_dir`**: offline registry backed by bundled fixtures in `engine/tests/registry_fixtures/` (no network).
- **`lemma lsp` in CLI docs**: documents the language server command.

### Changed

- **Documentation overhaul**: registry examples and test fixtures migrated from `@lemma/std` to `@iso/countries`; embedded stdlib remains `uses lemma units`.
- **README direction**: inversion listed as planned work rather than already exposed.

### Removed

- **Internal plan documents** under `cli/documentation/plans/` (5 files).

## [0.8.19] - 2026-06-11

0.8.19 fixes registry resolution and measure planning/materialization bugs; removes a redundant SDK method.

### Added

- **Measure ceil/floor/round/abs**: preserve operand unit.

### Fixed

- **Registry resolve skips non-`@` repository qualifiers**: workspace-local repository references no longer trigger registry fetches.
- **Decomposition promotion**: binding aliases no longer collide across measure families.
- **Materialization**: converted quantities honor type `decimals`; decimal overflow vetoes the rule.
- **Inherited units**: conflicting inherited unit definitions rejected at planning.
- **Unit-index validation**: structural plan checks run at planning and deserialize, not first `run`.

### Removed

- **`Engine.repositories()` / `Lemma.repositories/1`**: returned only `{ name, dependency }` per loaded repository: the same fields already on `list()[].repository`. Use `list()` for loaded-repo discovery.

## [0.8.18] - 2026-06-10

0.8.18 completes the recorded-execution explanation architecture: explanations now read all runtime facts (register values, branch decisions, winning arm) from a recorded execution of the rule's source-shaped instruction stream: they never re-evaluate expressions. The language server is unified into the `lemma` CLI binary, eliminating the standalone `lsp` crate.

### Added

- **Explanations from recorded execution**: each rule now carries a second instruction stream (`source_instructions`) compiled from the unoptimized source expression graph. When explanations are requested the VM executes this stream, records a `RuleRecording` (register values, `BranchDecision` per `JumpIfFalse`, winning `Return` pc), and the explanation builder reads that recording: it never calls back into the evaluator. This makes it structurally impossible for an explanation to disagree with its result.
- **Arm and conversion tags on instructions**: `Instructions` now carries `arm_tags` (mapping each `JumpIfFalse`/`Return` to a source branch index and `ArmRole`) and `conversion_tags` (mapping `UnitConversion` instructions to their source context). These let the explanation builder correlate recorded execution with source structure without re-parsing.
- **`UnitEquivalence` explanation node**: implicit unit conversions inside arithmetic now emit an equivalence fact (`1 mile is 1609.344 meter`) as a child node, so cross-unit math is auditable without external lookup tables.
- **`result` field on `Rule` explanation node**: every rule explanation now includes the computed result as a formatted string alongside the body and causes.
- **Cause `children`**: `Cause` nodes now carry child `ExplanationNode`s showing the data values and embedded rule explanations that drove the condition.
- **Negated-condition causes as true facts**: a failed comparison is flipped to its complement (`distance < 5 mile` that failed → `distance >= 5 mile`) so the explanation states what held rather than what was tested.
- **Differential optimization test suite** (`engine/tests/differential_optimize.rs`): pins the optimized and source instruction streams to identical results across the test corpus, catching optimizer divergence automatically.
- **LSP built into the CLI**: the language server now compiles directly into the `lemma` binary (`cli/src/lsp/`) using `tower-lsp` instead of depending on the separate `lsp` crate. `lemma lsp` works as before: editors need no configuration changes.

### Changed

- **Explanation builder reads recordings, not the evaluator**: `winning_source_branch_and_causes` and the body walker receive an `ExplainCtx` containing the immutable `EvaluationContext` and `RuleRecording`, removing the `&mut` evaluator dependency that allowed re-evaluation divergence.
- **`branch_semantics` functions `and_conjunct_outcome` / `or_disjunct_outcome` are now `#[cfg(test)]`**: the explanation walker no longer calls them at runtime: they remain as executable specifications verified by unit tests.
- **Instruction stream version bumped to 2**: `INSTRUCTIONS_VERSION` incremented for the new `arm_tags`, `conversion_tags`, and `source_instructions` fields; stale serialized plans are rejected at load.
- **Identity conversions omitted from explanations**: when an operand is already in the target unit, the redundant source step is suppressed.
- **Conversion multipliers prefer decimal display**: unit factors that round-trip exactly through decimal render as `1.60934` rather than a rational fraction.
- **Release workflow**: increased crates.io index propagation wait (30 s → 60 s) to reduce transient publish failures in CI.

### Removed

- **`lsp` crate dependency from CLI**: `cli/Cargo.toml` no longer depends on the workspace `lsp` crate; `tower-lsp` is used directly.
- **`unique_data_value_by_name`**: the fallback data-path lookup used by the old re-evaluating explanation walker is removed.
- **Source expression re-evaluation in explanations**: `resolve_source_expression_values` is no longer called by the explanation builder (the function remains for other internal uses).

## [0.8.17] - 2026-06-10

0.8.17 replaces tree-walking evaluation with a compiled virtual machine, makes exact math hold at any magnitude and gives every result a machine-readable explanation. Planning now compiles each rule into a validated instruction stream that a register-based VM executes, so evaluation costs only what the requested rules cost: the engine skips unrequested rules and builds explanations only on demand. Execution plans are no longer cloned per request. Larger calculations whose intermediate values exceed machine-integer range stay exact instead of switching to approximation. Current measured performance is published in [`cli/documentation/reference/benchmarks/`](cli/documentation/reference/benchmarks/).

### Added

- **Explanations fit for audit trails**: every rule result carries a flat explanation object holding the rule's body, its operand values, the branch that applied, and the condition that vetoed. The format is specified in the consumer API schema ([`engine/schemas/api.v1.json`](engine/schemas/api.v1.json)); the previous trace format was undocumented and is replaced.
- **Explanations read recorded execution, never re-evaluate**: when explanations are requested, the engine executes a source-shaped instruction stream (compiled from the same inlined rule equation with the optimizer's rewrite passes skipped) and records what happened: branch decisions, the winning arm, register values. The explanation is rendered purely from source structure plus that recording, and the recorded run's result is the response result, so an explanation can never disagree with the answer it explains. The previous implementation re-evaluated source expressions in a parallel interpreter, which could silently diverge from the VM. A differential test suite pins both instruction streams to identical results across the test corpus and documentation examples.
- **Explanations state causes as facts**: evaluated unless conditions appear as true statements: a failed `distance < 5 mile` is stated as `distance >= 5 mile`, with the data values that drove them as children. Causes render at the rule level (they explain branch selection, not the body computation), literal operands are no longer repeated below expressions that already display them, embedded rule references show `name: result` and carry their full explanation tree wherever they appear. Implicit unit reconciliation inside arithmetic and comparisons is stated as an equivalence fact (`1 mile is 1609.344 meter`, decimal when exact) so cross-unit math is followable without external lookup tables; identity conversions and steps that would restate an already-visible value are omitted. JSON consumers: `causes[].condition` now holds the true-form condition expression instead of a datum name, `causes[].children`, rule-node `result`, and the `unit_equivalence` node are new, and the wrapping `compose` node duplicating the rule body is gone (operands are direct children).
- **One-binary editor setup**: installing the `lemma` CLI is now the only requirement for editor support: the new `lemma lsp` subcommand starts the language server over stdio. This removes the separate language-server binary and the version skew it allowed.
- **A shared server survives bad specs**: a service evaluating specs it did not author can no longer be hung or crashed by them. Self-doubling rule chains are rejected at planning with a resource-limit error (`ResourceLimits::max_normalized_expression_nodes`, default 30,000) instead of exhausting memory; tampered or stale serialized execution plans are rejected at load by full instruction validation instead of crashing the virtual machine; a step budget halts instruction streams that loop.
- **Reproducible performance reports**: `cargo benchmarks <engine|cli|all>` regenerates the engine and CLI benchmark reports in [`cli/documentation/reference/benchmarks/`](cli/documentation/reference/benchmarks/), so the published numbers can be independently re-measured from the repository.

### Changed

- **Compiled virtual machine**: rules are compiled at planning into register-based instruction streams that the engine executes directly, replacing per-request tree-walking of the expression graph. Compilation happens once per plan; evaluation then dispatches flat instructions over a register file. Run output is unchanged.
- **Greater precision for math with large numbers**: financial and scientific calculations whose intermediate values grow very large now stay exact end to end. Previously, magnitudes were bounded by `i128` (~1.7×10³⁸) and arithmetic beyond that bound fell back to decimal approximation; that fallback is gone. A calculation that genuinely exhausts memory vetoes the affected rule with `out of memory` rather than taking the process down. Transcendental functions (`sqrt`, `sin`, `log`, …) compute in decimal as before; see [`cli/documentation/learn/precision.md`](cli/documentation/learn/precision.md).
- **Improved performance**: callers that need one answer no longer pay for the whole spec. Evaluation computes only the requested rules (`rules: Option<&[String]>` on `Engine::run` / `Engine::run_plan`), explanations are built only when `explain` is set, and immutable plans (`DataOverlay`) remove the per-request plan clone; the VM (above) removes per-request expression-tree walking. On the benchmark specs, a single-rule evaluation measures 20–169 µs where 0.8.16 measured 285 µs–6.2 ms evaluating every rule with per-call JSON parsing: methodology and numbers in [`cli/documentation/reference/benchmarks/engine.md`](cli/documentation/reference/benchmarks/engine.md). API: `None` means all local rules, and `lemma::plan(context)` is now `lemma::plan(context, &ResourceLimits)`.
- **Plans serve concurrent requests**: an `ExecutionPlan` is immutable: data values ride alongside in a `DataOverlay` instead of mutating the plan, so one compiled plan can be shared across requests and memory allocation is reduced. Run output unchanged.
- **Decisions always show what they depended on**: the optimizer can no longer change which inputs a result requires: algebraic folds (`x * 0`, `false and …`, …) apply only to literal operands, so `rule r: x * 0` still requires `x` and vetoes when it is missing. `response.data` again lists the effective values of the data behind the requested rules (it had regressed to always empty). Together these guarantee an auditor sees the true inputs of every decision.
- **Consistent explanations**: a result exceeding the decimal output limit now vetoes identically in downstream references, `is veto` checks, explanations, and the response: previously these could disagree. Explanations of vetoed unless conditions now name the vetoing condition and carry its veto instead of describing a branch that never ran. Callers and auditors can no longer receive contradictory accounts of the same evaluation.
- **Range error messages**: mixed-type range literals (`data x: 1 ... yes`), text range literals, type references into a spec that failed its own type resolution, and temporal slices that change a type mid-history now fail planning with a descriptive error where they previously crashed the engine.
- **LSP integration**: extensions call `lemma lsp`; requires a globally installed `lemma` CLI. Release the CLI before publishing the extension update. `cargo lsp` (`xtask`) release-builds `lemma` accordingly.
- **Honest cross-language benchmarks**: the Lemma-vs-Python latency ratio compares per-request evaluation on identical inline inputs: compile/import once, then timed eval on both sides (like C vs Python). Lemma compile (parse + plan) is reported separately. Python ports use exact `fractions.Fraction` arithmetic matching Lemma's rational model.

### Removed

- **Dependencies**: `num-rational`, `num-integer`, `postcard`, `sha2`, and `boolean_expression` dropped from the engine; `proptest` and `insta` dropped from dev-dependencies. Fewer third-party crates to audit and update.
- **Legacy trace API**: `EvaluationTrace` / `TraceNode`, `format_provenance_explanation`, and `Response::filter_rules` are replaced by the explanation object, `format_explanation`, and the `rules` evaluation parameter.
- **Inversion module**: the experimental inversion API was unfinished and has been removed from this release. `Engine::invert`, Elixir `Lemma.invert`, and the `lemma_invert` NIF are no longer available. Inversion will return in a future release.

## [0.8.16] - 2026-06-03

0.8.16 makes unit math smarter and the API simpler. Measure arithmetic now flows across types (`rule wage: rate * hour` resolves to a money amount on its own) and every measure or ratio result reports all of its declared units, so callers read the unit they want instead of passing display-conversion flags. Calendar periods (year, month) are now ordinary measure units from the standard library, and spec authors set values on imported specs with the clearer `with` keyword.

```lemma
spec employment_contract

data salary: measure
  -> unit eur: 1

rule net:
  salary * 1.3


spec employment

uses contract: employment_contract
  -> with salary: 5_000 eur

rule net_salary:
  contract.net
```

### Added

- **Cross-type measure arithmetic**: multiplying or dividing quantities of different types now produces the right unit automatically and promotes the result to a matching named type when one exists in scope (e.g. `rate * hour` → money). Ambiguous results are rejected at planning rather than guessed.
- **Cross-type measure comparison**: dimensionally equal quantities (e.g. a per-hour rate vs a per-minute rate) compare correctly in rule conditions and inversion.
- **Named type ranges**: declare a range over any rangeable named type, e.g. `data estimate: money range`. Unsupported bases (`text range`, …) are rejected at planning.
- **`time range`**: half-open time-of-day intervals such as `09:00...17:00`, with `in` containment and span in duration units. Endpoints must share a timezone; reversed literals do not wrap past midnight.
- **Measure-range span**: any specialized `measure range` (mass, money, duration, …) projects its width with `(lo...hi) as <unit> as number` when the unit is in the same family; cross-family span is rejected.
- **Structured data input**: JSON unit maps (`{"eur": "84"}`) are accepted at the CLI, HTTP, and WASM boundaries.

### Changed

- **Binding keyword `fill` → `with`**: set values on an imported spec with `with alias.field: …`. Local `with name: …` is rejected: use `data` for slots in the current spec.
- **In-spec unit conversion only**: display-time conversion flags (`lemma run --as`, HTTP `as_units`, WASM `rule_result_units`) are removed. Convert with `as <unit>` in the spec; measure and ratio rule results now return every declared unit as a map.
- **Calendar periods are units**: year and month are measure units in the standard library via `uses lemma units` (`units.calendar`). The standalone `calendar` and `calendar range` types are removed; a calendar range comes from `units.calendar -> default 18 year...67 year` or inline literals like `18 year...67 year`. The names `month`, `year`, `week`, and `day` are reserved for calendar/duration units.
- **No canonical unit required**: a `measure` type no longer needs a factor-1 unit; magnitudes stay anchored to the units you declare.
- **Compound unit display**: results whose unit is a combination render in operator style (e.g. `26.66… eur·hour/minute`); single-unit values stay `<magnitude> <unit>`.

### Fixed

- Unit-conversion explanations no longer drop a step when both the source and target units are explicitly declared.
- Comparing dimensionally compatible quantities of different types during inversion no longer crashes.

### Breaking

- **`fill` → `with`**: update binding rows and tooling; the serde `DataValue` tag is now `"with"`. A bare `with name:` / `fill name:` (no import alias) is a parse error.
- **Display-conversion API removed**: drop `--as`, `as_units`, `rule_result_units`, and `EvaluationRequest`; read the unit you need from each rule result's unit map (`results.<rule>.measure`, etc.). Evaluate/load no longer accept legacy `{value, unit}` payloads: use unit maps.
- **Calendar types removed**: replace `data band: calendar range` with `uses lemma units` and `data band: units.calendar -> default 18 year...67 year`. The API `kind` tags `calendar` and `calendar_range` are gone.

## [0.8.15] - 2026-05-25

### Added

- **Cross-type result unit derivation via symbolic unit signatures**: arithmetic between named measure types now derives a result unit from the user-chosen operand units. `batch_size_ce / packaging_speed` (with `packaging_speed` declared as `ce/minute`) produces `<n> minute` directly, with no `as <unit>` cast required. Combined signatures that resolve unambiguously to a single named unit in scope auto-promote the anonymous intermediate to that named type; ambiguous signatures (the same composite signature matching units in two distinct types) are now a planning error that asks the spec to rename one of the conflicting units or differentiate the factor.
- **Unified ratio units across types**: same unit name (e.g. `percent`, `permille`, `basis_points`) may be reused across distinct `ratio` typedefs in the same spec as long as the conversion factors match. Mismatched factors still error at planning. Built-in `percent` / `permille` collisions across multiple `data: ratio` fields are now valid; cross-type ratio rule-result conversion (`lemma run --as rule:unit`) works across the unified unit space.
- **Ratio range defaults**: ratio ranges may declare a default literal range, e.g. `data band: ratio range -> default 10%...50%`. The default participates in schema (`SpecSchema.data[].default`) the same way scalar ratio defaults do.
- **LSP navigation for `uses` references**: a `uses @org/repo spec` line becomes a single clickable link that jumps to the resolved dependency file in `lemma_deps/` at the spec's starting line; hover shows the LemmaBase URL. `uses lemma units` opens an on-demand snapshot at `lemma_deps/lemma.std`.
- **`cli/documentation/llms.txt`**: authoring guide for LLMs translating natural-language policy into Lemma specs. Linked from `cli/documentation/index.md` and the root README.
- **`lemma` CLI on npm**: install without Rust via `npm install -g lemma` or run ad-hoc with `npx lemma`. The umbrella `lemma` package resolves a per-platform binary from `@lemmabase/cli-{linux,darwin,win32}-{x64,arm64}` optional dependencies; no postinstall scripts, works offline once installed.

### Changed

- **Per-measure-type unit normalisation removed**: the engine no longer rescales a measure's natural-factor units to a per-type canonical at planning. Stored magnitudes follow the unit declarations as written; cross-type arithmetic combines natural factors directly, so `1 ce_per_minute * 1 minute` now lands on `1 ce` rather than going through an opaque per-type scale. Specs that relied on hidden rescaling for derived types lacking a factor-1 unit must add one (e.g. declare the canonical base unit explicitly) so that result magnitudes remain anchored to a known unit. No user-visible value change for specs whose canonical unit was already factor 1.
- **Case-insensitive logical identifiers**: spec, data, rule, unit, and repo names are canonicalised to lowercase at parse. `repo` blocks that differ only by case are merged. API surfaces (spec lookup, data override keys, `rule_result_units` keys) lowercase inputs at the boundary; internal `eq_ignore_ascii_case` lookups are replaced with exact match on canonical names. The formatter emits identifiers in lowercase.
- Test registry references and the `12_registry_references` integration example modernised to `uses lemma units` plus reformatted `uses @iso/countries alpha2` blocks.
- Quality CI workflow declares an explicit `contents: read` permission.

### Fixed

- Local test runs no longer load the embedded stdlib twice (deduplicated stdlib include when validating workspaces that already reference `lemma units`).
- Ratio typedef `default` now requires a unit (matching `minimum` / `maximum` and the 0.8.14 contract): `-> default 0.015` is rejected; use `-> default 1.5%` or `-> default 500 basis_points`.

### Breaking

- **Workspace dependency directory renamed from `.deps/` to `lemma_deps/`**. Move any existing `.deps/` content into `lemma_deps/`; old `.deps/` directories are no longer recognised. The public `LEMMA_DEPS_DIR_NAME` constant in `lemma::deps` is the single source of truth. Embedded stdlib snapshot path moved from `engine/src/lemma/si.lemma` to `engine/src/lemma/units.lemma.std` (and surfaces in workspaces as `lemma_deps/lemma.std`).
- **Identifier canonicalisation is lossy**: any integrator that round-tripped mixed-case identifiers through the engine (API calls, override maps, rule-result unit maps) now receives lowercase. Callers comparing identifiers case-sensitively to engine output must lowercase their side too.

## [0.8.14] - 2026-05-21

- Branch on failed rules: `is veto` / `is not veto` (e.g. `unless price is veto then fallback`).
- Return a rule’s result in another unit without changing the spec: CLI `lemma run --as rule:unit`, HTTP `?as_units=rule:unit,...`, MCP/WASM `rule_result_units` (measure conversion or ratio relabel).
- Time: elapsed intervals via `uses lemma units` and types like `units.duration` (no built-in `duration` type); calendar periods (`year`, `month`, `week`) on **calendar** and **date** types, not mixed with elapsed durations.
- **Calendar** type and **calendar range** for calendar-aware periods; **date**, **number**, **measure**, and **ratio** ranges with half-open `lo...hi`; width via `(lo...hi) as <unit>` for number, duration measure, and ratio ranges.
- Compound measure units (e.g. rates built from SI units in `uses lemma units`).
- Arithmetic stays exact until API output; JSON magnitudes are decimal strings (see `cli/documentation/learn/precision.md`). Division by zero in rule bodies is rejected at planning time.

### Breaking (0.8.13 → 0.8.14)

- `scale` → `measure` (and `scale range` → `measure range`) in specs and API `kind` tags.
- `uses lemma` → `uses lemma units`; stdlib is embedded `repo lemma` / `spec units` (`units.duration`, `units.length`, …).
- `Engine::run`, `run_plan`, `run_plan_without_defaults`, and `evaluate_plan` take `EvaluationRequest` after `record_operations`: pass `EvaluationRequest::default()` when you do not need display conversion.
- Value-copy rows use `fill` (removed `from` keyword); integrators: `rule_result_measure_units` → `rule_result_units`.
- Ratio typedef `minimum` / `maximum` / `default` must include units (`10%`, not bare `10`).

## [0.8.13] - 2026-05-06

### Added

- Public `lemma::deps`: `lemma_deps_dir`, `relative_dependency_cache_path`, `dependency_identifier_from_dependency_path`, `dependency_cache_file`: `.deps/` layout shared by CLI fetch, workspace load, and LSP.
- `cargo lsp` (`xtask`): release-build `lemma`, then `npm ci` + `npm run compile` in `engine/lsp/editors/vscode`; `cargo lsp vsix` runs `npm run package` and prints the newest `.vsix` path.
- `@lemmabase/lemma-engine` npm bundle: `LspClient.didClose` sends `textDocument/didClose`.

### Changed

**Engine public API**
- Removed `Engine::list_specs()`. Use `Engine::get_workspace()` or `Engine::get_repository(qualifier)` instead: both return `ResolvedRepository { repository: Arc<LemmaRepository>, specs: Vec<LemmaSpecSet> }`.
- `Engine::get_workspace()` returns `ResolvedRepository` (was `Arc<LemmaRepository>`).
- `Engine::get_repository(qualifier)` returns `Result<ResolvedRepository, Error>` (was `Result<Arc<LemmaRepository>, Error>`).
- `Engine::list()` returns `Vec<ResolvedRepository>` (was `Vec<Arc<LemmaRepository>>`).
- `Engine::load(code, source_type)` replaces the old `load(HashMap<SourceType, String>)`. Single source, single call.
- `Engine::load_batch(sources, dependency)` replaces `load_files` / `load_dependency`. Accepts `HashMap<SourceType, String>`.
- `collect_lemma_sources` replaces `collect_lemma_files` (filesystem path expansion helper).
- `ResourceLimits`: `max_sources` and `max_source_size_bytes` replace `max_files` and `max_file_size_bytes`; matching resource-limit error ids updated.
- `SourceType::Path` replaces `SourceType::File` (Serde variant `"path"` instead of `"file"`).
- `Engine::sources()` removed: error formatting uses `Error`'s `Display` impl directly.
- `repo: None` in `get_plan` / `get_spec` / `remove` means workspace (not global search).
- `ExecutionPlan::with_defaults` simplified; call order in `run_plan` is now `with_defaults()` then `set_data_values()`.
- `ResolvedRepository` / `Engine::list()` documented: `LemmaRepository` and each `LemmaSpec` carry `start_line` and `source_type` from parse/load.

**WASM / NPM package**
- WASM `Engine.list()` matches `Engine::list()` JSON (`ResolvedRepository[]`: each `specs` is `LemmaSpecSet[]`; each set’s `specs` is `LemmaSpec[]` with full AST nodes, not flat catalog rows). `Engine.schema` / `Engine.run` take optional `repository` first (workspace when `null`/empty), matching the Rust engine.
- Various improvements to the LSP and syntax highlighting (removed redundant TM)

**Hex**
- `Lemma.list/1` returns specs grouped by repository via `Engine::list()`; each `repository` and each spec row includes `start_line` and `attribute` (load source label).
- Moved `temporal_api_sources` and `generate_openapi` to `Lemma.OpenAPI` module.
- Engine limits map keys: `max_sources` and `max_source_size_bytes` replace `max_files` and `max_file_size_bytes`.

**Parsing / AST**

- Removed the unused `TokenKind::DurationKw` surface and `PrimitiveKind::Duration` / `ConversionTarget::Duration` AST variants: the word `duration` is a normal identifier (e.g. a typedef may be named `duration`). The old built-in duration value/type shapes are gone; time periods are **measure** values whose type declares `-> trait duration` (canonical **second**), carried as `Value::Measure` / `ValueKind::Measure` only.
- `parse_value_from_string` has no separate duration primitive; duration-shaped values are measure literals resolved against in-scope trait-duration quantities.
- On measure types that declare `-> trait duration`, `minimum`, `maximum`, and `default` constraints accept legacy duration-shaped literals and normalize them through the measure unit table (or canonical base when the unit name is spelled differently).
- Removed the `-> precision` type constraint command on `measure` and `number` types (use `-> decimals` for decimal-place limits).
- Schema `units[]` on `measure` and `ratio` types include per-unit `minimum`, `maximum`, and `default` magnitudes (type-level bounds stay canonical).
- `DataValue::Fill` with `FillRhs` (`Literal` | `Reference`): every `fill` row uses this variant so `fill` is never encoded as `Definition`. Literal and reference right-hand sides for `fill` share no AST shape with `data …: <literal>`.
- `SpecRef` records optional `repository_span` and `target_span` (serde omits when absent) for tooling; parser fills spans on registry qualifiers and spec-reference targets.

**Formatter**

- Spec bodies indent `meta`, sorted `data`, and each rule line consistently; `data` definitions with `->` constraints wrap constraints onto indented continuation lines under the head.

**LSP**

- `documentLink` uses parsed `SpecRef` spans: registry URL on the qualifier span when available; on native, resolved target opens the dependency file (`SourceType::Path` when known, else `.deps` cache path) with `#L<start_line>`.
- Workspace tracks a host root for those paths; file discovery includes `.deps/**/*.lemma` (other dot-directories still skipped). Debounced validation loads fetched bundles under `.deps/` like the CLI when present.
- Removed regex-based `spec_links` module in favor of AST-driven links.

**CLI**

- Fetch and workspace loading call `lemma::deps::*` instead of duplicate helpers.

**VS Code extension**

- Ships `LICENSE` alongside the extension manifest.

## [0.8.12] - 2026-04-28

### Fixed

- **Hex publish**: the standalone `Cargo.toml` rewrite for the published Hex tarball now also rewrites `lemma-openapi` from a workspace path dep to the matching registry version, mirroring the existing `lemma-engine` rewrite. Without this, end users compiling from the Hex tarball (or `mix hex.publish`'s own verification compile) saw two distinct `lemma-engine` instances (one pulled from crates.io via `lemma_hex`, one from the local path via `lemma-openapi`) producing type mismatches on shared types like `Engine` and `DateTimeValue`.

### Changed

- **Schema: prefilled vs default vs supplied**: `SpecSchema` `DataEntry` replaces `bound_value` with `prefilled` (spec literal or literal `with` binding), adds `supplied` (caller overlay when building schema), and keeps `default` (`-> default ...` suggestion only). Branch-skip analysis still uses caller overlay only; prefilled values do not prune unless arms.
- **Evaluator**: Reference resolution copies only from the target path's binding; it does not read `local_default` (defaults are plan-prep only).
- **npm release workflow**: `publish-npm` now uses npm Trusted Publishing (OIDC) via `npm/publish@v1.0.1` with `id-token: write`, eliminating the long-lived `NPM_TOKEN` secret and the `EOTP` 2FA failure mode for automation.
- **npm package metadata**: `engine/packages/npm/build.js` emits `repository.url` as `git+https://github.com/lemma/lemma.git`, silencing npm's autocorrect warning on publish.

## [0.8.11] - 2026-04-28

### Added

**Data references (value-copy)**
- New `DataValue::Reference` AST variant: `data license2: l.other` or `data i.slot: src` copies the value of another data or rule result into the declared name. Dotted RHS paths always produce a reference; a non-dotted RHS in a binding LHS (e.g. `data i.slot: src`) also produces a reference. `data x: someident` without a dotted path or binding LHS remains a type annotation.
- Reference targets may be data paths or rule results. Rule-target references are resolved lazily in topological order at evaluation time.
- Local `-> ...` constraints on a reference (e.g. `data clamped: l.price -> maximum 1000 eur`) are merged with the LHS-declared type and validated against the copied value at runtime: a violation produces a Veto, not a planning error.
- `-> default N` on a reference supplies a fallback when the target has no value (missing input or rule veto). The default is also surfaced in the spec schema (`SpecSchema.data[].default`).
- Planning rejects a reference whose LHS-declared measure family differs from the target's family (e.g. `eur` vs `celsius`): same `measure` discriminant is no longer sufficient.
- Runtime `LiteralValue` stored under a reference path carries the reference's `resolved_type` (LHS-merged), not the target's looser type.
- `engine/tests/data_references.rs` covers the full reference surface: value copy, chain resolution, user-value override, cycle detection, type mismatch, rule-target lazy resolution, measure-family mismatch, local default in schema, runtime type invariant.

**Temporal ranges**
- `Engine::get_spec_set`, `LemmaSpecSet::iter_with_ranges`, `Context::iter_with_ranges`, `Engine::list_specs_with_ranges`: catalog queries returning half-open `[effective_from, effective_to)` ranges per temporal version.
- HTTP schema JSON `versions[]`: `effective_to` alongside `effective_from`. OpenAPI: `x-effective-from` / `x-effective-to` on spec path items; `versions` schema documents both bounds; legacy `/schema/*` routes omitted from generated OpenAPI.
- Hex `Lemma.list/1`: `:effective_to` per entry. WASM `WasmEngine::list`: compact `{name, effective_from, effective_to}`.
- `engine/tests/temporal_range_references.rs`: blueprint §2.1 test suite: qualified ref transitive subtree resolution, qualified-only edges do not split consumer slices, qualified ref skips coverage requirement, unqualified still requires full-range coverage, mixed qualified/unqualified slice counts, qualified type-import instant isolation.

**Literal layer**
- `MeasureUnits` / `RatioUnits` structs replacing unstructured vecs; `MeasureUnit` / `RatioUnit` carry name + factor.
- Stricter `NumberWithUnit` and `RatioLiteral` parsing: unit must be present for measure and ratio literals.

**CLI and tooling**
- Interactive mode improvements.
- Veto type enum for classification in responses.

**Documentation**
- `cli/documentation/blueprint.md`: normative semantics document covering goals, temporal composition, planning architecture, feature catalog.
- `cli/documentation/reference.md`: new "Data References" section; corrected text / duration type command tables; duration gains `minimum` / `maximum`.

### Changed

**Terminology**
- `fact` / `type` keywords unified into `data` everywhere: integration examples (`01_simple_data.lemma`), engine tests (`data_bindings`), fuzz targets (`fuzz_data_bindings`), all docs and examples.

**Planning subsystem**
- Major refactor: `graph.rs`, `execution_plan.rs`, `semantics.rs`: consolidated from standalone `fingerprint`, `temporal`, `types`, `validation`, `slice_interface` modules into core planning files.
- New `PageSetId` module for parsing and identifying spec-set identifiers.
- New `discovery` module: `resolve_spec_ref`, `dependency_edges`, `validate_dependency_interfaces`, `build_dag_for_spec` for topological sort and cycle detection.
- `LemmaSpecSet`: `effective_range`, `temporal_boundaries`, `effective_dates`, `coverage_gaps` for temporal slice computation.
- `SpecSchema.data[].default` now uses `DataDefinition::schema_default()`, which surfaces `-> default N` from both `TypeDeclaration` and `Reference` entries. Previously references silently dropped their declared default.
- `CommandArg` enum collapsed to `Literal(Value)`: command arguments are directly typed literals rather than raw strings.

**Types**
- `TypePageification::Text` drops `minimum` / `maximum` length-range constraints; only `length` (exact match) remains. Specs using `text -> minimum N` or `text -> maximum N` are rejected at planning.
- `TypePageification::Duration` gains `minimum` / `maximum`.
- Reference kind compatibility check replaced discriminant-only comparison with `has_same_base_type` + `same_measure_family`: measure types in different families are now correctly rejected.

**Inversion subsystem**
- Refactored into separate modules: constraints, domain, solve, world, target.

**Other**
- Parser, lexer, AST, evaluation, formatting improvements.
- LSP: workspace, spec links, server improvements.
- OpenAPI crate rewrite.
- Hex NIF native API and tests.
- npm package renamed `@lemmabase/lemma-engine`; repository moved to `github.com/lemma/lemma`.

### Removed

- `engine/tests/wasm_build.rs`.
- Tracked scratch files `plan.txt`, `deleted_tests.txt`.
- Superseded engine integration tests: `bdd`, cross-spec interface contract, end-to-end, older inversion suites, `type_propagation`, `missing_fact_propagation` (replaced by focused missing-data tests).
- `cli/tests/integrations/interactive.rs` (superseded by interactive mode tests).
- `cli/documentation/plans/temporal_ranges_blueprint_alignment.md` and `temporal_ranges_tests.md` (implementation complete; absorbed into `blueprint.md §2.1` and `engine/tests/temporal_range_references.rs`).
- `cli/documentation/plans/tables.md` (obsolete syntax; tables not yet implemented; direction noted in `blueprint.md §3.14`).
- `TypePageification::Text` `minimum` / `maximum` length commands (breaking change; use `length` for exact length).

## [0.8.10] - 2026-03-31

### Added

- Nix flake dev shell (Rust from `rust-toolchain.toml`, cargo-nextest, cargo-deny, wasm-pack, Node 24, Elixir, nixpkgs-fmt formatter) plus `flake.lock`.
- `rust-toolchain.toml`: `wasm32-unknown-unknown` target.
- Test cases for temporal type imports.
- `ExecutionPlan.sources`: keyed `PageSources` map (`IndexMap<(name, effective_from), source>`) with AST-reconstructed canonical source for every spec in the plan. Custom serde serializes as `[{name, effective_from, source}]` for downstream consumers.

### Changed

- CLI: workspace or `.lemma` file is a positional argument (`run`/`schema`/`fetch [source] [spec]…`, `list`/`server`/`mcp [source]`); `-d`/`--dir` removed. Page auto-selected when the source defines exactly one spec; multiple specs without a name yield an error listing names (or use `-i`). Lemma source from filesystem only; positional `-` is rejected (not a valid path).
- Planning: `DataDefinition::SpecRef.resolved_plan_hash` is a required `String`; fingerprints always build `PageId` from it (no optional fallback to bare spec name).
- Graph / types: missing plan hash on type-import or spec-reference binding yields validation errors instead of `unreachable!` when a dependency spec failed validation or is absent from the hash registry.
- `build_graph` test helper pre-plans dependency specs so `PlanHashRegistry` matches topological `plan()` behavior.
- `.gitignore`: `result` / `result-*` (Nix build outputs).
- Fixes for temporal type imports, to properly pin and resolve them.
- Fix for docker image building in CI.
- Formatter cleanup: deterministic output improvements.
- Deterministic fingerprinting on semantics.
- Type resolver: rename contributing-spec registration to `register_dependency_specs` to clarify scope.

### Removed

- `==` / `!=` syntax (use `=` and `!=` was already removed).
- Raw source text from operation records and expression evaluation (replaced by plan-level `sources`).

## [0.8.9] - 2026-03-30

### Changed

- Precompiled Hex NIFs: drop `x86_64-unknown-linux-musl` from the release build-nif-binaries matrix and RustlerPrecompiled `targets` (that triple cannot build this `cdylib`); Linux x86_64 uses `x86_64-unknown-linux-gnu` only.
- Hex README: precompiled Linux wording matches (gnu x86_64 + arm64).
- Workspace / crates / VS Code extension / lockfiles bumped to 0.8.9 (routine version alignment).
- Linux `lemma` CLI release assets are musl static only (`lemma-*-linux-musl.tar.gz`); publish-docker copies them into `FROM scratch`. GNU Linux CLI tarballs removed. Hex NIF prebuilds stay linux-gnu (`cdylib`).

## [0.8.8] - 2026-03-29

### Added

- Release workflow build-nif-binaries job: cross-build `lemma_hex` for macOS (arm64/x86_64), Linux (gnu arm64/x86_64, musl x86_64), Windows x86_64; package `.so`/`.dll` as versioned tarballs and upload to the `cli-v*` GitHub release.
- Hex package uses rustler_precompiled: consumers download matching NIFs from release assets; contributors can still compile from source with `LEMMA_BUILD_NIF=1` and Rust on `PATH`.
- publish-hex runs `mix rustler_precompiled.download Lemma.Native --all --print` (with `GITHUB_TOKEN`) so checksum files are generated before publish; job depends on build-nif-binaries completing.

### Changed

- Hex `mix.exs` OTP application `:lemma` → `:lemma_engine`; package `files` list includes checksum scripts and trimmed native sources for precompiled workflow.
- Hex README: documents precompiled targets and dev workflow (`LEMMA_BUILD_NIF=1` for `mix compile` / `mix precommit`).
- Workspace / crates / VS Code extension / lockfiles bumped to 0.8.8 (routine version alignment).

### Removed

- `engine/packages/hex/.mise.toml` (Erlang/Elixir pin no longer shipped in the package tree).

## [0.8.7] - 2026-03-28

### Added

- `PageId` type (`name` + `plan_hash`) with `Display` impl (`name~hash`); replaces ad-hoc `Arc<ExecutionPlan>` set and `format!` string concatenation in fingerprints.
- Execution plans now carry `dependencies: IndexSet<PageId>` populated from dependency rules in topological order.
- Six dependency-tracking unit tests: basic cross-spec, standalone, multiple deps, hash correctness, unused spec ref, and implicit dep via rules.

### Changed

- Cross-spec interface validation improvements and stricter test assertions.
- Fingerprint `spec_id` fields use `PageId::to_string()` instead of raw `format!("{}~{}", ...)`.

### Removed

- `serde(alias = "expected_hash_pin")` backwards-compat shim and its test.

## [0.8.6] - 2025-03-27

### Changed

- Hex publishes the Elixir package as `lemma_engine` instead of `lemma`. Replace `{:lemma, ...}` with `{:lemma_engine, ...}` in `mix.exs`, README, and the GitHub release workflow Elixir snippet; `mix.exs` sets `package` `name: "lemma_engine"`.
- Workspace and artifacts are bumped to 0.8.6 (root `Cargo.toml` / lockfile, `lemma-cli`, `lemma-engine`, `lemma-openapi`, `lsp`, VS Code `package.json` / lockfile, Hex `@version`).
- Root README rewrites the “Why Lemma?” and “What about AI?” sections: clearer story on rules vs systems, single source of truth, determinism and auditability, and how Lemma differs from approximate AI for compliance-style logic.

## [0.8.5] - 2025-03-27

### Added

- Cargo aliases `cargo bump`, `cargo verify`, and `cargo changelog` wired to xtask: centralized versions-bump (workspace semver + mirrored pins in CLI/OpenAPI/LSP manifests, Hex `mix.exs`, `engine/README.md`, VS Code `package.json`), versions-verify, and versions-diff (tag-to-tree or tag-range changelog helper).
- versions-verify step in the quality workflow lint job so CI matches local precommit.
- `xtask/README.md` and a maintainer Release version section in `cli/documentation/contributing.md`; `README.md` documents running versions-verify in precommit and using bump/verify when changing the release.

### Changed

- Workspace release 0.8.5 across crates, `Cargo.lock`, exact path-dep pins, Hex `@version`, engine README quick-start line, and VS Code extension version (aligned with the workspace release; release workflow no longer rewrites extension version in a separate Node step).
- `cargo precommit` runs versions-verify before fmt, Clippy, nextest, and cargo-deny. Also triggers SDK precommits (npm precommit, mix precommit).
- Release workflow: Intel macOS build uses macos-15-intel instead of macos-13.
- Hex `mix.exs`: ex_doc added as a dev-only dependency; dependency ordering/lockfile updated.

### Removed

- Jekyll/GitHub Pages scaffolding: `cli/documentation/Gemfile` and `cli/documentation/_config.yml`.
