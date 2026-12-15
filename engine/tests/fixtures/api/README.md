# Engine wire fixtures

The engine schema is in `engine/schemas/api.v1.json`. Regenerate it with
`nix develop -c cargo run -p xtask -- schema`.

The `api_schema` tests compare `show_list.json`, `response_list.json` and
`explanation_list.json` with the selected plan, answer and selected drink
explanation for `../coffee_order_lists.lemma` on 2026-01-01. The same test
compares `show_minimal.json` with its inline sample.

The other arrays exercise individual wire types. They include structured
expressions, type descriptors, serialized specs, errors, values and
violations. The `api_fixture_coverage` tests validate every file against
the corresponding definition and check coverage by field and tag.
