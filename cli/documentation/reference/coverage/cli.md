---
nav_title: CLI test coverage
parent: Reference
nav_order: 56
---

# CLI test coverage

Open the [Quality run](https://github.com/lemma/lemma/actions/workflows/quality.yml) for the commit you want to inspect. Download the `coverage` artifact and open `cli.md`.

To measure the current checkout, run `nix develop -c cargo coverage cli`. The report is written to `target/coverage/cli.md`.
