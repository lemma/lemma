---
nav_title: Engine test coverage
parent: Reference
nav_order: 55
---

# Engine test coverage

Open the [Quality run](https://github.com/lemma/lemma/actions/workflows/quality.yml) for the commit you want to inspect. Download the `coverage` artifact and open `engine.md`.

To measure the current checkout, run `nix develop -c cargo coverage engine`. The report is written to `target/coverage/engine.md`.
