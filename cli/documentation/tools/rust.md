---
nav_title: Rust
nav_order: 10
---

# Rust

Install the full engine with a short local crate name.

```bash
cargo add lemma-engine --rename lemma
```

## Plan once and evaluate independent requests

```rust
use lemma::{data, Engine};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut engine = Engine::new();
    engine.load(("compensation.lemma", r#"
spec compensation
data base_salary: number
data bonus_rate: 10%
rule bonus: base_salary * bonus_rate
rule total: base_salary + bonus
"#))?;
    let plan = engine.plan("compensation")?;
    let effective_at = "2026-01-01";
    let evaluation_at = "2026-03-15T12:00:00Z";

    let answer = plan.evaluate(effective_at, evaluation_at, data! { "base_salary": 60000 })?;
    assert_eq!(answer["bonus"], 6000);
    assert_eq!(answer["total"], 66000);
    assert!(!answer["total"].explain().steps().is_empty());

    let incomplete = plan.evaluate(effective_at, evaluation_at, data! {})?;
    assert!(incomplete["total"].open().contains("base_salary"));
    Ok(())
}
```

`load` adds declarations to the catalog. Use `engine.validate()` to check the entire catalog
or `engine.plan` to resolve imports and check a selected root. A rejected input returns
an error. A valid request with missing data can return a violation, as in the second call.

The plan covers the whole spec family. Each call supplies two dates. `effective_at`
selects the root and unpinned imports. `evaluation_at` supplies the shared clock for
`now` and relative date expressions. Pass only business inputs in `data!`.

Use `plan.show(effective_at)?` for the selected declaration and `plan.input_schema(effective_at)?` for
a JSON Schema describing the inputs. Pass a list of objects for rows, as in
`data! { "staff": [{"salary": 60000}, {"salary": 45000}] }`. An explicit
empty list replaces all default rows. Use `answer.get("staff.2.salary")` for
the second row.

Read a typed result with `outcome.value()` and its ordered violation sources
with `outcome.violations()`. Use `outcome.format()` for display.
`outcome.required()` lists the data without which the outcome never has a value. `outcome.open()` holds the data without a value that can still give it one, and `outcome.known()` the data with a value that it can use. These and `outcome.explain()` compute their answers on demand.
`outcome.explain_to(levels)` stops after a number of levels of rules. Look up the
path of a step with `more` using `answer.rule(path)` to continue from there.

## Deploy compiled specifications

The default `compiler` feature includes the runtime and verified Core. To ship
only a compiled artifact, build it in CI and use a separate runtime application.

```toml
[dependencies]
lemma = { package = "lemma-engine", version = "0.12", default-features = false, features = ["runtime"] }
```

Load the artifact with `lemma::runtime::ExecutionPlan::from_bytes`. The loader
checks the bytes against the receiving application's limits before execution.

For direct program construction and evaluation with zero external dependencies,
select only `core` and import `lemma::core`.
