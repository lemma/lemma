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
    let plan = engine.plan("compensation", "2026-01-01")?;

    let answer = plan.evaluate(data! { "base_salary": 60000 })?;
    assert_eq!(answer["bonus"], 6000);
    assert_eq!(answer["total"], 66000);
    assert!(!answer["total"].explain().steps().is_empty());

    let incomplete = plan.evaluate(data! {})?;
    assert!(incomplete["total"].needed().contains("base_salary"));
    Ok(())
}
```

`load` adds declarations to the catalog. Use `engine.validate()` to check the entire catalog
or `engine.plan` to resolve imports and check a selected root. A rejected input returns
an error. A valid request with missing data can return a violation, as in the second call.

The selection date picks the applicable declaration. A calculation that reads
`std.now` receives it as input. Each call starts with its own data.

Use `plan.show()` for the selected declaration and `plan.input_schema()` for
a JSON Schema describing the inputs. Pass a list of objects for rows, as in
`data! { "staff": [{"salary": 60000}, {"salary": 45000}] }`. An explicit
empty list replaces all default rows. Use `answer.get("staff.2.salary")` for
the second row.

Read a typed result with `outcome.value()` and its ordered violation sources
with `outcome.violations()`. Use `outcome.format()` for display.
`outcome.needed()` and `outcome.explain()` compute their answers on demand.

## Deploy compiled specifications

The default `compiler` feature includes the runtime and verified Core. To ship
only a compiled artifact, build it in CI and use a separate runtime application.

```toml
[dependencies]
lemma = { package = "lemma-engine", version = "0.12", default-features = false, features = ["runtime"] }
```

Load the artifact with `lemma::runtime::ExecutionPlan::from_bytes`. The loader
checks the bytes against the receiving application's limits before execution.
The [compiler](../../../engine/examples/compile_tax.rs) and
[runtime](../../../engine/examples/run_tax.rs) examples use the same artifact.

For direct program construction and evaluation with zero external dependencies,
select only `core` and import `lemma::core`. See the [Core example](../../../engine/examples/core_tax.rs).
