use super::{check_report, run_coverage_and_write, ReportConfig};
use std::path::Path;

pub const RESULTS_RELATIVE: &str = "target/coverage/engine.md";

/// The sources without `engine/src/core`, which the Lean proofs cover.
pub const INPUT_PATHS: &[&str] = &[
    "engine/src/allocation.rs",
    "engine/src/borrowed.rs",
    "engine/src/compiler",
    "engine/src/lib.rs",
    "engine/src/rational.rs",
    "engine/src/runtime",
    "engine/tests",
    "engine/Cargo.toml",
];

const METHODOLOGY: &str = "\
- Tool: [`cargo-llvm-cov`](https://github.com/taiki-e/cargo-llvm-cov) driving \
  [`cargo-nextest`](https://nexte.st/) on native (non-wasm) targets.
- Scope: `lemma-engine` library unit tests (`engine/src/**`) plus integration \
  tests (`engine/tests/**`) via `cargo llvm-cov nextest -p lemma-engine --lib --tests`, \
  without the core.
- Line, function, and region percentages come from LLVM source-based coverage.
- Each run clears prior coverage data for the target crate with `cargo llvm-cov clean`.
- Nextest runs tests in parallel by default. Set `NEXTEST_TEST_THREADS` to choose the worker count.
- The Nix nightly toolchain excludes the verified Core from instrumentation with `#[coverage(off)]`.";

const OUT_OF_SCOPE: &str = "\
### Out of scope

- The core (`engine/src/core`) and its unit tests: the Lean proofs cover it
- Scaling and timing tests run separately without instrumentation\n\
- Fuzz targets and foreign-language bindings
- CLI, LSP, OpenAPI, HTTP server and MCP";

const RELATED: &str = "\
- [CLI test coverage](cli.md)
- [Engine benchmarks](https://github.com/lemma/lemma/blob/main/cli/documentation/reference/benchmarks/engine.md)";

pub fn check(root: &Path) -> Result<(), String> {
    check_report(root, RESULTS_RELATIVE, INPUT_PATHS)
}

pub fn run(root: &Path) -> Result<(), String> {
    let config = ReportConfig {
        command_label: "engine",
        nav_title: "Engine test coverage",
        nav_order: 55,
        title: "Engine test coverage",
        results_relative: RESULTS_RELATIVE,
        src_prefix: "engine/src",
        input_paths: INPUT_PATHS,
        methodology: METHODOLOGY,
        out_of_scope: OUT_OF_SCOPE,
        related_docs: RELATED,
    };
    let functional = format!("not test(/^verified::/) & ({})", crate::functional_tests());
    run_coverage_and_write(
        root,
        &config,
        "lemma-engine",
        &["-p", "lemma-engine", "--lib", "--tests", "-E", &functional],
    )
}
