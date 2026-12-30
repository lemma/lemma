#![recursion_limit = "512"]

mod benchmarks;
mod coverage;
mod hex_standalone;
mod llms;
mod lsp;
mod recursion;
mod schema;
mod todo_check;
mod verified;
mod versions;
mod versions_diff;
mod warnings;
mod zed;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn source_files(dir: &Path, extension: &str) -> Result<Vec<PathBuf>, String> {
    let mut pending = vec![dir.to_path_buf()];
    let mut files = Vec::new();
    while let Some(next) = pending.pop() {
        let entries =
            fs::read_dir(&next).map_err(|e| format!("read_dir {}: {e}", next.display()))?;
        for entry in entries {
            let path = entry
                .map_err(|e| format!("read_dir {}: {e}", next.display()))?
                .path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|ext| ext == extension) {
                files.push(path);
            }
        }
    }
    files.sort();
    Ok(files)
}

fn cargo_bin() -> String {
    std::env::var("CARGO").expect("BUG: xtask must run through cargo, which sets CARGO")
}

fn exit_for_child_status(status: std::process::ExitStatus, command: &str) -> ! {
    match status.code() {
        Some(code) => std::process::exit(code),
        None => panic!("{command} terminated by signal: {status}"),
    }
}

fn probe_succeeded(result: std::io::Result<std::process::ExitStatus>, tool: &str) -> bool {
    match result {
        Ok(status) => status.success(),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => false,
        Err(error) => panic!("failed to run {tool}: {error}"),
    }
}

fn run(args: &[&str]) {
    let status = Command::new(cargo_bin())
        .args(args)
        .status()
        .unwrap_or_else(|e| panic!("failed to run {} {:?}: {e}", cargo_bin(), args));
    if !status.success() {
        exit_for_child_status(status, &format!("{} {args:?}", cargo_bin()));
    }
}

fn run_publishable_package_gate() {
    // CI also compiles both archives together against Cargo's local package registry.
    for crate_name in ["lemma-engine", "lemma"] {
        let args = ["package", "-p", crate_name, "--list", "--allow-dirty"];
        let output = Command::new(cargo_bin())
            .args(args)
            .output()
            .unwrap_or_else(|e| panic!("failed to run {} {args:?}: {e}", cargo_bin()));
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        if !output.status.success() {
            print!("{combined}");
            exit_for_child_status(output.status, &format!("{} {args:?}", cargo_bin()));
        }
        if let Err(error) =
            warnings::reject_warnings_in_output(&format!("cargo {args:?}"), &combined)
        {
            print!("{combined}");
            eprintln!("{error}");
            std::process::exit(1);
        }
        let manifest =
            String::from_utf8(output.stdout).expect("BUG: Cargo package paths must be UTF-8");
        let files = manifest.lines().collect::<std::collections::BTreeSet<_>>();
        let required = match crate_name {
            "lemma-engine" => &[
                "src/core/lib.rs",
                "src/runtime/mod.rs",
                "src/compiler/mod.rs",
            ][..],
            "lemma" => &[
                "src/lsp/mod.rs",
                "src/openapi.rs",
                "src/mcp/mod.rs",
                "src/server/http.rs",
            ][..],
            _ => unreachable!("BUG: unrecognized release crate"),
        };
        for file in required {
            assert!(
                files.contains(file),
                "{crate_name} archive is missing {file}"
            );
        }
        for file in &files {
            assert!(
                !file.starts_with("packages/") && !file.starts_with("verification/"),
                "{crate_name} archive contains a development or distribution file: {file}"
            );
        }
        let file_count = files.len();
        eprintln!("package --list {crate_name}: ok ({file_count} files)");
    }
}

fn run_versions_verify() {
    let root = versions::workspace_root();
    if let Err(e) = versions::versions_verify(&root) {
        eprintln!("versions-verify: failed:\n{e}");
        std::process::exit(1);
    }
    eprintln!(
        "versions-verify: ok ({})",
        versions::read_workspace_version(&root)
            .expect("BUG: workspace version readable after versions_verify passed")
    );
}

const HEX_PACKAGE_DIR: &str = "engine/packages/elixir";
const NPM_WASM_DIR: &str = "engine/packages/npm";
const FUZZ_PACKAGE_DIR: &str = "engine/fuzz";
const FUZZ_TARGETS: &[&str] = &[
    "fuzz_parser",
    "fuzz_expressions",
    "fuzz_literals",
    "fuzz_data_bindings",
    "fuzz_lists_uses",
];
/// Wall-clock budget for `cargo precommit --fuzz`, split evenly across [`FUZZ_TARGETS`].
const FUZZ_BUDGET_SECS: u64 = 300;
/// Default wall-clock budget for `cargo fuzzing`. `fuzz_parser` gets half; the rest is
/// split across the other targets.
const FUZZING_DEFAULT_SECS: u64 = 3600;
const FUZZ_DICT: &str = "lemma.dict";
/// Writable corpus dir (gitignored). Must be first so libFuzzer writes here, not into seeds.
const FUZZ_PARSER_CORPUS: &str = "corpus/fuzz_parser";
const FUZZ_PARSER_SEEDS: &str = "seeds/fuzz_parser";
const FUZZ_FIXTURE_SEEDS: &str = "seeds/fixtures";
/// libFuzzer input cap. Real documents are under 8KiB; edits stay inside this.
const FUZZ_MAX_LEN: &str = "-max_len=65536";
/// Per-input time limit: an input that runs longer is reported as a timeout crash. The
/// libFuzzer default (1200 s) is longer than a target's share of the budget, so a
/// hanging input would spend it without a report.
const FUZZ_TIMEOUT: &str = "-timeout=10";
/// Skip catalogs that would dominate a campaign. `iso_countries.lemma` is about 775KiB.
/// Directory list matches `FIXTURE_ROOTS` in `engine/fuzz/build.rs`.
const FIXTURE_MAX_BYTES: u64 = 32 * 1024;
const FIXTURE_ROOTS: &[&str] = &[
    "engine/tests/fixtures",
    "cli/documentation/mcp/examples",
    "engine/benches/specs",
    "cli/tests/integrations/examples",
];

fn require_command(name: &str, install_hint: &str) {
    let ok = probe_succeeded(
        Command::new(name)
            .arg("--version")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status(),
        name,
    );
    if !ok {
        panic!("{name} not found on PATH. {install_hint}");
    }
}

fn require_wasm_pack() {
    let output = Command::new("wasm-pack")
        .arg("--version")
        .output()
        .unwrap_or_else(|e| {
            panic!(
                "wasm-pack not found on PATH. Install: cargo install wasm-pack --version {} --locked ({e})",
                versions::WASM_PACK_VERSION
            )
        });
    if !output.status.success() {
        panic!(
            "wasm-pack --version failed. Install: cargo install wasm-pack --version {} --locked",
            versions::WASM_PACK_VERSION
        );
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let line = stdout
        .lines()
        .next()
        .expect("wasm-pack --version printed no output")
        .trim();
    let expected = format!("wasm-pack {}", versions::WASM_PACK_VERSION);
    if line != expected {
        panic!(
            "wasm-pack version mismatch: got {line:?}, expected {expected:?}. Install: cargo install wasm-pack --version {} --locked",
            versions::WASM_PACK_VERSION
        );
    }
}

/// Nightly name for `rustup run`. Prefers the flake-linked `lemma-nightly`
/// (rustup reserves the channel name `nightly` for custom toolchain links).
fn nightly_toolchain() -> &'static str {
    for name in ["lemma-nightly", "nightly"] {
        let ok = probe_succeeded(
            Command::new("rustup")
                .args(["run", name, "rustc", "--version"])
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .status(),
            &format!("rustup run {name} rustc"),
        );
        if ok {
            return name;
        }
    }
    panic!("Rust nightly toolchain required for fuzzing and coverage. Use `nix develop`.");
}

fn run_npm_wasm_precommit() {
    require_command("node", "Install Node.js (https://nodejs.org/).");
    require_wasm_pack();
    let root = versions::workspace_root();
    let npm_dir = root.join(NPM_WASM_DIR);
    for script in ["build.js", "test-package.js", "test-engine.js", "test.js"] {
        eprintln!("xtask: npm wasm (node {script})");
        let status = Command::new("node")
            .arg(script)
            .current_dir(&npm_dir)
            .status()
            .unwrap_or_else(|e| {
                panic!("failed to run node {script} in {}: {e}", npm_dir.display())
            });
        if !status.success() {
            exit_for_child_status(status, &format!("node {script}"));
        }
    }
    require_command("npm", "Install Node.js (https://nodejs.org/).");
    for args in [&["ci"][..], &["run", "typecheck:fixtures"][..]] {
        eprintln!("xtask: npm wasm (npm {})", args.join(" "));
        if let Err(e) = lsp::run_npm(&npm_dir, args) {
            eprintln!("npm wasm: {e}");
            std::process::exit(1);
        }
    }
}

fn run_mix_precommit() {
    require_command(
        "mix",
        "Install Elixir and Mix (https://elixir-lang.org/install.html).",
    );
    let hex_dir = versions::workspace_root().join(HEX_PACKAGE_DIR);
    let status = Command::new("mix")
        .current_dir(&hex_dir)
        .arg("precommit")
        .status()
        .unwrap_or_else(|e| panic!("failed to run mix precommit in {}: {e}", hex_dir.display()));
    if !status.success() {
        exit_for_child_status(status, "mix precommit");
    }
}

fn run_vscode_precommit() {
    require_command("npm", "Install Node.js (https://nodejs.org/).");
    require_command("npx", "Install Node.js (https://nodejs.org/).");
    let dir = versions::workspace_root().join(lsp::VSCODE_EXTENSION_REL);
    if let Err(e) = lsp::ci_compile_package(&dir) {
        eprintln!("vscode package: {e}");
        std::process::exit(1);
    }
}

fn run_deny_precommit() {
    let root = versions::workspace_root();
    let config = root.join(".cargo/deny.toml");
    // Invoke the binary on PATH. `cargo deny` prefers $CARGO_HOME/bin (often
    // ~/.cargo/bin) over the flake's cargo-deny and can pick an older release.
    // cargo-deny 0.20+: `--config` is a top-level flag, not under `check`.
    require_command(
        "cargo-deny",
        "Install cargo-deny 0.20+ or use `nix develop` (flake provides it).",
    );
    // The exceptions in the config are the workspace's: only there must each one match.
    let workspace: &[&str] = &["-D", "unmatched-skip", "-D", "unmatched-skip-root"];
    let zed: &[&str] = &[
        "-A",
        "unmatched-skip",
        "-A",
        "advisory-not-detected",
        "-A",
        "license-not-encountered",
    ];
    for (manifest, lints) in [
        (root.join("Cargo.toml"), workspace),
        (root.join(zed::EXTENSION_CARGO_REL), zed),
    ] {
        eprintln!("xtask: deny {} ({})", manifest.display(), config.display());
        let status = Command::new("cargo-deny")
            .arg("--locked")
            .arg("--manifest-path")
            .arg(&manifest)
            .arg("--config")
            .arg(&config)
            .arg("check")
            .args(lints)
            .status()
            .unwrap_or_else(|e| panic!("failed to run cargo-deny: {e}"));
        if !status.success() {
            exit_for_child_status(status, "cargo-deny check");
        }
    }
}

/// Per-target seconds. `weighted` gives `fuzz_parser` half the budget (leftover seconds
/// from the integer split of the other half go back to it). The even split drops a
/// remainder smaller than the target count. Every target gets at least one second.
fn fuzz_target_seconds(budget_secs: u64, weighted: bool) -> Vec<u64> {
    let count = FUZZ_TARGETS.len() as u64;
    if budget_secs < count {
        panic!(
            "fuzz budget ({budget_secs}s) smaller than target count ({count}); use at least {count} seconds"
        );
    }
    if !weighted {
        return vec![budget_secs / count; FUZZ_TARGETS.len()];
    }
    let others = count - 1;
    let mut parser = budget_secs / 2;
    if budget_secs - parser < others {
        parser = budget_secs - others;
    }
    let rest = budget_secs - parser;
    let each = rest / others;
    parser += rest % others;
    FUZZ_TARGETS
        .iter()
        .map(|target| {
            if *target == "fuzz_parser" {
                parser
            } else {
                each
            }
        })
        .collect()
}

fn refresh_fuzz_fixtures(fuzz_dir: &std::path::Path) {
    let dest_root = fuzz_dir.join(FUZZ_FIXTURE_SEEDS);
    if dest_root.exists() {
        std::fs::remove_dir_all(&dest_root)
            .unwrap_or_else(|e| panic!("failed to refresh {}: {e}", dest_root.display()));
    }
    std::fs::create_dir_all(&dest_root)
        .unwrap_or_else(|e| panic!("failed to create {}: {e}", dest_root.display()));
    let workspace = versions::workspace_root();
    for root in FIXTURE_ROOTS {
        copy_lemma_files(&workspace.join(root), &workspace, &dest_root);
    }
}

fn copy_lemma_files(
    dir: &std::path::Path,
    workspace: &std::path::Path,
    dest_root: &std::path::Path,
) {
    let entries = match std::fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return,
        Err(error) => panic!("failed to read {}: {error}", dir.display()),
    };
    for entry in entries {
        let entry =
            entry.unwrap_or_else(|e| panic!("failed to read entry in {}: {e}", dir.display()));
        let path = entry.path();
        let kind = entry
            .file_type()
            .unwrap_or_else(|e| panic!("failed to stat {}: {e}", path.display()));
        if kind.is_dir() {
            copy_lemma_files(&path, workspace, dest_root);
            continue;
        }
        if !kind.is_file() || path.extension().and_then(|ext| ext.to_str()) != Some("lemma") {
            continue;
        }
        let len = entry
            .metadata()
            .unwrap_or_else(|e| panic!("failed to stat {}: {e}", path.display()))
            .len();
        if len > FIXTURE_MAX_BYTES {
            continue;
        }
        let rel = path
            .strip_prefix(workspace)
            .unwrap_or_else(|e| panic!("fixture {} is outside the workspace: {e}", path.display()));
        let dest = dest_root.join(rel);
        if let Some(parent) = dest.parent() {
            std::fs::create_dir_all(parent)
                .unwrap_or_else(|e| panic!("failed to create {}: {e}", parent.display()));
        }
        std::fs::copy(&path, &dest).unwrap_or_else(|e| {
            panic!(
                "failed to copy {} to {}: {e}",
                path.display(),
                dest.display()
            )
        });
    }
}

fn nightly_cargo_path(nightly: &str) -> std::ffi::OsString {
    let output = Command::new("rustup")
        .args(["run", nightly, "rustc", "--print", "sysroot"])
        .env_remove("CARGO")
        .env_remove("RUSTC")
        .output()
        .unwrap_or_else(|e| panic!("failed to locate {nightly} sysroot: {e}"));
    if !output.status.success() {
        panic!(
            "rustup run {nightly} rustc --print sysroot failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let sysroot = String::from_utf8_lossy(&output.stdout);
    let bin = std::path::PathBuf::from(sysroot.trim()).join("bin");
    let mut path = std::ffi::OsString::from(bin);
    if let Some(existing) = std::env::var_os("PATH") {
        path.push(":");
        path.push(existing);
    }
    path
}

fn run_fuzz(budget_secs: u64, weighted: bool) {
    require_command(
        "rustup",
        "Install rustup (https://rustup.rs/) for the nightly toolchain used by fuzzing, or use `nix develop`.",
    );
    let nightly = nightly_toolchain();
    let fuzz_ok = probe_succeeded(
        Command::new(cargo_bin())
            .args(["fuzz", "--version"])
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status(),
        "cargo fuzz",
    );
    if !fuzz_ok {
        panic!("cargo fuzz not available. Install cargo-fuzz: cargo install cargo-fuzz (or use `nix develop`)");
    }

    let nightly_path = nightly_cargo_path(nightly);
    let seconds = fuzz_target_seconds(budget_secs, weighted);
    let dict_arg = format!("-dict={FUZZ_DICT}");
    let fuzz_dir = versions::workspace_root().join(FUZZ_PACKAGE_DIR);
    let split = if weighted {
        "fuzz_parser takes half"
    } else {
        "even split"
    };
    eprintln!("xtask: fuzz budget {budget_secs}s ({split}) via rustup run {nightly}");
    for (target, secs) in FUZZ_TARGETS.iter().zip(seconds.iter().copied()) {
        let max_total_time_arg = format!("-max_total_time={secs}");
        eprintln!("xtask: fuzz {target} ({max_total_time_arg}, {dict_arg}, {FUZZ_TIMEOUT})");
        let mut cmd = Command::new("rustup");
        // The flake PATH lists stable `cargo` before nightly. `rustup run` selects
        // nightly for this process, but cargo-fuzz spawns `cargo` from PATH and would
        // rebuild with stable rustc, which rejects the sanitizer flags. Put the
        // nightly sysroot bin first, and drop CARGO/RUSTC inherited from `cargo fuzzing`.
        cmd.env("PATH", &nightly_path);
        cmd.env_remove("CARGO");
        cmd.env_remove("RUSTC");
        cmd.env_remove("RUSTDOC");
        cmd.args(["run", nightly, "cargo", "fuzz", "run", target]);
        if *target == "fuzz_parser" {
            let corpus = fuzz_dir.join(FUZZ_PARSER_CORPUS);
            std::fs::create_dir_all(&corpus)
                .unwrap_or_else(|e| panic!("failed to create {}: {e}", corpus.display()));
            refresh_fuzz_fixtures(&fuzz_dir);
            cmd.arg(FUZZ_PARSER_CORPUS)
                .arg(FUZZ_PARSER_SEEDS)
                .arg(FUZZ_FIXTURE_SEEDS);
            cmd.args([
                "--",
                max_total_time_arg.as_str(),
                dict_arg.as_str(),
                FUZZ_MAX_LEN,
                FUZZ_TIMEOUT,
            ]);
        } else {
            cmd.args([
                "--",
                max_total_time_arg.as_str(),
                dict_arg.as_str(),
                FUZZ_TIMEOUT,
            ]);
        }
        let status = cmd.current_dir(&fuzz_dir).status().unwrap_or_else(|e| {
            panic!(
                "failed to run rustup run {nightly} cargo fuzz run {target} in {}: {e}",
                fuzz_dir.display()
            )
        });
        if !status.success() {
            exit_for_child_status(status, &format!("cargo fuzz run {target}"));
        }
    }
}

fn parse_fuzzing_args(mut args: impl Iterator<Item = String>) -> Result<u64, String> {
    match args.next().as_deref() {
        None => Ok(FUZZING_DEFAULT_SECS),
        Some("--seconds") => {
            let Some(value) = args.next() else {
                return Err("fuzzing: --seconds needs a positive integer".to_string());
            };
            if args.next().is_some() {
                return Err("fuzzing: too many arguments".to_string());
            }
            let secs: u64 = value
                .parse()
                .map_err(|_| format!("fuzzing: invalid --seconds value {value:?}"))?;
            if secs == 0 {
                return Err("fuzzing: --seconds must be at least 1".to_string());
            }
            Ok(secs)
        }
        Some(other) => Err(format!(
            "fuzzing: unknown argument {other:?} (expected --seconds <n>)"
        )),
    }
}

fn fuzzing_from_args(args: impl Iterator<Item = String>) {
    match parse_fuzzing_args(args) {
        Ok(budget_secs) => {
            eprintln!("xtask: fuzzing ({budget_secs}s budget across targets)");
            run_fuzz(budget_secs, true);
        }
        Err(message) => {
            eprintln!("xtask: {message}");
            usage();
            std::process::exit(1);
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct PrecommitFlags {
    run_coverage: bool,
    run_fuzz: bool,
}

fn parse_precommit_flags(args: impl Iterator<Item = String>) -> Result<PrecommitFlags, String> {
    let mut flags = PrecommitFlags {
        run_coverage: false,
        run_fuzz: false,
    };
    for arg in args {
        match arg.as_str() {
            "--coverage" => flags.run_coverage = true,
            "--fuzz" => flags.run_fuzz = true,
            other => return Err(format!("unknown precommit flag {other:?}")),
        }
    }
    Ok(flags)
}

fn precommit_from_args(args: impl Iterator<Item = String>, verify_core: bool) {
    match parse_precommit_flags(args) {
        Ok(flags) => precommit(flags, verify_core),
        Err(message) => {
            eprintln!("xtask: {message}");
            usage();
            std::process::exit(1);
        }
    }
}

const LOAD_BOUNDS: &str = "binary(=load_scaling) & test(/^load_/)";
const DEEP_CHAINS: &str = "binary(=lists) & test(/^list_recursion::component_chain_10000_/)";

fn functional_tests() -> String {
    format!("not (package(=lemma-engine) & (({LOAD_BOUNDS}) | ({DEEP_CHAINS})))")
}

fn scaling() {
    for (binary, filter, threads) in [
        ("load_scaling", LOAD_BOUNDS, "1"),
        ("lists", DEEP_CHAINS, "2"),
    ] {
        run(&[
            "nextest",
            "run",
            "--locked",
            "-p",
            "lemma-engine",
            "--all-features",
            "--test",
            binary,
            "--run-ignored",
            "all",
            "--test-threads",
            threads,
            "-E",
            filter,
        ]);
    }
}

fn precommit(flags: PrecommitFlags, verify_core: bool) {
    eprintln!("xtask: fmt --check");
    run(&["fmt", "--all", "--", "--check"]);
    eprintln!("xtask: todo-check");
    if let Err(e) = todo_check::run(&versions::workspace_root()) {
        eprintln!("{e}");
        std::process::exit(1);
    }
    eprintln!("xtask: recursion-check");
    if let Err(e) = recursion::run(&versions::workspace_root()) {
        eprintln!("{e}");
        std::process::exit(1);
    }
    eprintln!("xtask: clippy");
    run(&[
        "clippy",
        "--workspace",
        "--all-targets",
        "--all-features",
        "--",
        "-D",
        "warnings",
    ]);
    for feature in ["core", "runtime"] {
        eprintln!("xtask: isolated engine targets ({feature})");
        run(&[
            "clippy",
            "-p",
            "lemma-engine",
            "--no-default-features",
            "--features",
            feature,
            "--all-targets",
            "--",
            "-D",
            "warnings",
        ]);
        eprintln!("xtask: isolated engine tests ({feature})");
        run(&[
            "nextest",
            "run",
            "-p",
            "lemma-engine",
            "--no-default-features",
            "--features",
            feature,
            "--lib",
            "--test",
            "rational_access",
            "-E",
            "not test(/^verified::/)",
        ]);
    }
    eprintln!("xtask: clippy wasm32");
    let sysroot = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .unwrap_or_else(|e| panic!("failed to run rustc --print sysroot: {e}"));
    if !sysroot.status.success() {
        panic!("rustc --print sysroot failed");
    }
    let sysroot_path = String::from_utf8_lossy(&sysroot.stdout).trim().to_owned();
    let wasm_lib = PathBuf::from(&sysroot_path).join("lib/rustlib/wasm32-unknown-unknown");
    if !wasm_lib.is_dir() {
        panic!(
            "wasm32-unknown-unknown target not present under {}. Use `nix develop`, or: rustup target add wasm32-unknown-unknown",
            sysroot_path
        );
    }
    run(&[
        "clippy",
        "--target",
        "wasm32-unknown-unknown",
        "-p",
        "lemma-wasm-smoke",
        "-p",
        "lemma-wasm",
        "--lib",
        "--",
        "-D",
        "warnings",
    ]);
    run(&[
        "clippy",
        "--target",
        "wasm32-unknown-unknown",
        "-p",
        "lemma-engine",
        "--",
        "-D",
        "warnings",
    ]);
    eprintln!("xtask: native compiler to wasm32 runtime");
    let smoke = Command::new("node")
        .arg("engine/tests/wasm/smoke.mjs")
        .current_dir(versions::workspace_root())
        .status()
        .expect("failed to start the wasm32 runtime test");
    if !smoke.success() {
        exit_for_child_status(smoke, "wasm32 runtime test");
    }
    eprintln!("xtask: versions-verify");
    run_versions_verify();
    eprintln!("xtask: mix precommit");
    run_mix_precommit();
    eprintln!("xtask: vscode ci + compile + package");
    run_vscode_precommit();
    eprintln!("xtask: zed extension (grammar + wasm)");
    if let Err(e) = zed::precommit(&versions::workspace_root(), FIXTURE_ROOTS) {
        eprintln!("zed: {e}");
        std::process::exit(1);
    }
    if verify_core {
        eprintln!("xtask: verified (Charon, Aeneas, Lean proofs of core)");
        if let Err(e) = verified::run(&versions::workspace_root(), false) {
            eprintln!("verified: {e}");
            std::process::exit(1);
        }
    }
    // The engine runs Core once. The extraction library has the same crate root.
    let workspace = format!(
        "{} & not (package(=lemma-ir) & kind(lib))",
        functional_tests()
    );
    eprintln!("xtask: nextest");
    run(&[
        "nextest",
        "run",
        "--workspace",
        "--all-features",
        "--run-ignored",
        "all",
        "-E",
        &workspace,
    ]);
    eprintln!("xtask: cargo package --list (publishable crates)");
    run_publishable_package_gate();
    eprintln!("xtask: npm wasm package");
    run_npm_wasm_precommit();
    run_deny_precommit();
    if flags.run_coverage {
        eprintln!("xtask: coverage");
        let root = versions::workspace_root();
        if let Err(e) = coverage::run(&root, &[String::from("all")]) {
            eprintln!("coverage: {e}");
            std::process::exit(1);
        }
    }
    if flags.run_fuzz {
        eprintln!("xtask: fuzz (5 minute budget across targets)");
        run_fuzz(FUZZ_BUDGET_SECS, false);
    }
    eprintln!("xtask: done");
}

fn usage() {
    eprintln!(
        "usage:\n  cargo precommit [--coverage] [--fuzz] | cargo run -p xtask -- [precommit] [--coverage] [--fuzz]\n  cargo fuzzing [--seconds <n>] | cargo run -p xtask -- fuzzing [--seconds <n>]\n  cargo verify   | cargo run -p xtask -- versions-verify\n  cargo bump <version> | cargo run -p xtask -- versions-bump <version>\n  cargo changelog | cargo run -p xtask -- versions-diff [semver]\n  cargo lsp | cargo run -p xtask -- lsp [vsix|prepare|package|publish-marketplace|publish-openvsx|--help]\n  cargo run -p xtask -- zed <check|grammar-rev|verify-grammar-rev>\n  cargo run -p xtask -- hex-standalone\n  cargo benchmarks <engine|logistics|cli|all> | cargo run -p xtask -- benchmarks <engine|logistics|cli|all>\n  cargo coverage <engine|cli|all> [--check] | cargo run -p xtask -- coverage <engine|cli|all> [--check]\n  cargo run -p xtask -- schema [--check]\n  cargo run -p xtask -- llms\n  cargo run -p xtask -- recursion-check\n  cargo run -p xtask -- todo-check\n  cargo run -p xtask -- verified [--fresh|--fingerprint|--record|--ci]\n  cargo run -p xtask -- translate\n\n  --coverage  after the gate, generate both coverage reports\n  --fuzz      after the gate, run engine/fuzz for 5 minutes total (split across targets; CI runs this on pull requests)\n  cargo run -p xtask -- scaling  run load bounds and deep recursive lists\n  cargo fuzzing  run engine/fuzz only (default 1 hour total; fuzz_parser gets half, the other targets share the rest; optional --seconds <n>)"
    );
}

fn main() {
    let mut args = std::env::args().skip(1);
    let sub = args.next();
    match sub.as_deref() {
        None => precommit_from_args(args, true),
        Some("precommit") => precommit_from_args(args, true),
        Some("ci-checks") if std::env::var_os("GITHUB_ACTIONS").is_some() => {
            precommit_from_args(args, false);
        }
        Some("scaling") if args.next().is_none() => scaling(),
        Some("fuzzing") => fuzzing_from_args(args),
        Some(flag @ ("--coverage" | "--fuzz")) => {
            let mut rest = vec![flag.to_string()];
            rest.extend(args);
            precommit_from_args(rest.into_iter(), true);
        }
        Some("versions-verify") => {
            run_versions_verify();
        }
        Some("versions-bump") => {
            let Some(new_v) = args.next() else {
                eprintln!("versions-bump: missing <version>");
                usage();
                std::process::exit(1);
            };
            if args.next().is_some() {
                eprintln!("versions-bump: too many arguments");
                usage();
                std::process::exit(1);
            }
            let root = versions::workspace_root();
            if let Err(e) = versions::versions_bump(&root, &new_v) {
                eprintln!("versions-bump: {e}");
                std::process::exit(1);
            }
            eprintln!("versions-bump: set to {new_v}");
        }
        Some("hex-standalone") => {
            if args.next().is_some() {
                eprintln!("hex-standalone: takes no arguments");
                usage();
                std::process::exit(1);
            }
            let root = versions::workspace_root();
            if let Err(e) = hex_standalone::run(&root) {
                eprintln!("hex-standalone: {e}");
                std::process::exit(1);
            }
        }
        Some("versions-diff") => {
            let ver = args.next();
            if args.next().is_some() {
                eprintln!("versions-diff: too many arguments");
                usage();
                std::process::exit(1);
            }
            let root = versions::workspace_root();
            if let Err(e) = versions_diff::run_versions_diff(&root, ver.as_deref()) {
                eprintln!("versions-diff: {e}");
                std::process::exit(1);
            }
        }
        Some("zed") => {
            let root = versions::workspace_root();
            let rest: Vec<String> = args.collect();
            if let Err(e) = zed::run(&root, &rest, FIXTURE_ROOTS) {
                eprintln!("zed: {e}");
                std::process::exit(1);
            }
        }
        Some("lsp") => {
            let root = versions::workspace_root();
            let rest: Vec<String> = args.collect();
            if let Err(e) = lsp::run(&root, &rest) {
                eprintln!("lsp: {e}");
                std::process::exit(1);
            }
        }
        Some("benchmarks") => {
            let rest: Vec<String> = args.collect();
            let root = versions::workspace_root();
            if let Err(e) = benchmarks::run(&root, &rest) {
                eprintln!("benchmarks: {e}");
                usage();
                std::process::exit(1);
            }
        }
        Some("coverage") => {
            let rest: Vec<String> = args.collect();
            let root = versions::workspace_root();
            if let Err(e) = coverage::run(&root, &rest) {
                eprintln!("coverage: {e}");
                usage();
                std::process::exit(1);
            }
        }
        Some("schema") => {
            let check = match args.next().as_deref() {
                None => false,
                Some("--check") => true,
                Some(other) => {
                    eprintln!("schema: unknown argument '{other}'");
                    usage();
                    std::process::exit(1);
                }
            };
            if args.next().is_some() {
                eprintln!("schema: takes at most one argument (--check)");
                usage();
                std::process::exit(1);
            }
            let root = versions::workspace_root();
            let result = if check {
                schema::check(&root)
            } else {
                schema::run(&root)
            };
            if let Err(e) = result {
                eprintln!("schema: {e}");
                std::process::exit(1);
            }
        }
        Some("llms") => {
            if args.next().is_some() {
                eprintln!("llms: takes no arguments");
                usage();
                std::process::exit(1);
            }
            let root = versions::workspace_root();
            if let Err(e) = llms::run(&root) {
                eprintln!("llms: {e}");
                std::process::exit(1);
            }
        }
        Some("recursion-check") => {
            if args.next().is_some() {
                eprintln!("recursion-check: takes no arguments");
                usage();
                std::process::exit(1);
            }
            let root = versions::workspace_root();
            if let Err(e) = recursion::run(&root) {
                eprintln!("{e}");
                std::process::exit(1);
            }
        }
        Some("verified") => {
            let root = versions::workspace_root();
            let result = match (args.next().as_deref(), args.next()) {
                (None, None) => verified::run(&root, false),
                (Some("--fresh"), None) => verified::run(&root, true),
                (Some("--record"), None) => verified::record(&root),
                (Some("--ci"), None) => verified::ci(&root),
                (Some("--fingerprint"), None) => {
                    match verified::fingerprint(&versions::workspace_root()) {
                        Ok(key) => println!("{key}"),
                        Err(error) => {
                            eprintln!("verified: {error}");
                            std::process::exit(1);
                        }
                    }
                    return;
                }
                _ => {
                    usage();
                    std::process::exit(1);
                }
            };
            if let Err(e) = result {
                eprintln!("verified: {e}");
                std::process::exit(1);
            }
        }
        Some("translate") => {
            if args.next().is_some() {
                eprintln!("translate: takes no arguments");
                usage();
                std::process::exit(1);
            }
            let root = versions::workspace_root();
            if let Err(e) = verified::run_translate(&root) {
                eprintln!("translate: {e}");
                std::process::exit(1);
            }
        }
        Some("todo-check") => {
            if args.next().is_some() {
                eprintln!("todo-check: takes no arguments");
                usage();
                std::process::exit(1);
            }
            let root = versions::workspace_root();
            if let Err(e) = todo_check::run(&root) {
                eprintln!("{e}");
                std::process::exit(1);
            }
        }
        Some("-h" | "--help" | "help") => {
            usage();
        }
        Some(other) => {
            eprintln!("xtask: unknown subcommand {other:?}");
            usage();
            std::process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        fuzz_target_seconds, parse_fuzzing_args, parse_precommit_flags, PrecommitFlags,
        FUZZING_DEFAULT_SECS,
    };

    fn flags(args: &[&str]) -> PrecommitFlags {
        parse_precommit_flags(args.iter().copied().map(str::to_string)).expect("valid flags")
    }

    #[test]
    fn bare_precommit_skips_coverage_and_fuzz() {
        let parsed = flags(&[]);
        assert!(!parsed.run_coverage);
        assert!(!parsed.run_fuzz);
    }

    #[test]
    fn coverage_and_fuzz_flags_combine_in_either_order() {
        let coverage_first = flags(&["--coverage", "--fuzz"]);
        let fuzz_first = flags(&["--fuzz", "--coverage"]);
        assert!(coverage_first.run_coverage && coverage_first.run_fuzz);
        assert_eq!(coverage_first, fuzz_first);
    }

    #[test]
    fn unknown_precommit_flag_is_rejected() {
        let err = parse_precommit_flags(["--nope".to_string()].into_iter()).unwrap_err();
        assert!(err.contains("--nope"), "{err}");
    }

    #[test]
    fn fuzzing_defaults_to_one_hour() {
        let secs = parse_fuzzing_args(std::iter::empty()).expect("default");
        assert_eq!(secs, FUZZING_DEFAULT_SECS);
        assert_eq!(secs, 3600);
    }

    #[test]
    fn fuzzing_seconds_flag_parses() {
        let secs = parse_fuzzing_args(["--seconds".into(), "300".into()].into_iter())
            .expect("valid seconds");
        assert_eq!(secs, 300);
    }

    #[test]
    fn fuzz_seconds_even_split_is_sixty_at_the_ci_budget() {
        let seconds = fuzz_target_seconds(300, false);
        assert_eq!(seconds, vec![60, 60, 60, 60, 60]);
    }

    #[test]
    fn fuzz_seconds_long_run_gives_parser_half() {
        let seconds = fuzz_target_seconds(3600, true);
        assert_eq!(seconds[0], 1800);
        assert!(seconds[1..].iter().all(|secs| *secs == 450));
        assert_eq!(seconds.iter().sum::<u64>(), 3600);
    }

    #[test]
    fn fuzz_seconds_tiny_weighted_budget_still_runs_every_target() {
        let seconds = fuzz_target_seconds(5, true);
        assert!(seconds.iter().all(|secs| *secs >= 1));
        assert_eq!(seconds.iter().sum::<u64>(), 5);
    }

    #[test]
    fn fuzzing_rejects_unknown_and_missing_seconds() {
        let unknown = parse_fuzzing_args(["--nope".into()].into_iter()).unwrap_err();
        assert!(unknown.contains("--nope"), "{unknown}");
        let missing = parse_fuzzing_args(["--seconds".into()].into_iter()).unwrap_err();
        assert!(missing.contains("--seconds"), "{missing}");
        let zero = parse_fuzzing_args(["--seconds".into(), "0".into()].into_iter()).unwrap_err();
        assert!(zero.contains("at least 1"), "{zero}");
    }
}
