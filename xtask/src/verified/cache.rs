//! Local receipts for a complete extraction, proof build, declaration audit and kernel replay.
use super::{utf8, CORE_REL, GENERATED_DIR, LEAN_REL};
use crate::benchmarks::common::capture_stdout;
use sha2::{Digest, Sha256};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::Command;

struct Fingerprint(Sha256);

impl Fingerprint {
    fn new() -> Self {
        Self(Sha256::new())
    }

    fn add(&mut self, bytes: &[u8]) {
        self.0.update((bytes.len() as u64).to_le_bytes());
        self.0.update(bytes);
    }

    fn file(&mut self, root: &Path, path: &Path) -> Result<(), String> {
        self.add(
            utf8(
                path.strip_prefix(root)
                    .expect("BUG: input outside workspace"),
            )?
            .as_bytes(),
        );
        self.add(&fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?);
        Ok(())
    }

    fn finish(self) -> String {
        self.0
            .finalize()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }
}

const FILES: &[&str] = &[
    "Cargo.toml",
    "Cargo.lock",
    ".cargo/config.toml",
    ".github/workflows/quality.yml",
    "rust-toolchain.toml",
    "flake.nix",
    "flake.lock",
    "engine/Cargo.toml",
    "engine/src/lib.rs",
    "engine/src/borrowed.rs",
    "engine/verification/extraction/Cargo.toml",
    "engine/verification/lean/lakefile.lean",
    "engine/verification/lean/lean-toolchain",
    "engine/verification/lean/lake-manifest.json",
    "xtask/Cargo.toml",
    "xtask/src/main.rs",
    "xtask/src/verified.rs",
    "xtask/src/warnings.rs",
    "xtask/src/benchmarks/common.rs",
    "xtask/src/check_axioms.lean",
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    Local,
    Portable,
}

// Read the working tree, including new files, rather than relying on HEAD or timestamps.
fn sources(root: &Path, scope: Scope) -> Result<Fingerprint, String> {
    let mut hash = Fingerprint::new();
    let local = scope == Scope::Local;
    // A new manifest section may introduce dependencies, including target-specific ones.
    let standalone = local
        && super::check_ir_source(root)?
            .iter()
            .all(|(key, _)| matches!(key, "package" | "lib" | "lints"));
    for &path in FILES {
        match path {
            ".github/workflows/quality.yml"
            | "engine/Cargo.toml"
            | "xtask/Cargo.toml"
            | "xtask/src/main.rs"
            | "xtask/src/benchmarks/common.rs"
                if local =>
            {
                continue
            }
            "Cargo.lock" if standalone => continue,
            "Cargo.toml" if standalone => {
                let text = fs::read_to_string(root.join(path)).map_err(|e| e.to_string())?;
                let mut doc = text
                    .parse::<toml_edit::DocumentMut>()
                    .map_err(|e| e.to_string())?;
                doc["workspace"]
                    .as_table_mut()
                    .ok_or("missing workspace")?
                    .remove("dependencies");
                hash.add(path.as_bytes());
                hash.add(doc.to_string().as_bytes());
            }
            _ => hash.file(root, &root.join(path))?,
        }
    }
    for (dir, extension) in [
        ("engine/src/core", "rs"),
        (CORE_REL, "rs"),
        ("xtask/src/verified", "rs"),
        ("engine/verification/lean/Proofs", "lean"),
        ("engine/verification/lean/Specification", "lean"),
    ] {
        for file in crate::source_files(&root.join(dir), extension)? {
            hash.file(root, &file)?;
        }
    }
    Ok(hash)
}

// Source paths are workspace-relative. Toolchain and dependency pins are part of
// the source digest. Installed tools and overrides belong to the local cache.
pub(super) fn portable(root: &Path) -> Result<String, String> {
    Ok(sources(root, Scope::Portable)?.finish())
}

fn inputs(root: &Path) -> Result<String, String> {
    let mut hash = sources(root, Scope::Local)?;
    for (program, args, dir) in [
        ("rustc", &["-Vv"][..], CORE_REL),
        ("cargo", &["-Vv"], CORE_REL),
        ("charon", &["version"], CORE_REL),
        ("charon", &["toolchain-version"], CORE_REL),
        ("aeneas", &["-version"], LEAN_REL),
        ("lean", &["--version"], LEAN_REL),
        ("lake", &["--version"], LEAN_REL),
        ("elan", &["which", "leanchecker"], LEAN_REL),
    ] {
        hash.add(capture_stdout(program, args, Some(&root.join(dir)))?.as_bytes());
    }
    for key in [
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
        "CARGO_BUILD_TARGET",
        "RUSTC",
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "LEAN_PATH",
        "LEAN_SRC_PATH",
        "LEAN_SYSROOT",
        "LAKE_PACKAGES_DIR",
    ] {
        if let Some(value) = std::env::var_os(key) {
            hash.add(key.as_bytes());
            hash.add(value.as_encoded_bytes());
        }
    }
    Ok(hash.finish())
}

#[derive(serde::Deserialize)]
struct Manifest {
    packages: Vec<Package>,
}

#[derive(serde::Deserialize)]
struct Package {
    name: String,
    rev: String,
}

// The manifest pins each dependency. A local checkout at a different revision or
// with local changes must never be treated as that pinned dependency.
fn pinned(lean: &Path) -> Result<bool, String> {
    let manifest: Manifest = serde_json::from_slice(
        &fs::read(lean.join("lake-manifest.json")).map_err(|e| e.to_string())?,
    )
    .map_err(|e| format!("read Lake manifest: {e}"))?;
    for package in manifest.packages {
        let dir = lean.join(".lake/packages").join(package.name);
        if !dir.join(".git").exists() {
            return Ok(false);
        }
        let git = |args: &[&str]| -> Result<Vec<u8>, String> {
            let output = Command::new("git")
                .current_dir(&dir)
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE")
                .args(args)
                .output()
                .map_err(|e| e.to_string())?;
            if !output.status.success() {
                return Err(format!(
                    "check {}: {}",
                    dir.display(),
                    String::from_utf8_lossy(&output.stderr)
                ));
            }
            Ok(output.stdout)
        };
        if git(&["rev-parse", "HEAD"])? != format!("{}\n", package.rev).as_bytes()
            || !git(&["status", "--porcelain", "--untracked-files=normal"])?.is_empty()
        {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn generated(lean: &Path) -> Result<String, String> {
    let dir = lean.join(GENERATED_DIR);
    super::check_generated(&dir)?;
    let mut hash = Fingerprint::new();
    for file in super::CORE_FILES {
        hash.file(lean, &dir.join(file))?;
    }
    Ok(hash.finish())
}

const RECORD: &str = "engine/verification/core.sha256";

pub(super) fn recorded(root: &Path, key: &str) -> Result<bool, String> {
    match fs::read(root.join(RECORD)) {
        Ok(bytes) => Ok(bytes == format!("{key}\n").as_bytes()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(format!("read {RECORD}: {e}")),
    }
}

pub(super) fn record(root: &Path) -> Result<(), String> {
    let source = portable(root)?;
    let local = inputs(root)?;
    run(root, true)?;
    if !root.join("target/verified/success").join(&local).is_file()
        || portable(root)? != source
        || inputs(root)? != local
    {
        return Err("cannot record verification without a stable, pinned full run".into());
    }
    let path = root.join(RECORD);
    let mut temp = tempfile::NamedTempFile::new_in(path.parent().expect("verification directory"))
        .map_err(|e| e.to_string())?;
    writeln!(temp, "{source}").map_err(|e| e.to_string())?;
    temp.persist(&path).map_err(|e| e.to_string())?;
    eprintln!("xtask: recorded verified Core inputs in {RECORD}");
    Ok(())
}

pub(super) fn run(root: &Path, fresh: bool) -> Result<(), String> {
    cached(root, fresh, || inputs(root), || super::verify(root))
}

fn cached(
    root: &Path,
    fresh: bool,
    fingerprint: impl Fn() -> Result<String, String>,
    verify: impl FnOnce() -> Result<String, String>,
) -> Result<(), String> {
    let dir = root.join("target/verified/success");
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    // The full gate replaces Generated and the LLBC at fixed paths.
    let lock = fs::File::create(dir.join("lock")).map_err(|e| e.to_string())?;
    lock.lock()
        .map_err(|e| format!("lock verification directory: {e}"))?;
    let lean = root.join(LEAN_REL);
    let key = fingerprint()?;
    let receipt = dir.join(&key);
    if !fresh && receipt.is_file() && pinned(&lean)? {
        let stored = fs::read(&receipt).map_err(|e| e.to_string())?;
        if generated(&lean).is_ok_and(|digest| digest.as_bytes() == stored) {
            eprintln!("xtask: verified cache hit {key} (full gate previously passed)");
            return Ok(());
        }
    }
    if receipt.exists() {
        fs::remove_file(&receipt).map_err(|e| e.to_string())?;
    }
    eprintln!("xtask: running full verification for {key}");
    let translated = verify()?;
    if fingerprint()? != key || generated(&lean)? != translated {
        return Err("verification inputs changed during the run, rerun verified".into());
    }
    if !pinned(&lean)? {
        eprintln!("xtask: Lake dependencies differ from their pins, leaving verification uncached");
        return Ok(());
    }
    let mut temp = tempfile::NamedTempFile::new_in(&dir).map_err(|e| e.to_string())?;
    temp.write_all(translated.as_bytes())
        .map_err(|e| e.to_string())?;
    temp.persist(&receipt).map_err(|e| e.to_string())?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_key_tracks_core_and_proofs_but_ignores_workspace_lock_changes() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let repo = crate::versions::workspace_root();
        for &path in FILES {
            fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
            fs::copy(repo.join(path), root.join(path)).unwrap();
        }
        let core = "engine/src/core/lib.rs";
        fs::create_dir_all(root.join("engine/src/core")).unwrap();
        fs::copy(repo.join(core), root.join(core)).unwrap();
        fs::create_dir_all(root.join("xtask/src/verified")).unwrap();
        for library in ["Proofs", "Specification"] {
            fs::create_dir_all(root.join(LEAN_REL).join(library)).unwrap();
        }

        let local = || sources(root, Scope::Local).unwrap().finish();
        let original = local();
        let ci = portable(root).unwrap();
        fs::write(root.join("Cargo.lock"), "version = 4\n").unwrap();
        assert_eq!(local(), original);
        assert_ne!(portable(root).unwrap(), ci);

        let workspace = root.join("Cargo.toml");
        let mut manifest = fs::read_to_string(&workspace)
            .unwrap()
            .parse::<toml_edit::DocumentMut>()
            .unwrap();
        manifest["workspace"]["dependencies"]["serde"] = toml_edit::value("1.0.200");
        fs::write(&workspace, manifest.to_string()).unwrap();
        assert_eq!(local(), original);
        manifest["workspace"]["package"]["edition"] = toml_edit::value("2018");
        fs::write(&workspace, manifest.to_string()).unwrap();
        assert_ne!(local(), original);
        fs::copy(repo.join("Cargo.toml"), workspace).unwrap();

        let harness = root.join(CORE_REL).join("Cargo.toml");
        let source = fs::read_to_string(&harness).unwrap();
        fs::write(
            &harness,
            format!("{source}\n[dependencies]\nserde = \"1\"\n"),
        )
        .unwrap();
        let with_dependency = local();
        fs::copy(repo.join("Cargo.lock"), root.join("Cargo.lock")).unwrap();
        assert_ne!(local(), with_dependency);
        fs::write(harness, source).unwrap();
        assert_eq!(local(), original);

        let extra = root.join("engine/src/core/ir.rs");
        fs::copy(repo.join(core), &extra).unwrap();
        assert_ne!(local(), original);
        fs::remove_file(extra).unwrap();
        assert_eq!(local(), original);
        let proof = Path::new(LEAN_REL).join("Proofs/FinalIsFinal.lean");
        fs::copy(repo.join(&proof), root.join(&proof)).unwrap();
        assert_ne!(local(), original);
    }

    #[test]
    fn portable_record_matches_only_the_exact_source_digest() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let key = "a".repeat(64);
        assert!(!recorded(root, &key).unwrap());
        let path = root.join(RECORD);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, format!("{key}\n")).unwrap();
        assert!(recorded(root, &key).unwrap());
        assert!(!recorded(root, &"b".repeat(64)).unwrap());
        for malformed in [
            String::new(),
            format!("{key}\nextra\n"),
            format!(" {key}\n"),
        ] {
            fs::write(&path, malformed).unwrap();
            assert!(!recorded(root, &key).unwrap());
        }
    }

    #[test]
    fn only_a_complete_stable_run_can_be_reused() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let lean = root.join(LEAN_REL);
        let output = lean.join(GENERATED_DIR);
        fs::create_dir_all(&output).unwrap();
        fs::write(lean.join("lake-manifest.json"), r#"{"packages":[]}"#).unwrap();
        for name in super::super::CORE_FILES {
            fs::write(output.join(name), "namespace Lemma\nend Lemma\n").unwrap();
        }
        let proof = lean.join("Proof.lean");
        fs::write(&proof, "theorem add_zero (n : Nat) : n + 0 = n := rfl").unwrap();
        let key = || {
            let mut hash = Fingerprint::new();
            hash.file(root, &proof)?;
            Ok(hash.finish())
        };
        let success = || generated(&lean);
        let failed = || Err("replay failed".to_string());
        cached(root, false, key, success).unwrap();
        cached(root, false, key, || panic!("expected a cache hit")).unwrap();
        assert_eq!(
            cached(root, true, key, failed).unwrap_err(),
            "replay failed"
        );
        assert_eq!(
            cached(root, false, key, failed).unwrap_err(),
            "replay failed"
        );
        cached(root, false, key, success).unwrap();
        fs::write(output.join("Funs.lean"), "import Generated.Types").unwrap();
        assert_eq!(
            cached(root, false, key, failed).unwrap_err(),
            "replay failed"
        );
        cached(root, false, key, success).unwrap();
        fs::write(
            &proof,
            "theorem mul_one (n : Nat) : n * 1 = n := Nat.mul_one n",
        )
        .unwrap();
        assert_eq!(
            cached(root, false, key, failed).unwrap_err(),
            "replay failed"
        );
        let changed = cached(root, false, key, || {
            fs::write(
                &proof,
                "theorem zero_add (n : Nat) : 0 + n = n := Nat.zero_add n",
            )
            .unwrap();
            success()
        });
        assert!(changed.is_err());
        assert_eq!(
            cached(root, false, key, failed).unwrap_err(),
            "replay failed"
        );
    }
}
