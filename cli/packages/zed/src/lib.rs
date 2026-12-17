//! Zed extension for Lemma: resolves the `lemma` binary and starts `lemma lsp` over stdio.
//!
//! Lookup order mirrors `resolveServerCommand` in the VS Code extension
//! (`cli/packages/vscode/src/extension.ts`):
//! 1. `lsp.lemma.binary.path` from Zed settings (with `arguments` / `env` if set)
//! 2. `<worktree>/target/release/lemma`, then `target/debug/lemma`, preferring the
//!    binary whose `--version` matches this extension's version
//! 3. `lemma` on the worktree shell `$PATH`

use zed_extension_api::{
    self as zed, process,
    settings::{CommandSettings, LspSettings},
    LanguageServerId, Result, Worktree,
};

const EXTENSION_VERSION: &str = env!("CARGO_PKG_VERSION");
const LSP_SUBCOMMAND: &str = "lsp";
const INSTALL_HINT: &str = "Lemma LSP requires the `lemma` binary. Install via: npm install -g lemma or cargo install lemma, or set lsp.lemma.binary.path in Zed settings.";

struct LemmaExtension;

/// Last whitespace-separated word of the first `--version` line (`lemma 0.11.4` -> `0.11.4`).
fn version_from_output(status: Option<i32>, stdout: &[u8]) -> Option<String> {
    if status != Some(0) {
        return None;
    }
    let text = String::from_utf8_lossy(stdout);
    let line = text.trim().lines().next()?;
    line.split_whitespace().last().map(str::to_string)
}

/// `Some(version)` when `path` runs and exits 0 for `--version`; `None` when it is absent or fails.
fn lemma_binary_version(path: &str) -> Option<String> {
    let output = process::Command::new(path).arg("--version").output().ok()?;
    version_from_output(output.status, &output.stdout)
}

fn binary_file_name(os: zed::Os) -> &'static str {
    match os {
        zed::Os::Windows => "lemma.exe",
        zed::Os::Mac | zed::Os::Linux => "lemma",
    }
}

/// Workspace `target/{release,debug}` build: a version match wins, else the first that runs.
fn workspace_binary(
    root: &str,
    os: zed::Os,
    probe: impl Fn(&str) -> Option<String>,
) -> Option<String> {
    let name = binary_file_name(os);
    let runnable: Vec<(String, String)> = ["release", "debug"]
        .iter()
        .map(|profile| format!("{root}/target/{profile}/{name}"))
        .filter_map(|path| probe(&path).map(|version| (path, version)))
        .collect();
    if let Some((path, _)) = runnable
        .iter()
        .find(|(_, version)| version == EXTENSION_VERSION)
    {
        return Some(path.clone());
    }
    runnable.into_iter().next().map(|(path, _)| path)
}

fn resolve_command(
    mut env: Vec<(String, String)>,
    binary_settings: Option<CommandSettings>,
    workspace: impl FnOnce() -> Option<String>,
    on_path: impl FnOnce() -> Option<String>,
) -> Result<zed::Command> {
    if let Some(settings) = binary_settings {
        if let Some(extra_env) = settings.env {
            env.extend(extra_env);
        }
        if let Some(path) = settings.path {
            let args = settings
                .arguments
                .unwrap_or_else(|| vec![LSP_SUBCOMMAND.to_string()]);
            return Ok(zed::Command {
                command: path,
                args,
                env,
            });
        }
    }

    let command = workspace()
        .or_else(on_path)
        .ok_or_else(|| INSTALL_HINT.to_string())?;
    Ok(zed::Command {
        command,
        args: vec![LSP_SUBCOMMAND.to_string()],
        env,
    })
}

impl zed::Extension for LemmaExtension {
    fn new() -> Self {
        LemmaExtension
    }

    fn language_server_command(
        &mut self,
        language_server_id: &LanguageServerId,
        worktree: &Worktree,
    ) -> Result<zed::Command> {
        resolve_command(
            worktree.shell_env(),
            LspSettings::for_worktree(language_server_id.as_ref(), worktree)?.binary,
            || {
                workspace_binary(
                    &worktree.root_path(),
                    zed::current_platform().0,
                    lemma_binary_version,
                )
            },
            || worktree.which("lemma"),
        )
    }
}

zed::register_extension!(LemmaExtension);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn version_is_last_word_of_first_line() {
        assert_eq!(
            version_from_output(Some(0), b"lemma 0.11.4\nbuild info\n"),
            Some("0.11.4".to_string())
        );
    }

    #[test]
    fn failed_or_interrupted_probe_cannot_supply_a_version() {
        let stdout = format!("lemma {EXTENSION_VERSION}\n");
        for status in [None, Some(1)] {
            assert_eq!(version_from_output(status, stdout.as_bytes()), None);
        }
    }

    #[test]
    fn empty_output_has_no_version() {
        assert_eq!(version_from_output(Some(0), b"  \n"), None);
    }
    #[test]
    fn configured_binary_bypasses_discovery_and_preserves_arguments_and_env() {
        let settings = CommandSettings {
            path: Some("/opt/lemma/bin/lemma".into()),
            arguments: Some(vec!["--version".into()]),
            env: Some([("RUST_LOG".into(), "info".into())].into()),
        };
        let command = resolve_command(
            vec![("HOME".into(), "/home/rogmans".into())],
            Some(settings),
            || panic!("BUG: configured path must bypass workspace probes"),
            || panic!("BUG: configured path must bypass PATH"),
        )
        .unwrap();
        assert_eq!(command.command, "/opt/lemma/bin/lemma");
        assert_eq!(command.args, ["--version"]);
        assert_eq!(
            command.env,
            [
                ("HOME".into(), "/home/rogmans".into()),
                ("RUST_LOG".into(), "info".into())
            ]
        );
    }

    #[test]
    fn configured_binary_defaults_to_lsp_but_respects_empty_arguments() {
        for (arguments, expected) in [(None, vec!["lsp"]), (Some(vec![]), vec![])] {
            let settings = CommandSettings {
                path: Some("/usr/bin/lemma".into()),
                arguments,
                env: None,
            };
            let command = resolve_command(vec![], Some(settings), || None, || None).unwrap();
            assert_eq!(command.args, expected);
        }
    }

    #[test]
    fn workspace_prefers_matching_version_then_first_runnable_build() {
        let release = "/lemma/target/release/lemma";
        let debug = "/lemma/target/debug/lemma";
        let current = Some(EXTENSION_VERSION);
        let older = Some("0.11.5");
        for (release_version, debug_version, expected) in [
            (older, current, Some(debug)),
            (current, current, Some(release)),
            (older, older, Some(release)),
            (None, older, Some(debug)),
            (older, None, Some(release)),
            (None, None, None),
        ] {
            let selected = workspace_binary("/lemma", zed::Os::Linux, |path| {
                if path == release {
                    release_version
                } else {
                    assert_eq!(path, debug);
                    debug_version
                }
                .map(str::to_owned)
            });
            assert_eq!(
                selected.as_deref(),
                expected,
                "release {release_version:?}, debug {debug_version:?}"
            );
        }
    }

    #[test]
    fn platform_executable_names() {
        assert_eq!(binary_file_name(zed::Os::Windows), "lemma.exe");
        assert_eq!(binary_file_name(zed::Os::Mac), "lemma");
        assert_eq!(binary_file_name(zed::Os::Linux), "lemma");
    }

    #[test]
    fn workspace_precedes_path() {
        let command = resolve_command(
            vec![],
            None,
            || Some("/lemma/target/debug/lemma".into()),
            || panic!("BUG: workspace build must bypass PATH"),
        )
        .unwrap();
        assert_eq!(command.command, "/lemma/target/debug/lemma");
        assert_eq!(command.args, ["lsp"]);
    }

    #[test]
    fn path_fallback_inherits_configured_environment() {
        let settings = CommandSettings {
            path: None,
            arguments: None,
            env: Some([("RUST_LOG".into(), "debug".into())].into()),
        };
        let command = resolve_command(
            vec![],
            Some(settings),
            || None,
            || Some("/usr/bin/lemma".into()),
        )
        .unwrap();
        assert_eq!(command.command, "/usr/bin/lemma");
        assert_eq!(command.args, ["lsp"]);
        assert_eq!(command.env, [("RUST_LOG".into(), "debug".into())]);
    }

    #[test]
    fn missing_binary_reports_installation_instructions() {
        assert_eq!(
            resolve_command(vec![], None, || None, || None).unwrap_err(),
            INSTALL_HINT
        );
    }
}
