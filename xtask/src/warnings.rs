//! Treat tool warnings as build failures (npm, cargo, etc.).

pub fn line_is_warning(line: &str) -> bool {
    let trimmed = line.trim_start();
    // Aeneas colors its bracketed log level even when stderr is piped.
    if let Some((level, _)) = trimmed.strip_prefix('[').and_then(|s| s.split_once(']')) {
        let label = level
            .strip_prefix("\x1b[")
            .and_then(|s| s.split_once('m'))
            .and_then(|(_, s)| s.split_once('\x1b'))
            .map_or(level.trim(), |(text, _)| text);
        return label == "Warn";
    }
    trimmed.starts_with("WARNING")
        || trimmed.starts_with("Warning:")
        || trimmed.starts_with("warning:")
        || trimmed.starts_with("npm warn")
        || trimmed.starts_with("npm WARN")
}

pub fn reject_warnings_in_output(label: &str, combined: &str) -> Result<(), String> {
    for line in combined.lines() {
        if line_is_warning(line) {
            return Err(format!(
                "{label} emitted warning (warnings are errors): {line}"
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_aeneas_warnings_with_and_without_color() {
        for level in ["[Warn ]", "[Warn]", "[\x1b[93mWarn\x1b[39m ]"] {
            let line =
                format!("{level} The crate contains extracted external, unknown definitions");
            let output = format!("[Info ] Imported: lemma_ir.llbc\n{line}\n");
            assert_eq!(
                reject_warnings_in_output("aeneas", &output),
                Err(format!(
                    "aeneas emitted warning (warnings are errors): {line}"
                ))
            );
        }
        assert_eq!(
            reject_warnings_in_output("aeneas", "[\x1b[92mInfo\x1b[0m ] Generated: Types.lean"),
            Ok(())
        );
    }

    #[test]
    fn rejects_npm_warn_and_warning() {
        assert!(line_is_warning(
            "npm warn deprecated whatwg-encoding@3.1.1: Use @exodus/bytes"
        ));
        assert!(line_is_warning(
            "npm WARN deprecated prebuild-install@7.1.3"
        ));
        assert!(line_is_warning("WARNING Something went wrong"));
        assert!(line_is_warning(
            "warning: ignoring benchmark `apply` as `benches/apply.rs` is not included in the published package"
        ));
        assert!(line_is_warning("  npm warn indented"));
        assert!(!line_is_warning(
            " DONE  Packaged: /tmp/lemma-language-0.9.4.vsix"
        ));
        assert!(!line_is_warning("INFO  Files included in the VSIX:"));
    }

    #[test]
    fn reject_warnings_in_output_fails_on_npm_warn() {
        let err = reject_warnings_in_output(
            "npm ci",
            "added 309 packages\nnpm warn deprecated foo@1.0.0: bad\n",
        )
        .unwrap_err();
        assert!(err.contains("warnings are errors"));
        assert!(err.contains("npm warn"));
    }
}
