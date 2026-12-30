//! Render engine diagnostics at the terminal boundary. Protocols use the original errors.
use ariadne::{Cache, Color, Config, FnCache, Label, Report, ReportKind, Source};
use lemma_engine::{Diagnostic, DiagnosticKind, Error, Span};
use std::fmt::Write;
use std::io::IsTerminal;
use std::ops::Range;
use std::path::Path;

fn color_enabled() -> bool {
    std::io::stderr().is_terminal() && std::env::var_os("NO_COLOR").is_none_or(|v| v.is_empty())
}

pub fn format_error(error: &anyhow::Error) -> String {
    if let Some(failure) = error
        .chain()
        .find_map(|cause| cause.downcast_ref::<crate::workspace::CompilationFailure>())
    {
        return render_all(&failure.error, &failure.sources);
    }
    if let Some(error) = error.downcast_ref::<Error>() {
        return render_all(error, &std::collections::BTreeMap::new());
    }
    format!("[command_error] Error: {error}")
}

pub fn command_error(error: &anyhow::Error) -> serde_json::Value {
    serde_json::json!({"code": "command_error", "message": error.to_string()})
}

fn render_all(
    error: &Error,
    sources: &std::collections::BTreeMap<String, std::sync::Arc<str>>,
) -> String {
    render_diagnostics(crate::diagnostics::unique(error.diagnostics()), sources)
}

pub(crate) fn render_diagnostics(
    diagnostics: Vec<Diagnostic>,
    sources: &std::collections::BTreeMap<String, std::sync::Arc<str>>,
) -> String {
    let mut cache =
        FnCache::new(|id: &String| sources.get(id).cloned().ok_or("source unavailable"));
    let color = color_enabled();
    diagnostics
        .into_iter()
        .map(|diagnostic| render(diagnostic, &mut cache, color))
        .collect::<Vec<_>>()
        .join("\n\n")
}

pub fn format_parse_error(
    error: &lemma_engine::ParseError,
    file: &Path,
    text: &str,
    byte_offset: usize,
) -> String {
    let mut diagnostic = error.diagnostic();
    let name = file.display().to_string();
    if let Some(at) = &mut diagnostic.source {
        at.file.clone_from(&name);
        at.start += byte_offset;
        at.end += byte_offset;
    }
    let mut cache = (name, Source::from(text));
    render(diagnostic, &mut cache, color_enabled())
}

// Ariadne uses character indices for the headers of secondary files. Convert every
// label against its own source so a multibyte character cannot shift a highlight.
fn location(at: &Span, cache: &mut impl Cache<String>) -> Option<(String, Range<usize>)> {
    let src = cache.fetch(&at.file).ok()?;
    let (line, _, column) = src
        .get_byte_line(at.start)
        .expect("BUG: diagnostic starts outside its document");
    let start = line.offset()
        + src
            .get_line_text(line)
            .expect("BUG: missing diagnostic line")[..column]
            .chars()
            .count();
    let len = src.text()[at.start..at.end].chars().count();
    Some((at.file.clone(), start..start + len))
}

fn render(d: Diagnostic, cache: &mut impl Cache<String>, color: bool) -> String {
    let (code, ..) = crate::diagnostics::kind(&d);
    let message = match &d.kind {
        DiagnosticKind::InvalidArgument { path: Some(path) } => format!("{path}: {}", d.message),
        _ => d.message,
    };
    // An edit can be the machine-applicable form of the same advice.
    let mut help = match d.help {
        Some(hint) => vec![hint],
        None => d.suggestions.into_iter().map(|edit| edit.message).collect(),
    };
    let Some(span) = d.source.as_ref().and_then(|at| location(at, cache)) else {
        let mut output = format!("[{code}] Error: {message}");
        if let Some(at) = d.source {
            write!(output, "\n  --> {}:{}..{}", at.file, at.start, at.end)
                .expect("BUG: writing to String");
        }
        for site in d.related {
            let at = site.source;
            write!(
                output,
                "\n  --> {}:{}..{}: {}",
                at.file, at.start, at.end, site.label
            )
            .expect("BUG: writing to String");
        }
        for hint in help {
            write!(output, "\n  Help: {hint}").expect("BUG: writing to String");
        }
        return output;
    };
    let mut labels = vec![(
        span.clone(),
        Color::Red,
        d.label.unwrap_or_else(|| {
            if help.len() == 1 {
                format!("Help: {}", help.remove(0))
            } else {
                "here".into()
            }
        }),
    )];
    let primary_file = span.0.clone();
    let mut report = Report::build(ReportKind::Error, span)
        .with_config(Config::default().with_color(color))
        .with_code(code)
        .with_message(message);
    for related in d.related {
        let at = related.source;
        if let Some(site) = location(&at, cache) {
            labels.push((site, Color::Cyan, related.label));
        } else {
            report = report.with_note(format!(
                "{}:{}..{}: {}",
                at.file, at.start, at.end, related.label
            ));
        }
    }
    // Keep each document together and label its declarations in source order.
    labels.sort_by(|((a, x), ..), ((b, y), ..)| {
        (a != &primary_file, a, x.start).cmp(&(b != &primary_file, b, y.start))
    });
    for (site, color, label) in labels {
        report.add_label(Label::new(site).with_color(color).with_message(label));
    }
    for hint in help {
        report.add_help(hint);
    }
    let mut output = Vec::new();
    report
        .finish()
        .write(cache, &mut output)
        .expect("BUG: writing a diagnostic to memory failed");
    String::from_utf8(output)
        .expect("BUG: diagnostic must be UTF-8")
        .trim_end()
        .to_owned()
}
