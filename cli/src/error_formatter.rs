use ariadne::{Color, Label, Report, ReportKind, Source};
pub fn format_parse_error(
    error: &lemma_engine::ParseError,
    file: &std::path::Path,
    text: &str,
) -> String {
    let Some(source) = error.location() else {
        return error.to_string();
    };
    let details = match error {
        lemma_engine::ParseError::Parsing(details)
        | lemma_engine::ParseError::ResourceLimitExceeded { details, .. } => details,
    };
    let name = file.display().to_string();
    let header = format!(
        "Parse error: {} ({}:{})",
        error.message(),
        name,
        source.span.line
    );
    render(
        &name,
        source.span.start..source.span.end,
        &header,
        "",
        details.suggestion.as_deref(),
        text,
    )
}

fn render(
    name: &str,
    range: std::ops::Range<usize>,
    header: &str,
    label_message: &str,
    suggestion: Option<&str>,
    content: &str,
) -> String {
    let mut output = Vec::new();
    let span = (name, range);
    let mut report = Report::build(ReportKind::Error, span.clone())
        .with_message(header)
        .with_label(
            Label::new(span)
                .with_message(label_message)
                .with_color(Color::Red),
        );

    if let Some(suggestion) = suggestion {
        report = report.with_help(suggestion);
    }

    report
        .finish()
        .write((name, Source::from(content)), &mut output)
        .expect("BUG: writing a diagnostic to memory failed");
    String::from_utf8_lossy(&output).to_string()
}
