use super::workspace::FileDiagnostics;
use lemma_engine::Diagnostic as Issue;
use tower_lsp_server::ls_types::*;

/// Convert a byte offset to an LSP Position (0-based line and UTF-16 code unit column).
///
/// Walks the text to compute the line and column at the given byte offset.
/// If the offset is beyond the end of the text, returns the position at the end of the text.
pub(crate) fn byte_offset_to_position(text: &str, byte_offset: usize) -> Position {
    let clamped_offset = byte_offset.min(text.len());
    let mut line: u32 = 0;
    let mut line_start_byte: usize = 0;

    for (index, byte) in text.bytes().enumerate() {
        if index == clamped_offset {
            break;
        }
        if byte == b'\n' {
            line += 1;
            line_start_byte = index + 1;
        }
    }

    // A span ending just before a line break must leave the break intact.
    let character = text[line_start_byte..clamped_offset]
        .trim_end_matches('\r')
        .encode_utf16()
        .count() as u32;

    Position { line, character }
}

/// Convert an LSP Position (0-based line, UTF-16 column) to a byte offset in `text`.
///
/// Positions past the last line or past the line's last character clamp to the
/// corresponding line end or the end of `text`.
pub(crate) fn position_to_byte_offset(text: &str, position: Position) -> usize {
    let mut current_line = 0u32;
    let mut line_start = 0usize;
    for (index, byte) in text.bytes().enumerate() {
        if current_line == position.line {
            break;
        }
        if byte == b'\n' {
            current_line += 1;
            line_start = index + 1;
        }
    }
    if current_line < position.line {
        return text.len();
    }

    let rest = &text[line_start..];
    let line_end = rest
        .find('\n')
        .map(|i| line_start + i)
        .unwrap_or(text.len());
    let line_slice = &text[line_start..line_end];
    let mut utf16 = 0u32;
    for (byte_index, ch) in line_slice.char_indices() {
        if utf16 >= position.character {
            return line_start + byte_index;
        }
        utf16 += ch.len_utf16() as u32;
    }
    line_end
}

/// True when `position` falls inside `range` using LSP's half-open interval
/// (`range.start <= position < range.end`).
pub(crate) fn position_within_range(position: Position, range: &Range) -> bool {
    let start_before_or_at = position.line > range.start.line
        || (position.line == range.start.line && position.character >= range.start.character);
    let end_after = position.line < range.end.line
        || (position.line == range.end.line && position.character < range.end.character);
    start_before_or_at && end_after
}

/// Convert a Lemma `Span` (byte offsets) to an LSP `Range` using the editor buffer text.
#[must_use]
pub fn span_to_range(text: &str, start_byte: usize, end_byte: usize) -> Range {
    let start_position = byte_offset_to_position(text, start_byte);
    let end_position = byte_offset_to_position(text, end_byte);
    Range {
        start: start_position,
        end: end_position,
    }
}

fn diagnostic(issue: &Issue, file: &FileDiagnostics, files: &[FileDiagnostics]) -> Diagnostic {
    let range = issue
        .source
        .as_ref()
        .map(|at| span_to_range(&file.text, at.start, at.end))
        .unwrap_or_default();
    let related: Vec<_> = issue
        .related
        .iter()
        .filter_map(|site| {
            let target = files.iter().find(|f| f.attribute == site.source.file)?;
            Some(DiagnosticRelatedInformation {
                location: Location::new(
                    target.url.clone(),
                    span_to_range(&target.text, site.source.start, site.source.end),
                ),
                message: site.label.clone(),
            })
        })
        .collect();
    let (code, mut data) = crate::diagnostics::kind(issue);
    data["version"] = file.version.into();
    if let Some(label) = &issue.label {
        data["label"] = label.clone().into();
    }
    if let Some(help) = &issue.help {
        data["help"] = help.clone().into();
    }
    Diagnostic {
        range,
        severity: Some(DiagnosticSeverity::ERROR),
        code: Some(NumberOrString::String(code)),
        source: Some("lemma".into()),
        message: issue.summary().into_owned(),
        related_information: (!related.is_empty()).then_some(related),
        data: Some(data),
        ..Default::default()
    }
}

pub fn errors_to_diagnostics(file: &FileDiagnostics, files: &[FileDiagnostics]) -> Vec<Diagnostic> {
    file.errors
        .iter()
        .filter(|issue| {
            issue
                .source
                .as_ref()
                .is_none_or(|at| at.file == file.attribute)
        })
        .map(|issue| diagnostic(issue, file, files))
        .collect()
}

/// Only offer edits obtained by validating the current buffers. Client data is
/// used for matching a report, never as the source of a range or replacement.
pub(super) fn quick_fixes(
    params: &CodeActionParams,
    files: &[FileDiagnostics],
) -> CodeActionResponse {
    let Some(file) = files.iter().find(|f| f.url == params.text_document.uri) else {
        return Vec::new();
    };
    let mut actions = Vec::new();
    for issue in file
        .errors
        .iter()
        .filter(|issue| !issue.suggestions.is_empty())
    {
        let d = diagnostic(issue, file, files);
        let requested = params.range;
        if !(position_within_range(requested.start, &d.range)
            || position_within_range(d.range.start, &requested)
            || requested == d.range)
        {
            continue;
        }
        if !params.context.diagnostics.is_empty()
            && !params.context.diagnostics.iter().any(|item| {
                item.source == d.source
                    && item.range == d.range
                    && item.code == d.code
                    && item.data.as_ref().is_none_or(|data| {
                        data.get("version")
                            == d.data.as_ref().and_then(|current| current.get("version"))
                    })
            })
        {
            continue;
        }
        for edit in &issue.suggestions {
            let Some(target) = files.iter().find(|f| f.attribute == edit.source.file) else {
                continue;
            };
            let text_edit = TextEdit::new(
                span_to_range(&target.text, edit.source.start, edit.source.end),
                edit.replacement.clone(),
            );
            let document = TextDocumentEdit {
                text_document: OptionalVersionedTextDocumentIdentifier {
                    uri: target.url.clone(),
                    version: target.version,
                },
                edits: vec![OneOf::Left(text_edit)],
            };
            actions.push(CodeActionOrCommand::CodeAction(CodeAction {
                title: edit.message.clone(),
                kind: Some(CodeActionKind::QUICKFIX),
                diagnostics: Some(vec![d.clone()]),
                edit: Some(WorkspaceEdit {
                    document_changes: Some(DocumentChanges::Edits(vec![document])),
                    ..Default::default()
                }),
                ..Default::default()
            }));
        }
    }
    actions
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_offset_to_position_first_line() {
        let text = "hello world";
        let position = byte_offset_to_position(text, 6);
        assert_eq!(position.line, 0);
        assert_eq!(position.character, 6);
    }

    #[test]
    fn byte_offset_to_position_second_line() {
        let text = "hello\nworld";
        let position = byte_offset_to_position(text, 6);
        assert_eq!(position.line, 1);
        assert_eq!(position.character, 0);
    }

    #[test]
    fn byte_offset_to_position_middle_of_second_line() {
        let text = "hello\nworld";
        let position = byte_offset_to_position(text, 9);
        assert_eq!(position.line, 1);
        assert_eq!(position.character, 3);
    }

    #[test]
    fn byte_offset_to_position_at_end_of_text() {
        let text = "hello\nworld";
        let position = byte_offset_to_position(text, 11);
        assert_eq!(position.line, 1);
        assert_eq!(position.character, 5);
    }

    #[test]
    fn byte_offset_to_position_beyond_text_clamps() {
        let text = "hello";
        let position = byte_offset_to_position(text, 100);
        assert_eq!(position.line, 0);
        assert_eq!(position.character, 5);
    }

    #[test]
    fn byte_offset_to_position_empty_text() {
        let text = "";
        let position = byte_offset_to_position(text, 0);
        assert_eq!(position.line, 0);
        assert_eq!(position.character, 0);
    }

    #[test]
    fn byte_offset_to_position_unicode() {
        // "a" (1 byte) + "日" (3 bytes, 1 UTF-16 code unit) + "b" (1 byte)
        let text = "a日b";
        // Offset 1 is start of "日" (3 bytes)
        let position = byte_offset_to_position(text, 1);
        assert_eq!(position.line, 0);
        assert_eq!(position.character, 1); // 'a' = 1 UTF-16 code unit
                                           // Offset 4 is start of "b"
        let position = byte_offset_to_position(text, 4);
        assert_eq!(position.line, 0);
        assert_eq!(position.character, 2); // 'a' + '日' = 2 UTF-16 code units
    }

    #[test]
    fn position_to_byte_offset_round_trips() {
        let text = "hello\nwor日d";
        for offset in 0..=text.len() {
            if !text.is_char_boundary(offset) {
                continue;
            }
            let position = byte_offset_to_position(text, offset);
            assert_eq!(
                position_to_byte_offset(text, position),
                offset,
                "offset {offset} position {position:?}"
            );
        }
    }

    #[test]
    fn position_within_range_treats_end_as_exclusive() {
        let range = Range {
            start: Position {
                line: 1,
                character: 5,
            },
            end: Position {
                line: 1,
                character: 10,
            },
        };
        assert!(position_within_range(
            Position {
                line: 1,
                character: 5
            },
            &range
        ));
        assert!(!position_within_range(
            Position {
                line: 1,
                character: 10
            },
            &range
        ));
    }

    #[test]
    fn replacement_preserves_line_breaks() {
        for newline in ["\n", "\r\n"] {
            let text = format!("rule pay: hourz{newline}rule tax: pay * 0.1");
            let range = span_to_range(&text, 10, 15);
            assert_eq!(range.end, Position::new(0, 15));
            assert_eq!(
                &text[position_to_byte_offset(&text, range.end)..][..newline.len()],
                newline
            );
        }
    }

    #[test]
    fn span_to_range_single_line() {
        let text = "spec test\ndata x: 10";
        let range = span_to_range(text, 10, text.len());
        assert_eq!(range.start.line, 1);
        assert_eq!(range.start.character, 0);
        assert_eq!(range.end.line, 1);
        assert_eq!(range.end.character, 10);
    }

    #[test]
    fn span_to_range_multiline() {
        let text = "spec test\ndata x: 10\nrule y: 20";
        let range = span_to_range(text, 10, text.len());
        assert_eq!(range.start.line, 1);
        assert_eq!(range.start.character, 0);
        assert_eq!(range.end.line, 2);
        assert_eq!(range.end.character, 10);
    }

    fn file(errors: Vec<Issue>) -> FileDiagnostics {
        FileDiagnostics {
            url: "file:///test.lemma".parse().unwrap(),
            text: "spec test".into(),
            attribute: "test.lemma".into(),
            version: Some(1),
            errors,
        }
    }

    #[test]
    fn errors_to_diagnostics_with_multiple_errors() {
        let issues = lemma_engine::Error::Multiple(vec![
            lemma_engine::Error::invalid_argument("Expected a date", Some("now")),
            lemma_engine::Error::invalid_argument("Expected a number", Some("quantity")),
        ])
        .diagnostics();
        let items = errors_to_diagnostics(&file(issues), &[]);
        assert_eq!(items.len(), 2);
        assert_eq!(items[0].data.as_ref().unwrap()["details"]["path"], "now");
    }

    #[test]
    fn errors_to_diagnostics_filters_by_file_attribute() {
        let issues = ["test.lemma", "billing.lemma"].map(|name| {
            Issue::at_source(
                lemma_engine::DiagnosticKind::Parsing,
                lemma_engine::Span {
                    file: name.into(),
                    start: 0,
                    end: 4,
                },
                "Expected a spec name",
            )
        });
        let items = errors_to_diagnostics(&file(issues.into()), &[]);
        assert_eq!(items.len(), 1);
        assert_eq!(items[0].message, "Expected a spec name");
    }

    #[test]
    fn errors_keep_error_severity() {
        let issues =
            lemma_engine::Error::invalid_argument("Expected a date", Some("now")).diagnostics();
        let items = errors_to_diagnostics(&file(issues), &[]);
        assert_eq!(items.len(), 1);
        assert_eq!(items[0].severity, Some(DiagnosticSeverity::ERROR));
    }
}
