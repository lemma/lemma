use super::Lookup;
use crate::lsp::diagnostics::{position_to_byte_offset, position_within_range, span_to_range};
use lemma_engine::{
    parsing::{
        lexer::{can_be_label, Lexer, TokenKind, COMPLETION_KEYWORD_LABELS},
        source::SourceType,
        CommandArg, DataValue, LemmaBook, LemmaData, LemmaSpec, ParentType, ParseResult,
        TypeConstraintCommand,
    },
    Engine,
};
use std::collections::BTreeMap;
use tower_lsp_server::ls_types::{
    CompletionItem, CompletionItemKind, CompletionTextEdit, Documentation, MarkupContent,
    MarkupKind, Position, Range, TextEdit,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArrowKind {
    Data,
    ValueList,
    Uses,
    RuleExpr,
    /// `->` on `data rates: rate list`: `key` and `add` only.
    InstanceList,
    SpecList,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompletionContext {
    FileTop,
    SpecBody,
    TypeAnnotation,
    ArrowCommand {
        kind: ArrowKind,
    },
    Expression,
    UsesTarget,
    UnitLiteral {
        data_name: Option<String>,
    },
    SpecMember {
        alias: String,
    },
    /// `alias.|` in a data type (`menu_item.drink`, `menu.drink`). Data names only.
    TypeMember {
        alias: String,
    },
    /// Field-name hole in `-> key` or `-> add` on an instance list.
    InstanceListField {
        element: String,
    },
}

struct PrefixTokens {
    kinds: Vec<TokenKind>,
    texts: Vec<String>,
    last_end_at_cursor: bool,
    last_text: String,
    last_span_in_prefix: Option<(usize, usize)>,
}

struct Classified {
    after_uses: bool,
    test_suite: bool,
    context: CompletionContext,
    replace_range: Range,
    spec: Option<(
        Option<String>,
        String,
        Option<lemma_engine::parsing::DateTimeValue>,
    )>,
    partial: String,
}

/// Completions at `position` in `text`.
///
/// `parse` is the last successful parse of this buffer, if any. `engine` is the
/// workspace engine after validate (may lag the buffer). Neither is required.
pub fn complete(
    text: &str,
    position: Position,
    parse: Option<&ParseResult>,
    engine: Option<&Engine>,
) -> Vec<CompletionItem> {
    let classified = classify_full(text, position, parse);
    collect(&classified, parse, engine)
}

pub fn classify(text: &str, position: Position, parse: Option<&ParseResult>) -> CompletionContext {
    classify_full(text, position, parse).context
}

fn classify_full(text: &str, position: Position, parse: Option<&ParseResult>) -> Classified {
    let offset = position_to_byte_offset(text, position);
    let (line_start, prefix) = current_line_prefix(text, offset);
    let tokens = lex_prefix(prefix);
    let replace_range = replace_range_for(text, line_start, &tokens, position);
    let cursor_line = (position.line as usize).saturating_add(1);

    let enclosing = parse.and_then(|p| enclosing_spec(p, cursor_line));
    let statement = enclosing.and_then(|(_, spec)| enclosing_statement(spec, text, position));
    let prefix_context = context_from_prefix(&tokens, statement.as_ref());

    let mut context = if let Some(ctx) = prefix_context {
        ctx
    } else if let Some(stmt) = statement {
        match stmt {
            EnclosingStatement::Data(data) => match &data.value {
                DataValue::Import { .. } | DataValue::ImportList { .. } => {
                    CompletionContext::UsesTarget
                }
                DataValue::Definition { .. } => CompletionContext::TypeAnnotation,
            },
            EnclosingStatement::Rule => CompletionContext::Expression,
            EnclosingStatement::Meta => CompletionContext::SpecBody,
        }
    } else if enclosing.is_some() {
        CompletionContext::SpecBody
    } else {
        CompletionContext::FileTop
    };
    if let Some(spot) = list_cursor(text, offset) {
        context = match spot {
            ListCursor::UsesCommand => CompletionContext::ArrowCommand {
                kind: ArrowKind::Uses,
            },
            ListCursor::ValueCommand => CompletionContext::ArrowCommand {
                kind: ArrowKind::ValueList,
            },
            ListCursor::SpecCommand => CompletionContext::ArrowCommand {
                kind: ArrowKind::SpecList,
            },
            ListCursor::InstanceCommand => CompletionContext::ArrowCommand {
                kind: ArrowKind::InstanceList,
            },
            ListCursor::Field { element } => CompletionContext::InstanceListField { element },
            ListCursor::TypeDot { alias } => CompletionContext::TypeMember { alias },
        };
    }

    let spec = enclosing.map(|(book, spec)| {
        (
            book.name.clone(),
            spec.name.clone(),
            spec.effective_from().cloned(),
        )
    });

    let partial = if cursor_ends_in_word(&tokens) {
        tokens.last_text.clone()
    } else {
        String::new()
    };

    Classified {
        after_uses: matches!(tokens.kinds.as_slice(), [TokenKind::Uses])
            || (cursor_ends_in_word(&tokens)
                && matches!(tokens.kinds.as_slice(), [TokenKind::Uses, _])),
        test_suite: enclosing.is_some_and(|(_, spec)| spec.test_suite),
        context,
        replace_range,
        spec,
        partial,
    }
}

fn collect(
    classified: &Classified,
    parse: Option<&ParseResult>,
    engine: Option<&Engine>,
) -> Vec<CompletionItem> {
    let mut items: BTreeMap<String, RankedItem> = BTreeMap::new();
    let partial = classified.partial.as_str();

    match &classified.context {
        CompletionContext::FileTop => {
            push_keywords(&mut items, &["book", "spec"], Group::Keyword);
            push_item(
                &mut items,
                "test spec".into(),
                CompletionItemKind::KEYWORD,
                Group::Keyword,
                None,
                None,
            );
        }
        CompletionContext::SpecBody => {
            if classified.test_suite {
                push_item(
                    &mut items,
                    "test".into(),
                    CompletionItemKind::KEYWORD,
                    Group::Keyword,
                    None,
                    None,
                );
            }
            push_keywords(
                &mut items,
                &["data", "rule", "uses", "meta"],
                Group::Keyword,
            );
        }
        CompletionContext::TypeAnnotation => {
            push_keywords(
                &mut items,
                &[
                    "measure", "number", "text", "date", "time", "boolean", "ratio", "list",
                    "range",
                ],
                Group::Type,
            );
            push_item(
                &mut items,
                "spec list".to_string(),
                CompletionItemKind::KEYWORD,
                Group::Type,
                None,
                None,
            );
            if let Some((_, spec)) = parse.and_then(|p| {
                classified
                    .spec
                    .as_ref()
                    .and_then(|(_, name, _)| enclosing_spec_named(p, name))
            }) {
                for name in custom_type_names(spec) {
                    push_item(
                        &mut items,
                        name,
                        CompletionItemKind::CLASS,
                        Group::Type,
                        None,
                        None,
                    );
                }
                for data in &spec.data {
                    if matches!(
                        data.value,
                        DataValue::Import { .. } | DataValue::ImportList { .. }
                    ) {
                        push_item(
                            &mut items,
                            data.reference.name.clone(),
                            CompletionItemKind::MODULE,
                            Group::Local,
                            None,
                            None,
                        );
                    }
                }
            }
        }
        CompletionContext::ArrowCommand { kind } => match kind {
            ArrowKind::Uses => push_keywords(&mut items, &["with", "effective"], Group::Command),
            ArrowKind::Data | ArrowKind::ValueList => {
                for command in TypeConstraintCommand::ALL {
                    if command.is_data_constraint()
                        && !matches!(
                            (kind, command),
                            (ArrowKind::Data, TypeConstraintCommand::Add)
                                | (ArrowKind::ValueList, TypeConstraintCommand::Default)
                        )
                    {
                        push_item(
                            &mut items,
                            command.to_string(),
                            CompletionItemKind::KEYWORD,
                            Group::Command,
                            None,
                            None,
                        );
                    }
                }
            }
            ArrowKind::RuleExpr => {
                push_keywords(
                    &mut items,
                    &[
                        "find", "first", "last", "sum", "avg", "product", "count", "min", "max",
                        "any", "all", "where", "sort", "top", "add", "key", "round", "floor",
                        "ceil",
                    ],
                    Group::Command,
                );
            }
            ArrowKind::SpecList => {
                push_keywords(&mut items, &["option", "options", "help"], Group::Command)
            }
            ArrowKind::InstanceList => {
                push_keywords(&mut items, &["key", "add"], Group::Command);
            }
        },
        CompletionContext::Expression => {
            push_item(
                &mut items,
                "now".into(),
                CompletionItemKind::VARIABLE,
                Group::Keyword,
                Some("Calculation clock supplied as a date".into()),
                None,
            );
            push_keywords(
                &mut items,
                &[
                    "unless", "then", "not", "and", "or", "in", "as", "veto", "past", "future",
                    "true", "false", "yes", "no", "sqrt", "sin", "cos", "tan", "asin", "acos",
                    "atan", "log", "exp", "abs", "lower", "upper",
                ],
                Group::Keyword,
            );
            if let Some((_, spec)) = parse.and_then(|p| {
                classified
                    .spec
                    .as_ref()
                    .and_then(|(_, name, _)| enclosing_spec_named(p, name))
            }) {
                push_locals(&mut items, spec);
            }
            push_show(&mut items, classified, engine);
        }
        CompletionContext::UsesTarget => {
            if classified.after_uses {
                push_keywords(&mut items, &["global"], Group::Keyword);
            }
            if let Some(engine) = engine {
                for spec in engine
                    .specs()
                    .chain(engine.specs_in(lemma_engine::STANDARD_BOOK))
                {
                    if let Some(name) = spec.book.clone() {
                        push_item(
                            &mut items,
                            name,
                            CompletionItemKind::MODULE,
                            Group::Spec,
                            None,
                            None,
                        );
                    }
                    {
                        push_item(
                            &mut items,
                            spec.declaration.name.clone(),
                            CompletionItemKind::CLASS,
                            Group::Spec,
                            None,
                            None,
                        );
                    }
                }
            }
        }
        CompletionContext::UnitLiteral { data_name } => {
            push_units(&mut items, classified, parse, engine, data_name.as_deref());
        }
        CompletionContext::SpecMember { alias } => {
            push_spec_members(&mut items, classified, parse, engine, alias);
        }
        CompletionContext::TypeMember { alias } => {
            push_type_members(&mut items, classified, parse, engine, alias);
        }
        CompletionContext::InstanceListField { element } => {
            push_type_members(&mut items, classified, parse, engine, element);
        }
    }

    let mut ranked: Vec<RankedItem> = items.into_values().collect();
    if !partial.is_empty() {
        let needle = partial.to_ascii_lowercase();
        ranked.retain(|item| item.item.label.to_ascii_lowercase().starts_with(&needle));
    }
    ranked.sort_by(|a, b| {
        a.group
            .cmp(&b.group)
            .then_with(|| a.item.label.cmp(&b.item.label))
    });
    ranked
        .into_iter()
        .map(|mut ranked| {
            ranked.item.text_edit = Some(CompletionTextEdit::Edit(TextEdit {
                range: classified.replace_range,
                new_text: ranked.item.label.clone(),
            }));
            ranked.item
        })
        .collect()
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Group {
    Keyword,
    Command,
    Type,
    Local,
    Show,
    Spec,
    Unit,
}

struct RankedItem {
    group: Group,
    item: CompletionItem,
}

enum EnclosingStatement<'a> {
    Data(&'a LemmaData),
    Rule,
    Meta,
}

fn current_line_prefix(text: &str, offset: usize) -> (usize, &str) {
    let clamped = offset.min(text.len());
    let line_start = text[..clamped].rfind('\n').map(|i| i + 1).unwrap_or(0);
    (line_start, &text[line_start..clamped])
}

fn lex_prefix(prefix: &str) -> PrefixTokens {
    let mut lexer = Lexer::new(prefix, &SourceType::Volatile);
    let mut kinds = Vec::new();
    let mut texts = Vec::new();
    let mut last_end_at_cursor = false;
    let mut last_text = String::new();
    let mut last_span_in_prefix = None;
    while let Ok(tok) = lexer.next_token() {
        if tok.kind == TokenKind::Eof {
            break;
        }
        last_end_at_cursor = tok.span.end == prefix.len();
        last_text = tok.text.of(prefix).to_string();
        last_span_in_prefix = Some((tok.span.start, tok.span.end));
        kinds.push(tok.kind);
        texts.push(tok.text.of(prefix).to_string());
    }
    PrefixTokens {
        kinds,
        texts,
        last_end_at_cursor,
        last_text,
        last_span_in_prefix,
    }
}

fn replace_range_for(
    text: &str,
    line_start: usize,
    tokens: &PrefixTokens,
    cursor: Position,
) -> Range {
    if tokens.last_end_at_cursor {
        if let Some((start, end)) = tokens.last_span_in_prefix {
            return span_to_range(text, line_start + start, line_start + end);
        }
    }
    Range {
        start: cursor,
        end: cursor,
    }
}

fn context_from_prefix(
    tokens: &PrefixTokens,
    statement: Option<&EnclosingStatement<'_>>,
) -> Option<CompletionContext> {
    if tokens.kinds.is_empty() {
        return None;
    }

    let kinds = significant_kinds(tokens);
    if kinds.is_empty() {
        return None;
    }

    if kinds.contains(&TokenKind::Uses) {
        return Some(CompletionContext::UsesTarget);
    }

    if let Some(arrow_at) = kinds.iter().rposition(|k| *k == TokenKind::Arrow) {
        let after = &kinds[arrow_at + 1..];
        if unit_command_after_arrow(after, tokens) {
            let data_name = statement.and_then(|s| match s {
                EnclosingStatement::Data(d) => Some(d.reference.name.clone()),
                _ => None,
            });
            return Some(CompletionContext::UnitLiteral { data_name });
        }
        let kind = match statement {
            Some(EnclosingStatement::Rule) => ArrowKind::RuleExpr,
            Some(EnclosingStatement::Data(_)) => ArrowKind::Data,
            _ => {
                if kinds
                    .iter()
                    .any(|k| matches!(k, TokenKind::Rule | TokenKind::Test))
                {
                    ArrowKind::RuleExpr
                } else {
                    ArrowKind::Data
                }
            }
        };
        return Some(CompletionContext::ArrowCommand { kind });
    }

    if kinds.contains(&TokenKind::Data) && kinds.contains(&TokenKind::Colon) {
        return Some(CompletionContext::TypeAnnotation);
    }
    if kinds
        .iter()
        .any(|k| matches!(k, TokenKind::Rule | TokenKind::Test))
        && kinds.contains(&TokenKind::Colon)
    {
        if let Some(alias) = member_access_alias(tokens) {
            return Some(CompletionContext::SpecMember { alias });
        }
        return Some(CompletionContext::Expression);
    }
    if matches!(kinds[0], TokenKind::Spec | TokenKind::Book) && kinds.len() <= 3 {
        return Some(CompletionContext::FileTop);
    }
    None
}

struct Lexed {
    kind: TokenKind,
    text: String,
    end: usize,
}

enum ListCursor {
    UsesCommand,
    ValueCommand,
    InstanceCommand,
    SpecCommand,
    Field { element: String },
    TypeDot { alias: String },
}

enum BodyMode {
    Top,
    Command,
    KeyStart,
    KeyName,
    AddHole,
    AddPath,
    AddValue,
    AddNames,
}

/// Where the cursor sits in a `data` list, from the token prefix. Works when the
/// trailing `->` or field has not parsed yet.
fn list_cursor(text: &str, offset: usize) -> Option<ListCursor> {
    let tokens = structural_tokens(text, offset);
    let mut spec_name: Option<String> = None;
    let mut uses_aliases: Vec<String> = Vec::new();
    let mut result = None;
    let mut i = 0;
    while i < tokens.len() {
        match tokens[i].kind {
            TokenKind::Spec if !matches!(tokens.get(i + 1), Some(t) if t.kind == TokenKind::List) =>
            {
                uses_aliases.clear();
                result = None;
                if let Some(name) = label_at(&tokens, i + 1) {
                    spec_name = Some(name);
                    i += 2;
                } else {
                    i += 1;
                }
            }
            TokenKind::Uses => {
                result = None;
                i = consume_uses(&tokens, i, &mut uses_aliases);
                if tokens[i..].iter().all(|t| !is_decl(&t.kind))
                    && tokens.last().is_some_and(|t| t.kind == TokenKind::Arrow)
                {
                    result = Some(ListCursor::UsesCommand);
                }
            }
            TokenKind::Rule | TokenKind::Test | TokenKind::Meta | TokenKind::Book => {
                result = None;
                i += 1;
            }
            TokenKind::Data => {
                i = consume_data(&tokens, i, &spec_name, &uses_aliases, &mut result);
            }
            _ => i += 1,
        }
    }
    result
}

fn structural_tokens(text: &str, offset: usize) -> Vec<Lexed> {
    let prefix = &text[..offset.min(text.len())];
    let mut lexer = Lexer::new(prefix, &SourceType::Volatile);
    let mut tokens = Vec::new();
    while let Ok(tok) = lexer.next_token() {
        if tok.kind == TokenKind::Eof {
            break;
        }
        tokens.push(Lexed {
            kind: tok.kind,
            text: tok.text.of(prefix).to_string(),
            end: tok.span.end,
        });
    }
    if let Some(last) = tokens.last() {
        if last.end == prefix.len() && is_word(&last.kind) {
            tokens.pop();
        }
    }
    tokens
}

fn is_word(kind: &TokenKind) -> bool {
    can_be_label(kind)
        || !matches!(
            kind,
            TokenKind::Colon
                | TokenKind::Dot
                | TokenKind::Arrow
                | TokenKind::Comma
                | TokenKind::LParen
                | TokenKind::RParen
                | TokenKind::Plus
                | TokenKind::Minus
                | TokenKind::Star
                | TokenKind::Slash
                | TokenKind::Percent
                | TokenKind::PercentPercent
                | TokenKind::Caret
                | TokenKind::Gt
                | TokenKind::Lt
                | TokenKind::Gte
                | TokenKind::Lte
                | TokenKind::Ellipsis
                | TokenKind::NumberLit
                | TokenKind::StringLit
                | TokenKind::Commentary
                | TokenKind::Eof
                | TokenKind::LogicalName
        )
}

fn is_decl(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Spec
            | TokenKind::Data
            | TokenKind::Rule
            | TokenKind::Test
            | TokenKind::Uses
            | TokenKind::Meta
            | TokenKind::Book
    )
}

fn label_at(tokens: &[Lexed], index: usize) -> Option<String> {
    let tok = tokens.get(index)?;
    if can_be_label(&tok.kind) || tok.kind == TokenKind::LogicalName {
        Some(tok.text.to_ascii_lowercase())
    } else {
        None
    }
}

fn consume_uses(tokens: &[Lexed], uses_at: usize, aliases: &mut Vec<String>) -> usize {
    let mut j = uses_at + 1;
    let Some(first) = tokens.get(j) else {
        return j;
    };
    if first.kind == TokenKind::LogicalName && first.text.starts_with('@') {
        j += 1;
        if let Some(name) = label_at(tokens, j) {
            aliases.push(name);
            j += 1;
        }
        return j;
    }
    if let Some(first_name) = label_at(tokens, j) {
        j += 1;
        if tokens
            .get(j)
            .is_some_and(|tok| tok.kind == TokenKind::Colon)
        {
            j += 1;
            if label_at(tokens, j).is_some() {
                aliases.push(first_name);
                j += 1;
            }
        } else {
            aliases.push(first_name);
        }
    }
    j
}

fn consume_data(
    tokens: &[Lexed],
    data_at: usize,
    spec_name: &Option<String>,
    uses_aliases: &[String],
    result: &mut Option<ListCursor>,
) -> usize {
    let mut j = data_at + 1;
    if label_at(tokens, j).is_none() {
        *result = None;
        return j;
    }
    j += 1;
    while tokens.get(j).is_some_and(|tok| tok.kind == TokenKind::Dot)
        && label_at(tokens, j + 1).is_some()
    {
        j += 2;
    }
    if !tokens
        .get(j)
        .is_some_and(|tok| tok.kind == TokenKind::Colon)
    {
        *result = None;
        return j;
    }
    j += 1;
    if matches!(tokens.get(j..j+2), Some([a,b]) if a.kind==TokenKind::Spec && b.kind==TokenKind::List)
    {
        j += 2;
        while j < tokens.len() && !is_decl(&tokens[j].kind) {
            j += 1;
        }
        *result = (j == tokens.len() && tokens[j - 1].kind == TokenKind::Arrow)
            .then_some(ListCursor::SpecCommand);
        return j;
    }
    let type_start = j;
    while j < tokens.len() && !is_decl(&tokens[j].kind) && tokens[j].kind != TokenKind::Arrow {
        j += 1;
    }
    let type_tokens = &tokens[type_start..j];
    if j == tokens.len() {
        if let Some(alias) = alias_before_trailing_dot(type_tokens) {
            *result = Some(ListCursor::TypeDot { alias });
            return j;
        }
    }
    let element = instance_element(type_tokens, spec_name, uses_aliases);
    if element.is_none() {
        while j < tokens.len() && !is_decl(&tokens[j].kind) {
            j += 1;
        }
        *result = (j == tokens.len()
            && tokens.last().is_some_and(|t| t.kind == TokenKind::Arrow)
            && type_tokens
                .last()
                .is_some_and(|t| t.kind == TokenKind::List))
        .then_some(ListCursor::ValueCommand);
        return j;
    }
    let mut mode = BodyMode::Top;
    while j < tokens.len() && !is_decl(&tokens[j].kind) {
        let kind = tokens[j].kind;
        if kind == TokenKind::Arrow {
            mode = BodyMode::Command;
            j += 1;
            continue;
        }
        match mode {
            BodyMode::Command => {
                mode = if kind == TokenKind::Key {
                    BodyMode::KeyStart
                } else if kind == TokenKind::Identifier
                    && tokens[j].text.eq_ignore_ascii_case("add")
                {
                    BodyMode::AddHole
                } else {
                    BodyMode::Top
                };
                j += 1;
            }
            BodyMode::KeyStart => {
                if can_be_label(&kind) || kind == TokenKind::Dot {
                    mode = BodyMode::KeyName;
                }
                j += 1;
            }
            BodyMode::KeyName => {
                if kind == TokenKind::Comma {
                    mode = BodyMode::KeyStart;
                }
                j += 1;
            }
            BodyMode::AddHole => {
                if can_be_label(&kind) {
                    mode = if opens_field_path(tokens, j) {
                        BodyMode::AddPath
                    } else {
                        BodyMode::AddNames
                    };
                } else if is_value_token(&kind) {
                    mode = BodyMode::AddValue;
                }
                j += 1;
            }
            BodyMode::AddPath => {
                if kind == TokenKind::Colon {
                    mode = BodyMode::AddValue;
                }
                j += 1;
            }
            BodyMode::AddValue => {
                if kind == TokenKind::Comma {
                    mode = BodyMode::AddHole;
                }
                j += 1;
            }
            BodyMode::AddNames => {
                j += 1;
            }
            BodyMode::Top => j += 1,
        }
    }
    *result = match mode {
        BodyMode::Command => element.map(|_| ListCursor::InstanceCommand),
        BodyMode::KeyStart | BodyMode::AddHole | BodyMode::AddPath => {
            element.map(|element| ListCursor::Field { element })
        }
        _ => None,
    };
    j
}

fn alias_before_trailing_dot(type_tokens: &[Lexed]) -> Option<String> {
    let last = type_tokens.last()?;
    if last.kind != TokenKind::Dot {
        return None;
    }
    let prev = type_tokens.get(type_tokens.len().checked_sub(2)?)?;
    if can_be_label(&prev.kind) || prev.kind == TokenKind::LogicalName {
        Some(prev.text.to_ascii_lowercase())
    } else {
        None
    }
}

fn instance_element(
    type_tokens: &[Lexed],
    spec_name: &Option<String>,
    uses_aliases: &[String],
) -> Option<String> {
    if type_tokens.len() != 2 || type_tokens[1].kind != TokenKind::List {
        return None;
    }
    let name = type_tokens[0].text.to_ascii_lowercase();
    if !can_be_label(&type_tokens[0].kind) {
        return None;
    }
    let is_spec = uses_aliases.iter().any(|alias| alias == &name)
        || spec_name.as_ref().is_some_and(|spec| spec == &name);
    is_spec.then_some(name)
}

fn opens_field_path(tokens: &[Lexed], label_at_index: usize) -> bool {
    let mut k = label_at_index + 1;
    loop {
        let Some(tok) = tokens.get(k) else {
            return false;
        };
        match tok.kind {
            TokenKind::Colon => return true,
            TokenKind::Dot => {
                k += 1;
                let Some(next) = tokens.get(k) else {
                    return true;
                };
                if !can_be_label(&next.kind) {
                    return false;
                }
                k += 1;
            }
            _ => return false,
        }
    }
}

fn is_value_token(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::StringLit
            | TokenKind::NumberLit
            | TokenKind::Minus
            | TokenKind::Plus
            | TokenKind::True
            | TokenKind::False
            | TokenKind::Yes
            | TokenKind::No
    )
}

fn member_access_alias(tokens: &PrefixTokens) -> Option<String> {
    let mut end = tokens.kinds.len();
    if tokens.last_end_at_cursor && end > 0 && tokens.kinds[end - 1] == TokenKind::Identifier {
        end -= 1;
    }
    if end < 2 || tokens.kinds[end - 1] != TokenKind::Dot {
        return None;
    }
    if tokens.kinds[end - 2] != TokenKind::Identifier {
        return None;
    }
    Some(tokens.texts[end - 2].clone())
}

fn cursor_ends_in_word(tokens: &PrefixTokens) -> bool {
    if !tokens.last_end_at_cursor {
        return false;
    }
    let Some(last) = tokens.kinds.last() else {
        return false;
    };
    can_be_label(last)
        || matches!(last, TokenKind::Identifier | TokenKind::LogicalName)
        || lemma_engine::parsing::try_parse_type_constraint_command(&tokens.last_text).is_some()
}

fn significant_kinds(tokens: &PrefixTokens) -> Vec<TokenKind> {
    if cursor_ends_in_word(tokens) {
        return tokens.kinds[..tokens.kinds.len() - 1].to_vec();
    }
    tokens.kinds.clone()
}

fn unit_command_after_arrow(after: &[TokenKind], tokens: &PrefixTokens) -> bool {
    if after.is_empty() {
        return false;
    }
    after.len() == 1
        && after[0] == TokenKind::Identifier
        && tokens.last_text.eq_ignore_ascii_case("unit")
        && !tokens.last_end_at_cursor
}

pub(crate) fn enclosing_spec<'a>(
    parse: &'a ParseResult,
    cursor_line: usize,
) -> Option<(&'a LemmaBook, &'a LemmaSpec)> {
    let mut best: Option<(&'a LemmaBook, &'a LemmaSpec)> = None;
    for (book, specs) in &parse.books {
        for spec in specs {
            if spec.start_line <= cursor_line {
                match best {
                    None => best = Some((book.as_ref(), spec)),
                    Some((_, prev)) if spec.start_line >= prev.start_line => {
                        best = Some((book.as_ref(), spec));
                    }
                    _ => {}
                }
            }
        }
    }
    best
}

fn enclosing_spec_named<'a>(
    parse: &'a ParseResult,
    name: &str,
) -> Option<(&'a LemmaBook, &'a LemmaSpec)> {
    for (book, specs) in &parse.books {
        for spec in specs {
            if spec.name == name {
                return Some((book.as_ref(), spec));
            }
        }
    }
    None
}

fn enclosing_statement<'a>(
    spec: &'a LemmaSpec,
    text: &str,
    position: Position,
) -> Option<EnclosingStatement<'a>> {
    for data in &spec.data {
        let range = span_to_range(
            text,
            data.source_location.span.start,
            data.source_location.span.end,
        );
        if position_within_range(position, &range) {
            return Some(EnclosingStatement::Data(data));
        }
    }
    for rule in &spec.rules {
        let range = span_to_range(
            text,
            rule.source_location.span.start,
            rule.source_location.span.end,
        );
        if position_within_range(position, &range) {
            return Some(EnclosingStatement::Rule);
        }
    }
    for meta in &spec.meta_fields {
        let range = span_to_range(
            text,
            meta.source_location.span.start,
            meta.source_location.span.end,
        );
        if position_within_range(position, &range) {
            return Some(EnclosingStatement::Meta);
        }
    }
    None
}

fn custom_type_names(spec: &LemmaSpec) -> Vec<String> {
    let mut names = Vec::new();
    for data in &spec.data {
        if let DataValue::Definition { base: Some(ty), .. } = &data.value {
            collect_parent_type_names(ty, &mut names);
        }
    }
    names
}

fn collect_parent_type_names(ty: &ParentType, names: &mut Vec<String>) {
    let mut current = ty;
    loop {
        match current {
            ParentType::Custom { name, .. } => {
                names.push(name.clone());
                return;
            }
            ParentType::Qualified { spec_alias, inner } => {
                names.push(spec_alias.clone());
                current = inner.as_ref();
            }
            ParentType::Ranged { inner } | ParentType::List { inner } => current = inner.as_ref(),
            ParentType::Primitive { .. } => return,
        }
    }
}

fn push_keywords(items: &mut BTreeMap<String, RankedItem>, labels: &[&str], group: Group) {
    for label in labels {
        debug_assert!(
            COMPLETION_KEYWORD_LABELS.contains(label)
                || *label == "range"
                || lemma_engine::parsing::try_parse_type_constraint_command(label).is_some(),
            "completion label {label} missing from lexer catalog (range is a postfix type word)"
        );
        push_item(
            items,
            (*label).to_string(),
            CompletionItemKind::KEYWORD,
            group,
            None,
            None,
        );
    }
}

fn push_locals(items: &mut BTreeMap<String, RankedItem>, spec: &LemmaSpec) {
    for data in &spec.data {
        push_item(
            items,
            data.reference.name.clone(),
            CompletionItemKind::FIELD,
            Group::Local,
            None,
            None,
        );
    }
    for rule in &spec.rules {
        push_item(
            items,
            rule.name.clone(),
            CompletionItemKind::FUNCTION,
            Group::Local,
            None,
            None,
        );
    }
}

fn push_show(
    items: &mut BTreeMap<String, RankedItem>,
    classified: &Classified,
    engine: Option<&Engine>,
) {
    let Some(engine) = engine else {
        return;
    };
    let Some((book, name, effective)) = &classified.spec else {
        return;
    };
    let Ok(show) = engine.selected_plan(book.as_deref(), name, effective.as_ref()) else {
        return;
    };
    for data in &show.spec().declaration.data {
        let key = &data.reference.name;
        let detail = show
            .plan
            .primitive(show.effective_at, key)
            .map(|p| p.to_string());
        let docs = show.plan.help(show.effective_at, key).map(str::to_owned);
        push_item(
            items,
            key.clone(),
            CompletionItemKind::FIELD,
            Group::Show,
            detail,
            docs,
        );
    }
    for key in show.spec().declaration.rules.iter().map(|r| &r.name) {
        push_item(
            items,
            key.clone(),
            CompletionItemKind::FUNCTION,
            Group::Show,
            None,
            None,
        );
    }
}

fn push_spec_members(
    items: &mut BTreeMap<String, RankedItem>,
    classified: &Classified,
    parse: Option<&ParseResult>,
    engine: Option<&Engine>,
    alias: &str,
) {
    let (Some(engine), Some(parse), Some((consumer_book, consumer_spec, consumer_effective))) =
        (engine, parse, classified.spec.as_ref())
    else {
        return;
    };
    let Some((_, spec)) = enclosing_spec_named(parse, consumer_spec) else {
        return;
    };
    let Some(import) = spec.data.iter().find(|data| data.reference.name == alias) else {
        return;
    };
    let DataValue::Import { spec_ref, .. } = &import.value else {
        return;
    };
    let book = spec_ref
        .book
        .as_ref()
        .map(|qualifier| qualifier.name.clone())
        .or_else(|| consumer_book.clone());
    let effective = spec_ref.effective.as_ref().or(consumer_effective.as_ref());
    let Ok(declaration) = engine.spec_declaration(book.as_deref(), &spec_ref.name, effective)
    else {
        return;
    };
    for data in &declaration.data {
        if matches!(data.value, DataValue::Definition { .. }) {
            push_item(
                items,
                data.reference.name.clone(),
                CompletionItemKind::FIELD,
                Group::Local,
                None,
                None,
            );
        }
    }
    for rule in &declaration.rules {
        push_item(
            items,
            rule.name.clone(),
            CompletionItemKind::FUNCTION,
            Group::Local,
            None,
            None,
        );
    }
}

fn push_type_members(
    items: &mut BTreeMap<String, RankedItem>,
    classified: &Classified,
    parse: Option<&ParseResult>,
    engine: Option<&Engine>,
    alias: &str,
) {
    let Some(parse) = parse else {
        return;
    };
    let Some((_, spec_name, _)) = classified.spec.as_ref() else {
        return;
    };
    let Some((_, spec)) = enclosing_spec_named(parse, spec_name) else {
        return;
    };
    let mut seen = Vec::new();
    for name in resolve_type_fields(spec, alias, parse, engine, &mut seen) {
        push_item(
            items,
            name,
            CompletionItemKind::FIELD,
            Group::Local,
            None,
            None,
        );
    }
}

fn resolve_type_fields(
    spec: &LemmaSpec,
    element: &str,
    parse: &ParseResult,
    engine: Option<&Engine>,
    seen: &mut Vec<String>,
) -> Vec<String> {
    let mut element = element.to_ascii_lowercase();
    loop {
        if seen.iter().any(|name| name == &element) {
            return Vec::new();
        }
        seen.push(element.clone());
        if let Some(next) = different_list_element(spec, &element) {
            element = next;
            continue;
        }
        if let Some(data) = spec.data.iter().find(|data| data.reference.name == element) {
            match &data.value {
                DataValue::Import { spec_ref, .. } => {
                    return fields_of_spec_ref(spec_ref, spec, parse, engine);
                }
                DataValue::Definition {
                    base: Some(ParentType::List { inner }),
                    ..
                } if custom_list_element(inner).is_some_and(|name| name == element) => {
                    return definition_names(spec);
                }
                _ => {}
            }
        }
        if spec.name == element {
            return definition_names(spec);
        }
        return find_parsed_spec(parse, &element)
            .map(definition_names)
            .unwrap_or_default();
    }
}

/// Lowercased element name when `element` is a list of a different custom type.
fn different_list_element(spec: &LemmaSpec, element: &str) -> Option<String> {
    let data = spec
        .data
        .iter()
        .find(|data| data.reference.name == element)?;
    let DataValue::Definition {
        base: Some(ParentType::List { inner }),
        ..
    } = &data.value
    else {
        return None;
    };
    let inner_name = custom_list_element(inner)?;
    if inner_name == element {
        return None;
    }
    Some(inner_name.to_ascii_lowercase())
}

fn custom_list_element(ty: &ParentType) -> Option<String> {
    let mut current = ty;
    loop {
        match current {
            ParentType::Custom { name } => return Some(name.clone()),
            ParentType::List { inner } => current = inner,
            ParentType::Ranged { .. }
            | ParentType::Qualified { .. }
            | ParentType::Primitive { .. } => return None,
        }
    }
}

fn fields_of_spec_ref(
    spec_ref: &lemma_engine::parsing::SpecRef,
    consumer: &LemmaSpec,
    parse: &ParseResult,
    engine: Option<&Engine>,
) -> Vec<String> {
    if let Some(spec) = find_parsed_spec(parse, &spec_ref.name) {
        return definition_names(spec);
    }
    let Some(engine) = engine else {
        return Vec::new();
    };
    let book = spec_ref
        .book
        .as_ref()
        .map(|qualifier| qualifier.name.as_str());
    let effective = spec_ref.effective.as_ref().or(consumer.effective_from());
    engine
        .spec_declaration(book, &spec_ref.name, effective)
        .map(definition_names)
        .unwrap_or_default()
}

fn find_parsed_spec<'a>(parse: &'a ParseResult, name: &str) -> Option<&'a LemmaSpec> {
    let canonical = name.to_ascii_lowercase();
    parse
        .books
        .iter()
        .find_map(|(_, specs)| specs.iter().find(|spec| spec.name == canonical))
}

fn definition_names(spec: &LemmaSpec) -> Vec<String> {
    spec.data
        .iter()
        .filter_map(|data| match &data.value {
            DataValue::Definition { .. } => Some(data.reference.name.clone()),
            DataValue::Import { .. } | DataValue::ImportList { .. } => None,
        })
        .collect()
}

fn push_units(
    items: &mut BTreeMap<String, RankedItem>,
    classified: &Classified,
    parse: Option<&ParseResult>,
    engine: Option<&Engine>,
    data_name: Option<&str>,
) {
    if let (Some(engine), Some((book, spec, effective)), Some(data_name)) =
        (engine, classified.spec.as_ref(), data_name)
    {
        if let Ok(show) = engine.selected_plan(book.as_deref(), spec, effective.as_ref()) {
            if let Some(units) = show.plan.units(show.effective_at, data_name) {
                for name in units.into_iter().map(str::to_owned) {
                    push_item(
                        items,
                        name,
                        CompletionItemKind::UNIT,
                        Group::Unit,
                        None,
                        None,
                    );
                }
            }
        }
    }
    if let (Some(parse), Some(data_name)) = (parse, data_name) {
        if let Some((_, spec)) = classified
            .spec
            .as_ref()
            .and_then(|(_, name, _)| enclosing_spec_named(parse, name))
        {
            for data in &spec.data {
                if data.reference.name != data_name {
                    continue;
                }
                for name in ast_unit_names(data) {
                    push_item(
                        items,
                        name,
                        CompletionItemKind::UNIT,
                        Group::Unit,
                        None,
                        None,
                    );
                }
            }
        }
    }
}

fn ast_unit_names(data: &LemmaData) -> Vec<String> {
    let DataValue::Definition {
        constraints: Some(constraints),
        ..
    } = &data.value
    else {
        return Vec::new();
    };
    constraints
        .iter()
        .filter(|c| c.command == TypeConstraintCommand::Unit)
        .filter_map(|c| match c.args.first() {
            Some(CommandArg::Label(name)) => Some(name.clone()),
            _ => None,
        })
        .collect()
}

fn push_item(
    items: &mut BTreeMap<String, RankedItem>,
    label: String,
    kind: CompletionItemKind,
    group: Group,
    detail: Option<String>,
    documentation: Option<String>,
) {
    if label.is_empty() || items.contains_key(&label) {
        return;
    }
    let mut item = CompletionItem::new_simple(label.clone(), String::new());
    item.label = label.clone();
    item.kind = Some(kind);
    item.detail = detail;
    item.documentation = documentation.map(|value| {
        Documentation::MarkupContent(MarkupContent {
            kind: MarkupKind::Markdown,
            value,
        })
    });
    items.insert(label, RankedItem { group, item });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lsp::diagnostics::byte_offset_to_position;
    use lemma_engine::{
        parsing::{parse, source::SourceType},
        Engine, ResourceLimits,
    };

    fn labels_at(src: &str, marker: &str) -> Vec<String> {
        let (text, position) = position_at_marker(src, marker);
        let parse = parse(
            &text,
            SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .ok();
        complete(&text, position, parse.as_ref(), None)
            .into_iter()
            .map(|i| i.label)
            .collect()
    }

    fn labels_with_engine(src: &str, marker: &str) -> Vec<String> {
        let (text, position) = position_at_marker(src, marker);
        let parse = parse(
            &text,
            SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .expect("BUG: completion test source must parse");
        let mut engine = Engine::new();
        engine
            .load(text.as_str())
            .expect("BUG: completion test source must load");
        complete(&text, position, Some(&parse), Some(&engine))
            .into_iter()
            .map(|i| i.label)
            .collect()
    }

    fn context_at(src: &str, marker: &str) -> CompletionContext {
        let (text, position) = position_at_marker(src, marker);
        let parse = parse(
            &text,
            SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .ok();
        classify(&text, position, parse.as_ref())
    }

    fn position_at_marker(src: &str, marker: &str) -> (String, Position) {
        let offset = src
            .find(marker)
            .unwrap_or_else(|| panic!("marker {marker:?} missing"));
        let text = src.replace(marker, "");
        let position = byte_offset_to_position(&text, offset);
        (text, position)
    }

    #[test]
    fn test_declarations_are_contextual() {
        assert!(labels_at("|", "|").iter().any(|label| label == "test spec"));
        assert!(labels_at("test spec prices\n|", "|")
            .iter()
            .any(|label| label == "test"));
        assert!(!labels_at("spec prices\n|", "|")
            .iter()
            .any(|label| label == "test"));
        assert_eq!(
            context_at("test spec prices\ntest free: |", "|"),
            CompletionContext::Expression
        );
    }

    #[test]
    fn file_top_offers_book_and_spec() {
        let labels = labels_at("|", "|");
        assert!(labels.contains(&"spec".to_string()));
        assert!(labels.contains(&"book".to_string()));
        assert!(!labels.contains(&"data".to_string()));
    }

    #[test]
    fn spec_body_offers_declarations() {
        let labels = labels_at("spec pricing\n|", "|");
        assert!(labels.contains(&"data".to_string()));
        assert!(labels.contains(&"rule".to_string()));
        assert!(labels.contains(&"uses".to_string()));
        assert!(labels.contains(&"meta".to_string()));
    }

    #[test]
    fn type_annotation_after_data_colon() {
        assert_eq!(
            context_at("spec pricing\ndata qty: |", "|"),
            CompletionContext::TypeAnnotation
        );
        let labels = labels_at("spec pricing\ndata qty: |", "|");
        assert!(labels.contains(&"number".to_string()));
        assert!(labels.contains(&"measure".to_string()));
        assert!(labels.contains(&"list".to_string()));
        assert!(labels.contains(&"spec list".to_string()));
    }

    #[test]
    fn arrow_on_data_offers_data_commands_not_list_queries() {
        assert!(matches!(
            context_at("spec pricing\ndata qty: number\n  -> |", "|"),
            CompletionContext::ArrowCommand {
                kind: ArrowKind::Data
            }
        ));
        let labels = labels_at("spec pricing\ndata qty: number\n  -> |", "|");
        assert!(labels.contains(&"default".to_string()));
        assert!(!labels.contains(&"add".to_string()));
        assert!(labels.contains(&"minimum".to_string()));
        assert!(labels.contains(&"above".to_string()));
        assert!(labels.contains(&"below".to_string()));
        assert!(labels.contains(&"unit".to_string()));
        assert!(!labels.contains(&"where".to_string()));
        assert!(!labels.contains(&"sum".to_string()));
    }

    #[test]
    fn arrow_on_rule_offers_list_queries() {
        assert!(matches!(
            context_at(
                "spec pricing\ndata rows: number list\nrule total: rows -> |",
                "|"
            ),
            CompletionContext::ArrowCommand {
                kind: ArrowKind::RuleExpr
            }
        ));
        let labels = labels_at(
            "spec pricing\ndata rows: number list\nrule total: rows -> |",
            "|",
        );
        assert!(labels.contains(&"sum".to_string()));
        assert!(labels.contains(&"where".to_string()));
        assert!(labels.contains(&"key".to_string()));
        assert!(labels.contains(&"round".to_string()));
        assert!(labels.contains(&"floor".to_string()));
        assert!(labels.contains(&"ceil".to_string()));
        assert!(!labels.contains(&"minimum".to_string()));
    }

    #[test]
    fn expression_offers_clock_and_mathematical_prefixes() {
        let labels = labels_at("spec payroll\ndata hours: number\nrule premium: 2 + |", "|");
        for keyword in [
            "now", "sqrt", "sin", "cos", "tan", "asin", "acos", "atan", "log", "exp", "abs",
            "lower", "upper",
        ] {
            assert!(
                labels.iter().any(|label| label == keyword),
                "{keyword} missing from {labels:?}"
            );
        }
    }

    #[test]
    fn expression_offers_local_data_and_rule_names() {
        let src = "spec pricing\ndata qty: number\nrule total: |qty\n";
        assert_eq!(context_at(src, "|"), CompletionContext::Expression);
        let labels = labels_at(src, "|");
        assert!(
            labels.contains(&"qty".to_string()),
            "locals missing: {labels:?}"
        );
        assert!(labels.contains(&"total".to_string()));
    }

    #[test]
    fn uses_target_context() {
        assert_eq!(
            context_at("spec pricing\nuses |", "|"),
            CompletionContext::UsesTarget
        );
    }

    #[test]
    fn global_qualifies_an_import() {
        assert!(!labels_at("|", "|").contains(&"global".to_string()));
        let labels = labels_at("spec shop\nuses |", "|");
        assert!(labels.contains(&"global".to_string()));
        assert!(!labels_at("spec shop\nuses global |", "|").contains(&"global".to_string()));
        assert!(!labels_at("spec shop\nuses purchase: |", "|").contains(&"global".to_string()));
    }

    #[test]
    fn parse_failed_still_offers_type_keywords() {
        let labels = labels_at("spec broken\ndata x: |", "|");
        assert!(labels.contains(&"number".to_string()));
    }

    #[test]
    fn keyword_catalog_covers_spec() {
        assert!(COMPLETION_KEYWORD_LABELS.contains(&"spec"));
        assert!(COMPLETION_KEYWORD_LABELS.contains(&"uses"));
        assert_eq!(
            COMPLETION_KEYWORD_LABELS.len(),
            COMPLETION_KEYWORD_LABELS
                .iter()
                .copied()
                .collect::<std::collections::BTreeSet<_>>()
                .len()
        );
    }

    #[test]
    fn command_sets_partition_all_variants() {
        for command in TypeConstraintCommand::ALL {
            assert!(command.is_data_constraint());
            assert_eq!(
                lemma_engine::parsing::try_parse_type_constraint_command(&command.to_string()),
                Some(*command)
            );
        }
        let listed = TypeConstraintCommand::ALL.len();
        assert_eq!(listed, 16, "expected every TypeConstraintCommand variant");
    }

    #[test]
    fn show_backed_symbols_include_imported_data() {
        let src = r#"spec units_src
data mass: measure
  -> unit kg: 1.0

spec consumer
uses units_src
rule out: units_src.|mass
"#;
        let labels = labels_with_engine(src, "|");
        assert!(
            labels.contains(&"mass".to_string()) || labels.contains(&"out".to_string()),
            "show/local symbols missing: {labels:?}"
        );
    }

    #[test]
    fn spec_member_context_after_dot_in_rule() {
        let src = "spec consumer\nuses units_src\nrule out: units_src.|";
        assert_eq!(
            context_at(src, "|"),
            CompletionContext::SpecMember {
                alias: "units_src".to_string()
            }
        );
    }

    #[test]
    fn spec_member_context_while_typing_member() {
        let src = "spec consumer\nuses units_src\nrule out: units_src.ma|";
        assert_eq!(
            context_at(src, "|"),
            CompletionContext::SpecMember {
                alias: "units_src".to_string()
            }
        );
    }

    #[test]
    fn qualified_type_after_dot_in_data_is_type_member() {
        let src = "spec consumer\ndata x: units_src.|";
        assert_eq!(
            context_at(src, "|"),
            CompletionContext::TypeMember {
                alias: "units_src".to_string()
            }
        );
    }

    #[test]
    fn import_arrow_offers_bindings_only_on_uses() {
        let labels = labels_at("spec shop\nuses van\n  -> |", "|");
        assert!(labels.iter().any(|label| label == "with"));
        assert!(!labels
            .iter()
            .any(|label| label == "add" || label == "default"));
    }

    #[test]
    fn spec_list_arrow_offers_import_options() {
        let mut labels = labels_at("spec fleet\nuses van\ndata vehicles: spec list -> |", "|");
        labels.sort();
        assert_eq!(labels, ["help", "option", "options"]);
    }

    #[test]
    fn instance_list_arrow_offers_key_and_add_only() {
        let src = "spec payroll\nuses employee\ndata staff: employee list\n  -> |";
        assert_eq!(
            context_at(src, "|"),
            CompletionContext::ArrowCommand {
                kind: ArrowKind::InstanceList
            }
        );
        let labels = labels_at(src, "|");
        assert!(labels.contains(&"key".to_string()), "{labels:?}");
        assert!(labels.contains(&"add".to_string()), "{labels:?}");
        assert!(!labels.contains(&"minimum".to_string()), "{labels:?}");
        assert!(!labels.contains(&"where".to_string()), "{labels:?}");

        let self_list = "spec part\ndata components: part list\n  -> |";
        assert_eq!(
            context_at(self_list, "|"),
            CompletionContext::ArrowCommand {
                kind: ArrowKind::InstanceList
            }
        );
    }

    #[test]
    fn value_list_arrow_keeps_constraints_and_hides_key() {
        let src = "spec pricing\ndata money: measure\ndata fares: money list\n  -> |";
        assert!(
            matches!(
                context_at(src, "|"),
                CompletionContext::ArrowCommand {
                    kind: ArrowKind::ValueList
                }
            ),
            "got {:?}",
            context_at(src, "|")
        );
        let labels = labels_at(src, "|");
        assert!(!labels.contains(&"default".to_string()));
        assert!(labels.contains(&"add".to_string()), "{labels:?}");
        assert!(labels.contains(&"minimum".to_string()), "{labels:?}");
        assert!(!labels.contains(&"key".to_string()), "{labels:?}");
    }

    #[test]
    fn instance_list_field_hole_offers_row_data_names() {
        let src = "\
spec employee
data name: text
data salary: number
rule bonus: salary

spec payroll
uses employee
data staff: employee list
  -> add
    name: \"Ada\",
    |salary: 1
";
        assert_eq!(
            context_at(src, "|"),
            CompletionContext::InstanceListField {
                element: "employee".to_string()
            }
        );
        let labels = labels_at(src, "|");
        assert!(labels.contains(&"name".to_string()), "{labels:?}");
        assert!(labels.contains(&"salary".to_string()), "{labels:?}");
        assert!(!labels.contains(&"bonus".to_string()), "{labels:?}");

        let hole = "\
spec payroll
uses employee
data staff: employee list
  -> add
    |
";
        assert_eq!(
            context_at(hole, "|"),
            CompletionContext::InstanceListField {
                element: "employee".to_string()
            }
        );
    }

    #[test]
    fn data_type_path_offers_uses_alias_and_list_fields_not_rules() {
        let via_uses = "\
spec menu_item
data drink: text
data price: number
rule total: 1

spec order
uses menu_item
data ordered: menu_item.|drink
";
        assert_eq!(
            context_at(via_uses, "|"),
            CompletionContext::TypeMember {
                alias: "menu_item".to_string()
            }
        );
        let labels = labels_at(via_uses, "|");
        assert!(labels.contains(&"drink".to_string()), "{labels:?}");
        assert!(labels.contains(&"price".to_string()), "{labels:?}");
        assert!(!labels.contains(&"total".to_string()), "{labels:?}");

        let via_list = "\
spec menu_item
data drink: text
rule total: 1

spec order
uses menu_item
data menu: menu_item list
data ordered: menu.|drink
";
        assert_eq!(
            context_at(via_list, "|"),
            CompletionContext::TypeMember {
                alias: "menu".to_string()
            }
        );
        let labels = labels_at(via_list, "|");
        assert!(labels.contains(&"drink".to_string()), "{labels:?}");
        assert!(!labels.contains(&"total".to_string()), "{labels:?}");
    }

    #[test]
    fn unit_literal_after_unit_command() {
        let ctx = context_at("spec pricing\ndata qty: measure\n  -> unit |", "|");
        assert!(
            matches!(ctx, CompletionContext::UnitLiteral { .. }),
            "got {ctx:?}"
        );
    }
}
