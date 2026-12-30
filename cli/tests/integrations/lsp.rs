use super::lsp_session::{path_to_uri, write_lemma_file, LspSession};
use serde_json::json;
use std::fs;
use std::path::Path;

const LSP_ERROR_SEVERITY: i64 = 1;

fn coffee_order_fixture() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/integrations/fixtures_coffee_order.lemma");
    fs::read_to_string(path).expect("read coffee_order fixture")
}

#[test]
fn lsp_initialize_reports_capabilities() {
    let mut session = LspSession::spawn_lemma_lsp();
    let result = session.initialize(None);
    session.initialized();

    let caps = &result["capabilities"];
    assert!(
        caps.get("documentFormattingProvider").is_some(),
        "missing documentFormattingProvider: {caps}"
    );
    assert!(
        caps.get("semanticTokensProvider").is_some(),
        "missing semanticTokensProvider: {caps}"
    );
    assert!(
        caps.get("documentLinkProvider").is_some(),
        "missing documentLinkProvider: {caps}"
    );
    assert!(
        caps.get("completionProvider").is_some(),
        "missing completionProvider: {caps}"
    );
    assert_eq!(
        caps["definitionProvider"], true,
        "missing definitionProvider: {caps}"
    );

    session.shutdown();
}

#[test]
fn lsp_rejects_removed_stdio_flag() {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_lemma"))
        .args(["lsp", "--stdio"])
        .stdin(std::process::Stdio::null())
        .output()
        .expect("run lemma lsp --stdio");
    assert!(
        !output.status.success(),
        "lemma lsp --stdio must be rejected"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("unexpected argument '--stdio'"),
        "expected clap unexpected-argument error, got: {stderr}"
    );
}

#[test]
fn lsp_parse_error_publishes_diagnostics() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write_lemma_file(dir.path(), "broken.lemma", "not lemma syntax");
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, "not lemma syntax");

    let notification = session.wait_for_diagnostics(&uri);
    let diagnostics = notification["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert!(
        !diagnostics.is_empty(),
        "expected parse diagnostics, got: {notification}"
    );
    assert_eq!(
        diagnostics[0]["severity"].as_i64(),
        Some(LSP_ERROR_SEVERITY),
        "expected Error severity"
    );

    session.shutdown();
}

#[test]
fn lsp_valid_spec_has_no_diagnostics() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = r#"spec pricing 2026-01-01
"""
Bulk pricing.
"""

data qty: number
  -> minimum 0
  -> maximum 1000000
  -> help "Order quantity."
  -> suggest 10

rule total: qty
"#;
    assert_clean_document(dir.path(), "valid.lemma", source);
}

#[test]
fn lsp_zed_overtime_fixture_has_no_diagnostics() {
    let dir = tempfile::tempdir().expect("tempdir");
    assert_clean_document(
        dir.path(),
        "overtime.lemma",
        include_str!("fixtures_zed_overtime.lemma"),
    );
}

fn assert_clean_document(directory: &Path, name: &str, source: &str) {
    let path = write_lemma_file(directory, name, source);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, source);

    let notification = session.wait_for_diagnostics(&uri);
    let diagnostics = notification["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert!(
        diagnostics.is_empty(),
        "expected no diagnostics for valid quality-clean spec, got: {diagnostics:?}"
    );

    session.shutdown();
}

#[test]
fn lsp_instance_list_with_field_pairs_has_no_diagnostics() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = r#"spec item
data score: number

spec cart
uses item
data items: item list
  -> add score: 3
rule average:
  items -> avg score
"#;
    let path = write_lemma_file(dir.path(), "cart.lemma", source);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, source);

    let notification = session.wait_for_diagnostics(&uri);
    let diagnostics = notification["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert!(
        diagnostics.is_empty(),
        "expected no diagnostics for item/cart with field pairs, got: {diagnostics:?}"
    );

    session.shutdown();
}

#[test]
fn lsp_or_expression_has_no_diagnostics() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = r#"spec logical
data a: boolean
data b: boolean
rule r: a or b
"#;
    let path = write_lemma_file(dir.path(), "logical.lemma", source);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, source);

    let notification = session.wait_for_diagnostics(&uri);
    let diagnostics = notification["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert!(
        diagnostics.is_empty(),
        "expected no diagnostics for `a or b`, got: {diagnostics:?}"
    );

    let tokens = session.request(
        "textDocument/semanticTokens/full",
        json!({
            "textDocument": { "uri": uri }
        }),
    );
    assert!(
        tokens["data"]
            .as_array()
            .is_some_and(|data| !data.is_empty()),
        "expected semantic tokens for or expression, got: {tokens:?}"
    );

    session.shutdown();
}

#[test]
fn lsp_quality_issues_are_not_hint_diagnostics() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = r#"spec pricing
data qty: number
rule total: qty
"#;
    let path = write_lemma_file(dir.path(), "quality_gaps.lemma", source);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, source);

    let notification = session.wait_for_diagnostics(&uri);
    let diagnostics = notification["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert!(
        diagnostics.is_empty(),
        "quality recommendations must not publish as LSP diagnostics, got: {diagnostics:?}"
    );

    session.shutdown();
}

#[test]
fn lsp_formatting_returns_edit() {
    let dir = tempfile::tempdir().expect("tempdir");
    let messy = "spec messy\ndata   x:1\nrule y:x+1\n";
    let path = write_lemma_file(dir.path(), "messy.lemma", messy);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, messy);

    let result = session.request(
        "textDocument/formatting",
        json!({
            "textDocument": { "uri": uri },
            "options": { "tabSize": 2, "insertSpaces": true }
        }),
    );

    let edits = result.as_array().expect("formatting edits array");
    assert!(
        !edits.is_empty(),
        "expected formatting TextEdit[], got: {result:?}"
    );

    session.shutdown();
}

#[test]
fn lsp_formatting_skips_parse_error() {
    let dir = tempfile::tempdir().expect("tempdir");
    let broken = "this is not lemma";
    let path = write_lemma_file(dir.path(), "broken.lemma", broken);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, broken);

    let result = session.request(
        "textDocument/formatting",
        json!({
            "textDocument": { "uri": uri },
            "options": { "tabSize": 2, "insertSpaces": true }
        }),
    );

    assert!(
        result.is_null(),
        "formatting must return null for unparseable spec, got: {result:?}"
    );

    session.shutdown();
}

#[test]
fn lsp_semantic_tokens_on_valid_spec() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = coffee_order_fixture();
    let path = write_lemma_file(dir.path(), "coffee.lemma", &source);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, &source);

    let result = session.request(
        "textDocument/semanticTokens/full",
        json!({
            "textDocument": { "uri": uri }
        }),
    );

    let data = result["data"]
        .as_array()
        .expect("semantic token data array");
    assert!(
        !data.is_empty(),
        "expected semantic tokens for coffee_order, got: {result:?}"
    );

    session.shutdown();
}

#[test]
fn lsp_did_close_clears_diagnostics() {
    let dir = tempfile::tempdir().expect("tempdir");
    let broken = "not lemma syntax";
    let path = write_lemma_file(dir.path(), "broken.lemma", broken);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, broken);

    let with_errors = session.wait_for_diagnostics(&uri);
    assert!(
        !with_errors["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .is_empty(),
        "expected diagnostics before close"
    );

    session.did_close(&uri);
    let cleared = session.wait_for_diagnostics(&uri);
    let diagnostics = cleared["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert!(
        diagnostics.is_empty(),
        "didClose must publish empty diagnostics, got: {diagnostics:?}"
    );

    session.shutdown();
}

#[test]
fn lsp_did_save_without_open_does_not_kill_server() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write_lemma_file(dir.path(), "orphan_save.lemma", "spec x\ndata n: 1\n");
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_save(&uri, None);
    session.shutdown();
}

#[test]
fn lsp_did_save_after_close_does_not_kill_server() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = "spec saved\ndata n: 1\n";
    let path = write_lemma_file(dir.path(), "closed_save.lemma", source);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, source);
    let _ = session.wait_for_diagnostics(&uri);
    session.did_close(&uri);
    let _ = session.wait_for_diagnostics(&uri);
    session.did_save(&uri, None);
    session.shutdown();
}

#[test]
fn lsp_workspace_missing_ref_diagnostic() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = "spec orphan\nuses other: nonexistent\n";
    let path = write_lemma_file(dir.path(), "orphan.lemma", source);
    let uri = path_to_uri(&path);
    let root_uri = path_to_uri(dir.path());

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(Some(&root_uri));
    session.initialized();

    let notification = session.wait_for_diagnostics(&uri);
    let diagnostics = notification["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert!(
        !diagnostics.is_empty(),
        "workspace discovery must publish planning diagnostic for missing spec, got: {notification}"
    );

    session.shutdown();
}

#[test]
fn lsp_initialize_rejects_multi_root_workspace() {
    let first = tempfile::tempdir().expect("tempdir");
    let second = tempfile::tempdir().expect("tempdir");
    let mut session = LspSession::spawn_lemma_lsp();

    let response = session.request_message(
        "initialize",
        json!({
            "processId": null,
            "capabilities": {},
            "workspaceFolders": [
                { "uri": path_to_uri(first.path()), "name": "first" },
                { "uri": path_to_uri(second.path()), "name": "second" }
            ]
        }),
    );

    assert_eq!(response["error"]["code"], -32602, "got: {response}");
    let message = response["error"]["message"]
        .as_str()
        .expect("error message");
    assert!(
        message.contains("multi-root workspaces are not supported"),
        "got: {message}"
    );

    session.shutdown();
}

#[test]
fn lsp_initialize_rejects_non_file_workspace_folder() {
    let mut session = LspSession::spawn_lemma_lsp();

    let response = session.request_message(
        "initialize",
        json!({
            "processId": null,
            "capabilities": {},
            "workspaceFolders": [{ "uri": "untitled:Untitled-1", "name": "scratch" }]
        }),
    );

    assert_eq!(response["error"]["code"], -32602, "got: {response}");
    let message = response["error"]["message"]
        .as_str()
        .expect("error message");
    assert!(
        message.contains("workspace folder must be a file URI"),
        "got: {message}"
    );

    session.shutdown();
}

#[test]
fn lsp_duplicate_spec_reports_conflict_on_discovered_files() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path_a = write_lemma_file(dir.path(), "a.lemma", "spec conflict_test\ndata x: 1");
    let path_b = write_lemma_file(dir.path(), "b.lemma", "spec conflict_test\ndata x: 2");
    let uri_a = path_to_uri(&path_a);
    let uri_b = path_to_uri(&path_b);
    let root_uri = path_to_uri(dir.path());

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(Some(&root_uri));
    session.initialized();

    let notification_a = session.wait_for_diagnostics(&uri_a);
    let diagnostics_a = notification_a["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert!(diagnostics_a.is_empty(), "{notification_a}");
    let notification_b = session.wait_for_diagnostics(&uri_b);
    let diagnostics_b = notification_b["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert_eq!(diagnostics_b.len(), 1);
    let issue = &diagnostics_b[0];
    assert_eq!(issue["severity"], LSP_ERROR_SEVERITY);
    assert_eq!(issue["code"], "duplicate_spec");
    let related = &issue["relatedInformation"][0];
    assert_eq!(related["location"]["uri"], uri_a);
    assert_eq!(related["location"]["range"]["start"]["line"], 0);
    assert_eq!(related["message"], "First declaration");
    let message_b = diagnostics_b[0]["message"].as_str().unwrap_or("");
    assert!(
        message_b.contains("conflict_test") && message_b.contains("also declared"),
        "expected conflict message on second file, got: {message_b}"
    );

    session.shutdown();
}

fn completion_labels(result: &serde_json::Value) -> Vec<String> {
    let items = result
        .get("items")
        .and_then(|v| v.as_array())
        .or_else(|| result.as_array())
        .expect("completion items");
    items
        .iter()
        .filter_map(|item| {
            item.get("label")
                .and_then(|l| l.as_str())
                .map(str::to_string)
        })
        .collect()
}

#[test]
fn lsp_completion_type_keywords_after_data_colon() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = "spec pricing\ndata qty: \n";
    let path = write_lemma_file(dir.path(), "pricing.lemma", source);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, source);
    session.wait_for_diagnostics(&uri);

    let result = session.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 1, "character": 10 }
        }),
    );
    let labels = completion_labels(&result);
    assert!(
        labels.iter().any(|l| l == "number"),
        "expected number type keyword, got: {labels:?}"
    );

    session.shutdown();
}

#[test]
fn lsp_completion_arrow_commands_after_arrow() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = "spec pricing\ndata qty: number\n  -> \n";
    let path = write_lemma_file(dir.path(), "pricing.lemma", source);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, source);
    session.wait_for_diagnostics(&uri);

    let result = session.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 2, "character": 5 }
        }),
    );
    let labels = completion_labels(&result);
    assert!(
        labels.iter().any(|l| l == "minimum"),
        "expected minimum command, got: {labels:?}"
    );

    session.shutdown();
}

#[test]
fn lsp_completion_local_name_in_rule_expression() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = "spec pricing\ndata qty: number\nrule total: qty\n";
    let path = write_lemma_file(dir.path(), "pricing.lemma", source);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, source);
    session.wait_for_diagnostics(&uri);

    let result = session.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 2, "character": 12 }
        }),
    );
    let labels = completion_labels(&result);
    assert!(
        labels.iter().any(|l| l == "qty"),
        "expected local data qty, got: {labels:?}"
    );

    session.shutdown();
}

#[test]
fn lsp_completion_uses_target_from_specs() {
    let dir = tempfile::tempdir().expect("tempdir");
    let units = "spec mass_src\ndata mass: measure\n  -> unit kg: 1.0\n";
    let consumer = "spec pricing\nuses \n";
    let mass_path = write_lemma_file(dir.path(), "mass_src.lemma", units);
    let path = write_lemma_file(dir.path(), "pricing.lemma", consumer);
    let uri = path_to_uri(&path);
    let mass_uri = path_to_uri(&mass_path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&mass_uri, units);
    session.wait_for_diagnostics(&mass_uri);
    session.did_open(&uri, consumer);
    session.wait_for_diagnostics(&uri);

    let result = session.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 1, "character": 5 }
        }),
    );
    let labels = completion_labels(&result);
    assert!(
        labels.iter().any(|l| l == "mass_src" || l == "units"),
        "expected uses target from specs(), got: {labels:?}"
    );

    session.shutdown();
}

fn find_nth(text: &str, needle: &str, nth: usize) -> usize {
    let mut from = 0;
    for index in 0..=nth {
        let rel = text[from..]
            .find(needle)
            .unwrap_or_else(|| panic!("missing {needle} #{nth} in {text}"));
        let at = from + rel;
        if index == nth {
            return at;
        }
        from = at + needle.len();
    }
    unreachable!("loop returns on nth")
}

fn position_at(text: &str, byte: usize) -> (u32, u32) {
    let mut line = 0u32;
    let mut line_start = 0usize;
    for (index, ch) in text.bytes().enumerate() {
        if index == byte {
            break;
        }
        if ch == b'\n' {
            line += 1;
            line_start = index + 1;
        }
    }
    (line, (byte - line_start) as u32)
}

fn definition_at(
    session: &mut LspSession,
    uri: &str,
    text: &str,
    byte: usize,
) -> serde_json::Value {
    let (line, character) = position_at(text, byte);
    session.request(
        "textDocument/definition",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": line, "character": character }
        }),
    )
}

fn assert_name_location(
    result: &serde_json::Value,
    uri: &str,
    text: &str,
    needle: &str,
    nth: usize,
) {
    assert_eq!(result["uri"].as_str(), Some(uri), "location: {result}");
    let byte = find_nth(text, needle, nth);
    let (line, character) = position_at(text, byte);
    assert_eq!(result["range"]["start"]["line"], line, "location: {result}");
    assert_eq!(
        result["range"]["start"]["character"], character,
        "location: {result}"
    );
    assert_eq!(result["range"]["end"]["line"], line, "location: {result}");
    assert_eq!(
        result["range"]["end"]["character"],
        character + needle.encode_utf16().count() as u32,
        "location: {result}"
    );
}

#[test]
fn lsp_definition_local_data_and_rule() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = "spec pricing\ndata qty: number\nrule base: qty\nrule total: base\n";
    let path = write_lemma_file(dir.path(), "pricing.lemma", source);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, source);
    session.wait_for_diagnostics(&uri);

    let data = definition_at(&mut session, &uri, source, find_nth(source, "qty", 1));
    assert_name_location(&data, &uri, source, "qty", 0);

    let rule = definition_at(&mut session, &uri, source, find_nth(source, "base", 1));
    assert_name_location(&rule, &uri, source, "base", 0);

    session.shutdown();
}

#[test]
fn lsp_definition_dotted_path() {
    let dir = tempfile::tempdir().expect("tempdir");
    let employee = "spec employee\ndata salary: number\n";
    let payroll = "spec payroll\nuses employee\nrule pay: employee.salary\n";
    let employee_path = write_lemma_file(dir.path(), "employee.lemma", employee);
    let payroll_path = write_lemma_file(dir.path(), "payroll.lemma", payroll);
    let employee_uri = path_to_uri(&employee_path);
    let payroll_uri = path_to_uri(&payroll_path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&employee_uri, employee);
    session.did_open(&payroll_uri, payroll);
    session.wait_for_diagnostics(&payroll_uri);

    let dotted = find_nth(payroll, "employee.salary", 0);
    let alias = definition_at(&mut session, &payroll_uri, payroll, dotted);
    assert_name_location(&alias, &payroll_uri, payroll, "employee", 0);

    let field = definition_at(
        &mut session,
        &payroll_uri,
        payroll,
        dotted + "employee.".len(),
    );
    assert_name_location(&field, &employee_uri, employee, "salary", 0);

    session.shutdown();
}

#[test]
fn lsp_definition_uses_spec() {
    let dir = tempfile::tempdir().expect("tempdir");
    let employee = "spec employee\ndata salary: number\n";
    let payroll = "spec payroll\nuses employee\n";
    let employee_path = write_lemma_file(dir.path(), "employee.lemma", employee);
    let payroll_path = write_lemma_file(dir.path(), "payroll.lemma", payroll);
    let employee_uri = path_to_uri(&employee_path);
    let payroll_uri = path_to_uri(&payroll_path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&employee_uri, employee);
    session.did_open(&payroll_uri, payroll);
    session.wait_for_diagnostics(&payroll_uri);

    let spec = definition_at(
        &mut session,
        &payroll_uri,
        payroll,
        find_nth(payroll, "employee", 0),
    );
    assert_name_location(&spec, &employee_uri, employee, "employee", 0);

    session.shutdown();
}

#[test]
fn lsp_definition_type_path() {
    let dir = tempfile::tempdir().expect("tempdir");
    let bedragen = "spec bedragen\ndata money: measure\n  -> unit eur: 1\n";
    let payroll = "spec payroll\nuses bedragen\ndata variabel_machinetarief: bedragen.money\n  -> help \"Wat is het variabele machinetarief per uur?\"\n  -> suggest 0 eur\n";
    let bedragen_path = write_lemma_file(dir.path(), "bedragen.lemma", bedragen);
    let payroll_path = write_lemma_file(dir.path(), "payroll.lemma", payroll);
    let bedragen_uri = path_to_uri(&bedragen_path);
    let payroll_uri = path_to_uri(&payroll_path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&bedragen_uri, bedragen);
    session.did_open(&payroll_uri, payroll);
    session.wait_for_diagnostics(&payroll_uri);

    let dotted = find_nth(payroll, "bedragen.money", 0);
    let alias = definition_at(&mut session, &payroll_uri, payroll, dotted);
    assert_name_location(&alias, &payroll_uri, payroll, "bedragen", 0);

    let money = definition_at(
        &mut session,
        &payroll_uri,
        payroll,
        dotted + "bedragen.".len(),
    );
    assert_name_location(&money, &bedragen_uri, bedragen, "money", 0);

    session.shutdown();
}

#[test]
fn lsp_definition_unknown_name_and_keyword() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = "spec pricing\ndata qty: number\nrule total: missing\n";
    let path = write_lemma_file(dir.path(), "pricing.lemma", source);
    let uri = path_to_uri(&path);

    let mut session = LspSession::spawn_lemma_lsp();
    session.initialize(None);
    session.initialized();
    session.did_open(&uri, source);
    session.wait_for_diagnostics(&uri);

    let unknown = definition_at(&mut session, &uri, source, find_nth(source, "missing", 0));
    assert!(unknown.is_null(), "unknown name: {unknown}");

    let keyword = definition_at(&mut session, &uri, source, find_nth(source, "rule", 0));
    assert!(keyword.is_null(), "keyword: {keyword}");

    session.shutdown();
}

#[test]
fn quick_fixes_use_utf16_and_only_current_diagnostics() {
    let mut session = LspSession::spawn_lemma_lsp();
    assert_eq!(
        session.initialize(None)["capabilities"]["codeActionProvider"],
        true
    );
    session.initialized();
    let uri = "file:///pricing.lemma";
    let text = "spec pricing\ndata currency: text\nrule euro: \"💶\" is currncy";
    session.did_open(uri, text);
    let notification = session.wait_for_diagnostics(uri);
    let issue = &notification["params"]["diagnostics"][0];
    assert_eq!(issue["code"], "unknown_property", "{notification}");
    assert_eq!(issue["data"]["version"], 1);
    assert_eq!(issue["data"]["details"]["property"], "currncy");
    assert_eq!(
        issue["range"],
        json!({"start":{"line":2,"character":19},"end":{"line":2,"character":26}})
    );
    let params = json!({"textDocument":{"uri":uri},"range":issue["range"],"context":{"diagnostics":[issue],"only":["quickfix"]}});
    let method = "textDocument/codeAction";
    let actions = session.request(method, params.clone());
    let change = &actions[0]["edit"]["documentChanges"][0];
    assert_eq!(change["textDocument"]["version"], 1, "{actions}");
    assert_eq!(change["edits"][0]["newText"], "currency");
    assert_eq!(change["edits"][0]["range"], issue["range"]);
    let mut unrelated = params.clone();
    unrelated["context"]["only"] = json!(["source"]);
    assert_eq!(session.request(method, unrelated), json!([]));
    session.send_notification(
        "textDocument/didChange",
        json!({"textDocument":{"uri":uri,"version":2},"contentChanges":[{"text":text}]}),
    );
    assert_eq!(session.wait_for_diagnostics(uri)["params"]["version"], 2);
    assert_eq!(session.request(method, params), json!([]));
    session.shutdown();
}
