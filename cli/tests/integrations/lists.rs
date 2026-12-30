//! CLI JSON evaluation-data boundary for lists. Engine tests never use JSON.

use super::stop_child;
use assert_cmd::cargo::cargo_bin_cmd;
use predicates::prelude::*;
use serde_json::json;
use std::io::{BufRead, BufReader, Write};
use std::net::TcpStream;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use tempfile::TempDir;

const SERVER_PORT: u16 = 20110;

fn payroll_spec() -> &'static str {
    r#"
spec employee
data name: text
data salary: measure
  -> unit eur: 1.00

spec payroll
uses employee
data staff: employee list
  -> add name: "Ada", salary: 9000 eur

rule n:
  staff -> count

rule first_name:
  (staff -> first).name

rule lead:
  staff -> first

rule everyone:
  staff
"#
}

fn fares_spec() -> &'static str {
    r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur
rule total:
  fares -> sum
data express: boolean
rule fast:
  express
"#
}

fn part_spec() -> &'static str {
    r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data quantity: number
data own_cost: money
rule unit_cost:
  own_cost + (components -> sum(components.quantity * components.unit_cost))
"#
}

fn write_spec(dir: &std::path::Path, name: &str, body: &str) {
    std::fs::write(dir.join(name), body).unwrap();
}

fn evaluate_with_stdin(
    path: &std::path::Path,
    spec: &str,
    json: &str,
) -> assert_cmd::assert::Assert {
    cargo_bin_cmd!("lemma")
        .arg("evaluate")
        .arg("now=2026-03-15")
        .arg("--path")
        .arg(path)
        .arg(spec)
        .arg("-")
        .write_stdin(json.to_string())
        .assert()
}

fn make_request(id: u64, method: &str, mut params: serde_json::Value) -> serde_json::Value {
    if let Some(object) = params.as_object_mut() {
        object.entry("_meta").or_insert_with(|| {
            json!({
                "io.modelcontextprotocol/protocolVersion": "2026-07-28",
                "io.modelcontextprotocol/clientInfo": {
                    "name": "lemma-mcp-test",
                    "version": "0"
                },
                "io.modelcontextprotocol/clientCapabilities": {}
            })
        });
    }
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "method": method,
        "params": params
    })
}

fn mcp_session(path: &std::path::Path, messages: &[serde_json::Value]) -> Vec<serde_json::Value> {
    let bin = env!("CARGO_BIN_EXE_lemma");
    let mut cmd = Command::new(bin);
    cmd.arg("mcp")
        .arg("--path")
        .arg(path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    let mut child = cmd.spawn().expect("mcp");
    let mut stdin = child.stdin.take().unwrap();
    let stdout = child.stdout.take().unwrap();
    let reader = BufReader::new(stdout);
    let mut input = String::new();
    for msg in messages {
        input.push_str(&serde_json::to_string(msg).unwrap());
        input.push('\n');
    }
    stdin.write_all(input.as_bytes()).unwrap();
    drop(stdin);
    let mut responses = Vec::new();
    for line in reader.lines() {
        let line = line.unwrap();
        if line.trim().is_empty() {
            continue;
        }
        if let Ok(val) = serde_json::from_str::<serde_json::Value>(&line) {
            responses.push(val);
        }
    }
    child.wait().unwrap();
    responses
}

fn wait_for_port(port: u16, timeout: Duration) -> bool {
    let deadline = Instant::now() + timeout;
    while Instant::now() < deadline {
        if TcpStream::connect(("127.0.0.1", port)).is_ok() {
            return true;
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    false
}

#[test]
fn cli_stdin_replaces_value_list() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    evaluate_with_stdin(
        temp.path(),
        "fares_card",
        r#"{"fares": ["120 eur", {"eur": "64"}]}"#,
    )
    .success()
    .stdout(predicate::str::contains("184 eur"));
}

#[test]
fn cli_stdin_replaces_instance_list() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "payroll.lemma", payroll_spec());
    evaluate_with_stdin(
        temp.path(),
        "payroll",
        r#"{"staff": [{"name": "Grace", "salary": "9500 eur"}]}"#,
    )
    .success()
    .stdout(predicate::str::contains("Grace"));
}

#[test]
fn cli_stdin_nested_self_list() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "part.lemma", part_spec());
    evaluate_with_stdin(
        temp.path(),
        "part",
        r#"{
          "quantity": "1",
          "own_cost": "40 eur",
          "components": [{"quantity": "2", "own_cost": "5 eur"}]
        }"#,
    )
    .success()
    .stdout(predicate::str::contains("50 eur"));
}

#[test]
fn json_number_is_request_error() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    evaluate_with_stdin(temp.path(), "fares_card", r#"{"fares": [84]}"#)
        .failure()
        .stderr(predicate::str::contains(
            "Supply the number as a decimal string",
        ));
}

#[test]
fn json_number_unit_map_magnitude_is_request_error() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    evaluate_with_stdin(temp.path(), "fares_card", r#"{"fares": [{"eur": 84}]}"#)
        .failure()
        .stderr(predicate::str::contains(
            "Supply the number as a decimal string",
        ));
}

#[test]
fn json_boolean_is_accepted() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    evaluate_with_stdin(temp.path(), "fares_card", r#"{"express": true}"#)
        .success()
        .stdout(predicate::str::contains("true"));
}

#[test]
fn json_null_is_omitted() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    evaluate_with_stdin(
        temp.path(),
        "fares_card",
        r#"{"fares": null, "express": true}"#,
    )
    .success()
    .stdout(predicate::str::contains("89 eur"));
}

#[test]
fn json_null_list_item_is_request_error() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    evaluate_with_stdin(
        temp.path(),
        "fares_card",
        r#"{"fares": ["89 eur", null, "120 eur"]}"#,
    )
    .failure()
    .stderr(predicate::str::contains("fares.2: Expected a list item"));
}

#[test]
fn json_empty_array_is_explicit_empty_list() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    evaluate_with_stdin(temp.path(), "fares_card", r#"{"fares": []}"#)
        .success()
        .stdout(predicate::str::contains("0 eur"));
}

#[test]
fn json_keys_differing_only_in_case_are_request_error() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    evaluate_with_stdin(
        temp.path(),
        "fares_card",
        r#"{"express": true, "Express": false}"#,
    )
    .failure()
    .stderr(predicate::str::contains("express"));
}

#[test]
fn nested_object_as_uses_level_is_request_error() {
    let temp = TempDir::new().unwrap();
    write_spec(
        temp.path(),
        "nested.lemma",
        r#"
spec employee
data name: text
spec payroll
uses ada: employee
rule r: ada.name
"#,
    );
    evaluate_with_stdin(temp.path(), "payroll", r#"{"ada": {"name": "Ada"}}"#)
        .failure()
        .stderr(predicate::str::contains("ada"));
}

#[test]
fn cli_name_equals_value_on_list_key_is_request_error() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());

    cargo_bin_cmd!("lemma")
        .arg("evaluate")
        .arg("now=2026-03-15")
        .arg("--path")
        .arg(temp.path())
        .arg("fares_card")
        .arg("fares=89 eur")
        .assert()
        .failure()
        .stderr(predicate::str::contains("fares"));
}

/// POST `body` with `content_type` to `/{spec}` on a fresh server; returns status and JSON body.
fn http_post(
    path: &std::path::Path,
    port: u16,
    spec: &str,
    content_type: &str,
    body: &str,
) -> (reqwest::StatusCode, serde_json::Value) {
    let bin = env!("CARGO_BIN_EXE_lemma");
    let mut child = Command::new(bin)
        .arg("server")
        .arg("--path")
        .arg(path)
        .arg("--port")
        .arg(port.to_string())
        .spawn()
        .unwrap();
    if !wait_for_port(port, Duration::from_secs(30)) {
        stop_child(&mut child);
        panic!("server did not start");
    }
    let resp = reqwest::blocking::Client::new()
        .post(format!("http://127.0.0.1:{port}/{spec}"))
        .header("Content-Type", content_type)
        .body(body.to_string())
        .send()
        .expect("POST");
    let status = resp.status();
    let text = resp.text().unwrap();
    stop_child(&mut child);
    let json = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{e}: {text}"));
    (status, json)
}

#[test]
fn http_post_list_body() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    let (status, body) = http_post(
        temp.path(),
        SERVER_PORT,
        "fares_card",
        "application/json",
        r#"{"now": "2026-03-15", "fares": ["120 eur"]}"#,
    );
    assert!(status.is_success(), "POST list: {status} {body}");
    assert_eq!(body["results"]["total"]["result"], "120 eur", "{body}");
}

#[test]
fn http_post_null_list_item_is_request_error() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    let (status, body) = http_post(
        temp.path(),
        SERVER_PORT + 4,
        "fares_card",
        "application/json",
        r#"{"now": "2026-03-15", "fares": ["120 eur", null]}"#,
    );
    assert_eq!(status, reqwest::StatusCode::BAD_REQUEST, "{body}");
    assert!(
        body["diagnostics"][0]["message"]
            .as_str()
            .is_some_and(|e| e == "Expected a list item."
                && body["diagnostics"][0]["details"]["path"] == "fares.2"),
        "{body}"
    );
}

const BOUND_SLOT_SPEC: &str = r#"
spec inner
data slot: number
spec outer
data base: number
uses i: inner
  -> with slot: base
rule r: i.slot
"#;

#[test]
fn json_evaluate_data_cannot_override_sealed_uses_slot() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "bound.lemma", BOUND_SLOT_SPEC);
    evaluate_with_stdin(temp.path(), "outer", r#"{"i.slot": "5"}"#)
        .failure()
        .stderr(predicate::str::contains("sealed"));
}

#[test]
fn http_post_evaluate_data_cannot_override_sealed_uses_slot() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "bound.lemma", BOUND_SLOT_SPEC);
    let (status, body) = http_post(
        temp.path(),
        SERVER_PORT + 5,
        "outer",
        "application/json",
        r#"{"now": "2026-03-15", "i.slot": "5"}"#,
    );
    assert_eq!(status, reqwest::StatusCode::BAD_REQUEST, "{body}");
    assert!(
        body["diagnostics"][0]["message"]
            .as_str()
            .is_some_and(|e| e.contains("sealed")),
        "{body}"
    );
}

#[test]
fn http_post_instance_list_result_references_rows_table() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "payroll.lemma", payroll_spec());
    let (status, body) = http_post(
        temp.path(),
        SERVER_PORT + 2,
        "payroll",
        "application/json",
        r#"{"now": "2026-03-15", "staff": [{"name": "Grace", "salary": "9500 eur"}, {"name": "Linus", "salary": "8000 eur"}]}"#,
    );
    assert!(status.is_success(), "POST rows: {status} {body}");
    let lead = &body["results"]["lead"];
    assert_eq!(lead["row"]["instance"], "staff.1", "{body}");
    assert_eq!(lead["row"]["spec"], "employee", "{body}");
    let index = lead["row"]["index"].as_u64().expect("row index") as usize;
    let row = &body["rows"][index];
    assert_eq!(row["data"]["name"]["result"]["text"], "Grace", "{body}");
    let salary = &row["data"]["salary"]["result"];
    assert_eq!(salary["preferred_unit"], "eur", "{body}");
    assert_eq!(salary["measure"]["eur"]["numerator"], "9500", "{body}");
    assert_eq!(
        body["results"]["everyone"]["list"]
            .as_array()
            .expect("list items")
            .len(),
        2,
        "{body}"
    );
    assert_eq!(body["rows"].as_array().expect("rows").len(), 2, "{body}");
}

#[test]
fn http_form_body_on_list_key_is_request_error() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    let (status, body) = http_post(
        temp.path(),
        SERVER_PORT + 3,
        "fares_card",
        "application/x-www-form-urlencoded",
        "now=2026-03-15&fares=89+eur",
    );
    assert_eq!(status, reqwest::StatusCode::BAD_REQUEST, "{body}");
    assert_eq!(body["diagnostics"][0]["details"]["path"], "fares");
    assert_eq!(
        body["diagnostics"][0]["message"],
        "Expected an array for the measure list."
    );
}

#[test]
fn http_get_query_on_list_key_is_request_error() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "fares.lemma", fares_spec());
    let port = SERVER_PORT + 1;
    let bin = env!("CARGO_BIN_EXE_lemma");
    let mut child = Command::new(bin)
        .arg("server")
        .arg("--path")
        .arg(temp.path())
        .arg("--port")
        .arg(port.to_string())
        .spawn()
        .unwrap();
    if !wait_for_port(port, Duration::from_secs(30)) {
        stop_child(&mut child);
        panic!("server did not start");
    }
    let url = format!("http://127.0.0.1:{}/fares_card?fares=89%20eur", port);
    let resp = reqwest::blocking::get(&url).expect("GET");
    let status = resp.status();
    let body = resp.text().unwrap();
    stop_child(&mut child);
    assert!(
        !status.is_success(),
        "GET list key must fail, got {status} {body}"
    );
    assert!(body.contains("fares"), "{body}");
}

#[test]
fn mcp_run_with_list_data() {
    let temp = TempDir::new().unwrap();
    write_spec(temp.path(), "payroll.lemma", payroll_spec());
    let responses = mcp_session(
        temp.path(),
        &[
            make_request(1, "server/discover", json!({})),
            make_request(
                2,
                "tools/call",
                json!({
                    "name": "evaluate",
                    "arguments": {
                        "spec": "payroll",
                        "rules": "first_name",
                        "data": {
                            "staff": [{"name": "Grace", "salary": "9500 eur"}]
                        }
                    }
                }),
            ),
        ],
    );
    assert!(responses.len() >= 2);
    let text = responses[1]["result"]["content"][0]["text"]
        .as_str()
        .expect("evaluate text");
    assert!(text.contains("Grace"), "{text}");
}

#[test]
fn calculated_rows_keep_their_members_and_share_one_table_entry() {
    let temp = TempDir::new().unwrap();
    write_spec(
        temp.path(),
        "payroll.lemma",
        r#"
spec employee
data name: text
rule badge: name
spec payroll
uses employee
rule staff: employee list -> add name: "Ada"
rule lead: staff -> first
rule extended: staff -> add name: "Grace"
"#,
    );
    let output = cargo_bin_cmd!("lemma")
        .args(["evaluate", "payroll", "now=2026-03-15", "--json", "--path"])
        .arg(temp.path())
        .assert()
        .success();
    let body: serde_json::Value = serde_json::from_slice(&output.get_output().stdout).unwrap();
    let results = &body["results"];
    assert_eq!(results["lead"]["row"], results["staff"]["list"][0]["row"]);
    let rows = body["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 2, "{body}");
    for (item, name) in results["extended"]["list"]
        .as_array()
        .unwrap()
        .iter()
        .zip(["Ada", "Grace"])
    {
        let row = &rows[item["row"]["index"].as_u64().unwrap() as usize];
        assert_eq!(row["spec"], "employee");
        assert_eq!(row["data"]["name"]["result"]["text"], name);
        assert_eq!(row["rules"]["badge"]["result"]["text"], name);
    }
}

#[test]
fn selected_rows_use_the_authored_position_and_the_selected_members() {
    let temp = TempDir::new().unwrap();
    write_spec(
        temp.path(),
        "roster.lemma",
        r#"
spec line
data code: text
rule old_badge: code
spec line 2025-01-01
data code: text
rule new_badge: code
spec team
uses line
data members: line list -> add code: "Ada"
data title: text
rule lead: members -> first
spec roster
uses team
rule teams: team list -> add title: "Sales"
rule first_team: teams -> first
"#,
    );
    for (year, badge) in [("2024", "old_badge"), ("2026", "new_badge")] {
        let output = cargo_bin_cmd!("lemma")
            .args([
                "evaluate",
                "roster",
                "now=2026-03-15",
                "--effective",
                year,
                "--rules=first_team",
                "--json",
                "--path",
            ])
            .arg(temp.path())
            .assert()
            .success();
        let body: serde_json::Value = serde_json::from_slice(&output.get_output().stdout).unwrap();
        assert_eq!(
            body["results"]["first_team"]["row"]["instance"], "teams.1",
            "{body}"
        );
        let rows = body["rows"].as_array().unwrap();
        assert_eq!(rows.len(), 2, "{body}");
        let member = &rows[0]["data"]["members"]["result"]["list"][0]["row"];
        assert_eq!(member["instance"], "teams.1.members.1");
        assert_eq!(member, &rows[0]["rules"]["lead"]["result"]["row"]);
        let line = &rows[member["index"].as_u64().unwrap() as usize];
        assert_eq!(line["rules"][badge]["result"]["text"], "Ada");
    }
}

#[test]
fn rows_of_different_specs_report_their_own_spec() {
    let temp = TempDir::new().unwrap();
    write_spec(
        temp.path(),
        "fleet.lemma",
        r#"
spec van
data payload: number
rule cost: 95
spec bicycle
data electric: boolean
rule cost: 12 unless electric then 20
spec fleet
uses transporter: van -> with payload: 900
uses courier: bicycle
rule vehicles: spec list -> add transporter, courier
rule cheapest: vehicles -> sort cost -> first
"#,
    );
    let output = cargo_bin_cmd!("lemma")
        .args([
            "evaluate",
            "fleet",
            "now=2026-03-15",
            "courier.electric=true",
            "--json",
            "--path",
        ])
        .arg(temp.path())
        .assert()
        .success();
    let body: serde_json::Value = serde_json::from_slice(&output.get_output().stdout).unwrap();
    let list = body["results"]["vehicles"]["list"].as_array().unwrap();
    assert_eq!(list.len(), 2, "{body}");
    for (item, (instance, spec, field, value, cost)) in list.iter().zip([
        ("vehicles.1", "van", "payload", "900", "95"),
        ("vehicles.2", "bicycle", "electric", "true", "20"),
    ]) {
        assert_eq!(item["row"]["instance"], instance);
        assert_eq!(item["row"]["spec"], spec);
        let row = &body["rows"][item["row"]["index"].as_u64().unwrap() as usize];
        assert_eq!(row["spec"], spec);
        assert_eq!(row["data"].as_object().unwrap().len(), 1, "{row}");
        assert_eq!(row["data"][field]["result"]["result"], value);
        assert_eq!(row["rules"]["cost"]["result"]["result"], cost);
    }
    assert_eq!(body["results"]["cheapest"]["row"], list[1]["row"]);

    let shown = cargo_bin_cmd!("lemma")
        .args(["show", "fleet", "--path"])
        .arg(temp.path())
        .assert()
        .success();
    let shown = String::from_utf8_lossy(&shown.get_output().stdout).into_owned();
    assert!(
        shown.contains("rule vehicles: spec list -> add transporter, courier\n"),
        "{shown}"
    );

    let shown = cargo_bin_cmd!("lemma")
        .args(["show", "fleet", "--json", "--path"])
        .arg(temp.path())
        .assert()
        .success();
    let shown: serde_json::Value = serde_json::from_slice(&shown.get_output().stdout).unwrap();
    assert_eq!(
        shown["properties"]["courier.electric"]["x-lemma-path"],
        json!([{"uses": "courier", "spec": "bicycle"}])
    );
    assert_eq!(
        shown["x-lemma-rules"]["vehicles"]["type"],
        json!({"kind": "list", "element": {"kind": "instance"}})
    );
}

#[test]
fn mixed_request_rows_resolve_fields_before_or_after_the_tag() {
    let temp = TempDir::new().unwrap();
    write_spec(
        temp.path(),
        "fleet.lemma",
        "spec van
data days: number
rule cost: days * 95
spec bicycle
data electric: boolean
rule cost: 12 unless electric then 20
spec fleet
uses van
uses courier: bicycle
data vehicles: spec list -> options van, courier
rule total: vehicles -> sum cost
rule cheapest: vehicles -> sort cost -> first",
    );
    let output = cargo_bin_cmd!("lemma")
        .args(["evaluate", "fleet", "now=2026-03-15", "--json", "--path"])
        .arg(temp.path())
        .arg("-")
        .write_stdin(
            r#"{"vehicles":[{"days":"5","spec":"van"},{"spec":"courier","electric":true}]}"#,
        )
        .assert()
        .success();
    let body: serde_json::Value = serde_json::from_slice(&output.get_output().stdout).unwrap();
    assert_eq!(body["results"]["total"]["number"], "495", "{body}");
    assert_eq!(body["results"]["cheapest"]["row"]["instance"], "vehicles.2");
    assert_eq!(body["rows"][0]["rules"]["cost"]["result"]["number"], "20");
}
