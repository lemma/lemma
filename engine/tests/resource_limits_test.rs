#![cfg(feature = "compiler")]

use lemma_engine::{Data, Engine, Error};
#[path = "support/document.rs"]
pub mod document;

use lemma_engine::{
    parsing::{parse, source::SourceType},
    ParseError, ResourceLimits,
};

fn limit_error(
    code: &str,
    limits: ResourceLimits,
    expected: &str,
) -> Option<lemma_engine::parsing::Source> {
    let path = SourceType::Path(std::sync::Arc::new("test.lemma".into()));
    match parse(code, path, &limits) {
        Err(ParseError::ResourceLimitExceeded {
            limit_name,
            details,
            ..
        }) => {
            assert_eq!(limit_name, expected);
            details.source
        }
        Err(other) => panic!("expected {expected}, got {other}"),
        Ok(_) => panic!("expected {expected}"),
    }
}

#[test]
fn test_source_size_limit() {
    let limits = ResourceLimits {
        max_source_size_bytes: 100,
        ..ResourceLimits::representation()
    };

    // Create a file larger than 100 bytes
    let large_code = "spec test\ndata x: 1\n".repeat(10); // ~200 bytes

    limit_error(&large_code, limits, "max_source_size_bytes");
}

#[test]
fn expression_exceeding_max_depth_is_rejected() {
    let limits = ResourceLimits {
        max_expression_depth: 5,
        ..ResourceLimits::representation()
    };
    // 5 nested parens = depth 6 (1 for rule expr + 5 for parens)
    let code = "spec test\ndata x: 1\nrule r: (((((1 + 1) + 1) + 1) + 1) + 1) + 1";
    limit_error(code, limits, "max_expression_depth");
}

#[test]
fn expression_depth_error_has_source_location() {
    let limits = ResourceLimits {
        max_expression_depth: 3,
        ..ResourceLimits::representation()
    };
    let code = "spec test\ndata x: 1\nrule r: (((1 + 1) + 1) + 1) + 1";
    let source = limit_error(code, limits, "max_expression_depth").expect("source location");
    assert_eq!(source.source_type.to_string(), "test.lemma");
    assert!(source.span.line > 0, "source line should be set");
}

// --- Expression count limits ---

#[test]
fn expression_count_exceeding_limit_is_rejected() {
    let limits = ResourceLimits {
        max_expression_count: 3,
        ..ResourceLimits::representation()
    };
    // a + b + c + d → 7 nodes (4 refs + 3 arithmetic), exceeds 3
    let code = "spec test\ndata a: 1\ndata b: 2\ndata c: 3\ndata d: 4\nrule r: a + b + c + d";
    limit_error(code, limits, "max_expression_count");
}

#[test]
fn expression_count_catches_deep_sqrt_without_depth_guard() {
    let limits = ResourceLimits {
        max_expression_count: 20,
        max_expression_depth: 1000, // intentionally high — rely on count
        ..ResourceLimits::representation()
    };
    let mut expr = String::from("1");
    for _ in 0..50 {
        expr = format!("sqrt {}", expr);
    }
    let code = format!("spec test\ndata x: 1\nrule r: {}", expr);
    limit_error(&code, limits, "max_expression_count");
}

#[test]
fn expression_count_error_has_source_location() {
    let limits = ResourceLimits {
        max_expression_count: 2,
        ..ResourceLimits::representation()
    };
    let code = "spec test\ndata x: 1\nrule r: x + 1 + 2";
    let source = limit_error(code, limits, "max_expression_count").expect("source location");
    assert_eq!(source.source_type.to_string(), "test.lemma");
}

#[test]
fn text_inputs_preserve_utf8_bytes() {
    let mut engine = Engine::new();
    engine
        .load("spec test\ndata name: text\nrule result: name")
        .unwrap();
    let plan = engine.plan("test").unwrap();
    for exact in ["a".repeat(100), "é".repeat(26), "é".repeat(25)] {
        let response = plan
            .evaluate("2026", "2026", lemma_engine::data! {"name":exact.clone()})
            .unwrap();
        assert!(
            matches!(response["result"].value(),Some(lemma_engine::Value::Text(text)) if text==exact)
        );
    }
}

fn compile_with_resources(
    code: &str,
    name: &str,
    limits: &ResourceLimits,
) -> Result<lemma_engine::runtime::ExecutionPlan, Error> {
    lemma_engine::compile_plan(
        "source-1.lemma",
        code,
        lemma_engine::Selection {
            book: None,
            name,
            instant: 0,
        },
        limits,
    )
}

fn planning_limit(code: &str, name: &str, limits: ResourceLimits, message: &str) {
    let Some(error) = compile_with_resources(code, name, &limits).err() else {
        panic!("expected a planning limit")
    };
    let Error::Source(issue) = error else {
        panic!("{error:?}")
    };
    let at = issue.source.unwrap();
    let actual = issue.message;
    assert_eq!(actual, message);
    assert_eq!(at.file, "source-1.lemma");
    assert!(at.start < at.end && at.end <= code.len());
}

#[test]
fn non_sharing_wide_unless_hits_normalized_node_budget() {
    let arm_count = 40;
    let mut code = String::from("spec blowup\n");
    for i in 0..arm_count {
        code.push_str(&format!("data d{i}: boolean\n"));
    }
    code.push_str("rule r: 0\n");
    for i in 0..arm_count {
        code.push_str(&format!("  unless d{i} then {i}\n"));
    }

    let limits = ResourceLimits {
        max_normalized_expression_nodes: 50,
        max_expression_count: 100_000,
        max_expression_depth: 1_000,
        ..ResourceLimits::representation()
    };
    planning_limit(
        &code,
        "blowup",
        limits,
        "expanded source mapping exceeds the expression limit",
    );
}
// --- Spec dependency depth / DAG size limits ---

/// `spec s0` uses `s1`, which uses `s2`, ... down to `s{levels-1}` (a leaf).
fn spec_chain(levels: usize) -> String {
    let mut code = String::new();
    for i in 0..levels {
        code.push_str(&format!("spec s{i}\n"));
        if i + 1 < levels {
            code.push_str(&format!("uses dep: s{}\n", i + 1));
            code.push_str(&format!("rule r{i}: dep.r{}\n\n", i + 1));
        } else {
            code.push_str(&format!("rule r{i}: 1\n"));
        }
    }
    code
}
#[test]
fn spec_chain_exceeding_dependency_depth_is_rejected() {
    let limits = ResourceLimits {
        max_spec_dependency_depth: 3,
        ..ResourceLimits::representation()
    };
    planning_limit(
        &spec_chain(6),
        "s0",
        limits,
        "spec dependency depth exceeds the configured limit",
    );
}

#[test]
fn spec_chain_within_dependency_depth_loads() {
    let limits = ResourceLimits {
        max_spec_dependency_depth: 3,
        ..ResourceLimits::representation()
    };
    compile_with_resources(&spec_chain(4), "s0", &limits)
        .expect("chain of 4 has depth 3, within the limit");
}

#[test]
fn spec_chain_within_default_depth_loads() {
    let mut engine = Engine::new();
    document::plan_all(&mut engine, &spec_chain(6))
        .expect("chain of 6 loads under the default depth limit");
}

#[test]
fn dag_exceeding_max_specs_is_rejected() {
    let limits = ResourceLimits {
        max_dag_specs: 3,
        ..ResourceLimits::representation()
    };
    // Root imports 4 leaves: DAG holds 5 specs, over the limit of 3.
    let code = r#"
spec leaf_a
rule r: 1

spec leaf_b
rule r: 1

spec leaf_c
rule r: 1

spec leaf_d
rule r: 1

spec root
uses a: leaf_a
uses b: leaf_b
uses c: leaf_c
uses d: leaf_d
rule total: a.r + b.r + c.r + d.r
"#;
    planning_limit(
        code,
        "root",
        limits,
        "expanded calculation exceeds configured size limits",
    );
}

/// A name has at most 256 characters, whatever it names.
#[test]
fn every_name_accepts_256_characters_and_rejects_257() {
    for (kind, limit_name) in [
        ("book", "max_book_name_length"),
        ("spec", "max_spec_name_length"),
        ("data", "max_data_name_length"),
        ("rule", "max_rule_name_length"),
        ("unit", "max_unit_name_length"),
        ("uses", "max_data_name_length"),
    ] {
        let code = |length: usize| {
            let name = "a".repeat(length);
            match kind {
                "book" => format!("book {name}\nspec test\ndata x: 1"),
                "spec" => format!("spec {name}\ndata x: 1"),
                "data" => format!("spec test\ndata {name}: 1"),
                "rule" => format!("spec test\nrule {name}: 1"),
                "unit" => format!("spec test\ndata x: measure\n  -> unit {name}: 1"),
                "uses" => format!("spec other\ndata v: 1\n\nspec test\nuses {name}: other"),
                _ => unreachable!("BUG: a kind of the table"),
            }
        };
        let limits = ResourceLimits::representation();
        let path = || SourceType::Path(std::sync::Arc::new("test.lemma".into()));
        if let Err(error) = parse(&code(256), path(), &limits) {
            panic!("{kind}: {error}");
        }
        limit_error(&code(257), limits, limit_name);
    }
}

#[test]
fn spec_name_exceeding_max_length_is_rejected() {
    let name = "a".repeat(256 + 1);
    let code = format!("spec {name}\ndata x: 1");
    limit_error(
        &code,
        ResourceLimits::representation(),
        "max_spec_name_length",
    );
}

#[test]
fn data_name_exceeding_max_length_is_rejected() {
    let name = "a".repeat(256 + 1);
    let code = format!("spec test\ndata {name}: 1");
    limit_error(
        &code,
        ResourceLimits::representation(),
        "max_data_name_length",
    );
}

#[test]
fn data_binding_name_exceeding_max_length_is_rejected() {
    let name = "a".repeat(256 + 1);
    let code = format!("spec test\ndata other.{name}: 1");
    limit_error(
        &code,
        ResourceLimits::representation(),
        "max_data_name_length",
    );
}

#[test]
fn rule_name_exceeding_max_length_is_rejected() {
    let name = "a".repeat(256 + 1);
    let code = format!("spec test\nrule {name}: 1");
    limit_error(
        &code,
        ResourceLimits::representation(),
        "max_rule_name_length",
    );
}

#[test]
fn data_type_name_exceeding_max_length_is_rejected() {
    let name = "a".repeat(256 + 1);
    let code = format!("spec test\ndata {name}: number\ndata x: 1");
    limit_error(
        &code,
        ResourceLimits::representation(),
        "max_data_name_length",
    );
}

#[test]
fn data_import_name_exceeding_max_length_is_rejected() {
    let name = "a".repeat(256 + 1);
    let code =
        format!("spec other\ndata v: number\n\nspec test\nuses {name}: other\ndata x: number");
    limit_error(
        &code,
        ResourceLimits::representation(),
        "max_data_name_length",
    );
}

// 10k rules in one spec load and evaluate under the scaled expression budget.
#[test]
fn wide_spec_10k_rules_loads_and_evaluates() {
    use std::fmt::Write;

    fn build_wide_spec(spec_name: &str, num_rules: usize) -> String {
        let mut code = String::with_capacity(num_rules * 60);
        write!(code, "spec {spec_name}\ndata x: 1\n").unwrap();
        for i in 0..num_rules {
            writeln!(code, "rule r_{i}: x + x + x + x + x + x + x + x + x + x").unwrap();
        }
        code
    }

    let num_rules = 10000;
    let code = build_wide_spec("test", num_rules);
    let mut engine = Engine::new();

    engine
        .load(&code)
        .unwrap_or_else(|errs| panic!("{num_rules} rules failed: {:?}", errs));

    let resp = engine
        .evaluate("test", "2026", "2026", Data::new())
        .unwrap();
    assert_eq!(resp.iter().len(), num_rules + 1);
    for i in 0..num_rules {
        assert_eq!(resp[format!("r_{i}").as_str()], 10);
    }
    let last = resp
        .get(&format!("r_{}", num_rules - 1))
        .expect("last rule result")
        .format()
        .expect("value")
        .to_string();
    assert_eq!(last, "10");
}

// Deep rule dependency chains (linear + binary tree) evaluate to their closed-form values.
#[test]
fn deep_chains_evaluate_to_closed_form_values() {
    use std::fmt::Write;

    fn build_linear_chain(num_rules: usize) -> String {
        let mut code = String::with_capacity(num_rules * 30);
        write!(code, "spec chain\ndata x: 1\nrule r_0: x\n").unwrap();
        for i in 1..num_rules {
            writeln!(code, "rule r_{i}: r_{} + 1", i - 1).unwrap();
        }
        code
    }

    fn build_binary_tree(depth: u32) -> String {
        let leaves = 1_usize << depth;
        let total_rules = (1 << (depth + 1)) - 1;
        let mut code = String::with_capacity(total_rules * 45);
        write!(code, "spec tree\ndata x: 1\n").unwrap();
        for i in 0..leaves {
            writeln!(code, "rule r_0_{i}: x").unwrap();
        }
        for level in 1..=depth {
            let level_size = 1 << (depth - level);
            for j in 0..level_size {
                let left = 2 * j;
                let right = 2 * j + 1;
                writeln!(
                    code,
                    "rule r_{level}_{j}: r_{}_{left} + r_{}_{right}",
                    level - 1,
                    level - 1
                )
                .unwrap();
            }
        }
        code
    }

    for num_rules in [50, 100, 200] {
        let code = build_linear_chain(num_rules);
        let mut engine = Engine::new();

        engine
            .load(("chain.lemma", code.as_str()))
            .unwrap_or_else(|errs| panic!("linear {num_rules} rules failed: {:?}", errs));

        let resp = engine
            .evaluate("chain", "2026", "2026", Data::new())
            .unwrap();
        let last = resp
            .get(&format!("r_{}", num_rules - 1))
            .expect("last chain rule result")
            .format()
            .expect("value")
            .to_string();
        assert_eq!(last, num_rules.to_string());
    }

    for depth in [4, 6, 8] {
        let total_rules = (1 << (depth + 1)) - 1;
        let code = build_binary_tree(depth);
        let mut engine = Engine::new();

        engine
            .load(("tree.lemma", code.as_str()))
            .unwrap_or_else(|errs| panic!("tree depth {depth} failed: {:?}", errs));

        let resp = engine
            .evaluate("tree", "2026", "2026", Data::new())
            .unwrap();
        assert_eq!(resp.iter().len() - 1, total_rules);
        let root = resp
            .get(&format!("r_{depth}_0"))
            .expect("tree root result")
            .format()
            .expect("value")
            .to_string();
        assert_eq!(root, (1_usize << depth).to_string());
    }
}

// Long linear rule chain loads under default limits: embeds are leaves, so no depth limit applies.
#[test]
fn linear_chain_loads_without_normal_form_depth_limit() {
    let mut code = String::from("spec chain\ndata x0: number\nrule r1: x0 + 1\n");
    for i in 2..=100 {
        code.push_str(&format!("rule r{i}: r{} + 1\n", i - 1));
    }
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, &code).expect("100-rule chain must load");
}

// Long linear rule chain stays under `max_normalized_expression_nodes` because embeds are one cell.
#[test]
fn linear_chain_loads_under_tight_normalized_node_budget() {
    let mut code = String::from("spec chain\ndata x0: number\nrule r1: x0 + 1\n");
    for i in 2..=100 {
        code.push_str(&format!("rule r{i}: r{} + 1\n", i - 1));
    }
    let limits = ResourceLimits {
        max_normalized_expression_nodes: 3,
        ..ResourceLimits::representation()
    };
    compile_with_resources(&code, "chain", &limits)
        .expect("100-rule chain must load when embeds count as one cell");
}

// Nested math in one rule body loads without a normal-form depth limit; nesting is bounded only by `max_expression_depth`.
#[test]
fn nested_math_loads_without_normal_form_depth_limit() {
    let limits = ResourceLimits {
        max_expression_depth: 20,
        ..ResourceLimits::representation()
    };
    let code = "spec deep\ndata x: number\nrule r: sqrt (sqrt (sqrt (sqrt x)))";
    compile_with_resources(code, "deep", &limits).expect("four nested sqrt must load");
}
