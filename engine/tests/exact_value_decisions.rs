#![cfg(feature = "compiler")]

//! Decisions about exact values: equality, order, keys, ranges and sorting.
//! Every assertion reads values and violations, never display text.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Answer, Engine, Requirement, Value};

/// Rows whose side is `scale * sqrt area`, so equal lengths can be written in
/// different ways.
const PLOT: &str = r#"
spec plot
data label: text
data scale: number
data area: number
rule side: scale * sqrt area
rule band: side...(2 * side)
rule unresolved: side + (sqrt 3) + (sqrt 5)
"#;

fn survey(rows: &[(&str, u32, u32)], rules: &str) -> Answer {
    let mut code = format!("{PLOT}\nspec survey\nuses plot\ndata plots: plot list\n");
    for (label, scale, area) in rows {
        code.push_str(&format!(
            "  -> with label: \"{label}\", scale: {scale}, area: {area}\n"
        ));
    }
    code.push_str(rules);
    document::load_ok(code)
        .evaluate("survey", "2026", data! {})
        .expect("evaluate")
}

fn text(answer: &Answer, rule: &str) -> String {
    match answer[rule].value() {
        Some(Value::Text(label)) => label,
        _ => panic!("expected text for {rule}, got {:?}", answer[rule]),
    }
}

fn boolean(answer: &Answer, rule: &str) -> bool {
    match answer[rule].value() {
        Some(Value::Boolean(held)) => held,
        _ => panic!("expected boolean for {rule}, got {:?}", answer[rule]),
    }
}

fn assert_only_violation(answer: &Answer, rule: &str, requirement: Requirement, path: &str) {
    let outcome = &answer[rule];
    assert!(outcome.value().is_none(), "{rule}: {outcome:?}");
    let sources = outcome.violations();
    assert_eq!(sources.len(), 1, "{rule}: {sources:?}");
    assert_eq!(sources[0].requirement, requirement, "{rule}");
    assert_eq!(sources[0].path, path, "{rule}");
}

#[test]
fn equal_radicals_with_different_structures_meet_as_keys() {
    let answer = survey(
        &[("north", 1, 8), ("south", 1, 3), ("east", 3, 5)],
        r#"
data wanted: number
rule doubled_root: (plots -> key side -> find (2 * sqrt wanted)).label
rule single_root: (plots -> key side -> find (sqrt (4 * wanted))).label
rule scaled_root: (plots -> key side -> find (sqrt 45)).label
rule keyed_count: plots -> key side -> count
"#,
    );
    // No value was supplied for `wanted`, so both lookups keep the missing read.
    for rule in ["doubled_root", "single_root"] {
        assert_only_violation(&answer, rule, Requirement::Present, "wanted");
    }
    assert_eq!(text(&answer, "scaled_root"), "east");
    assert_eq!(answer["keyed_count"], 3);

    let mut code = format!("{PLOT}\nspec survey\nuses plot\ndata plots: plot list\n");
    code.push_str(
        r#"  -> with label: "north", scale: 1, area: 8
  -> with label: "south", scale: 1, area: 3
data wanted: number
rule doubled_root: (plots -> key side -> find (2 * sqrt wanted)).label
rule single_root: (plots -> key side -> find (sqrt (4 * wanted))).label
"#,
    );
    let answer = document::load_ok(code)
        .evaluate("survey", "2026", data! {"wanted": 2})
        .unwrap();
    assert_eq!(text(&answer, "doubled_root"), "north");
    assert_eq!(text(&answer, "single_root"), "north");
}

#[test]
fn equal_keys_with_different_structures_conflict_like_equal_fractions() {
    let rules = "rule keyed_count: plots -> key side -> count\n";
    // `sqrt 8` and `2 * sqrt 2` are one length. So are `sqrt 4` and `2 * sqrt 1`.
    let symbolic = survey(&[("north", 1, 8), ("south", 2, 2)], rules);
    let rational = survey(&[("north", 1, 4), ("south", 2, 1)], rules);
    for answer in [&symbolic, &rational] {
        assert_only_violation(answer, "keyed_count", Requirement::Stated, "keyed_count");
    }
    let distinct = survey(&[("north", 1, 8), ("south", 3, 2)], rules);
    assert_eq!(distinct["keyed_count"], 2);
}

#[test]
fn values_with_equal_previews_stay_distinct() {
    let preview = "2.2360679774997896964091736687";
    let engine = document::load_ok(format!(
        r#"
spec threshold
data amount: number
rule root: sqrt amount
rule same: root is {preview}
rule above: root > {preview}
rule below: root < {preview}
rule reversed_above: {preview} < root
rule reversed_same: {preview} is root
"#
    ));
    let answer = engine
        .evaluate("threshold", "2026", data! {"amount": 5})
        .unwrap();
    assert_eq!(answer["root"].decimal_preview().as_deref(), Some(preview));
    assert!(!boolean(&answer, "same"));
    assert!(!boolean(&answer, "reversed_same"));
    assert!(boolean(&answer, "above"));
    assert!(boolean(&answer, "reversed_above"));
    assert!(!boolean(&answer, "below"));

    // The rounded preview is not a key of the list and sorts before the root.
    let keyed = survey(
        &[("root", 1, 5), ("larger", 1, 6)],
        &format!(
            r#"
rule exact: (plots -> key side -> find (sqrt 5)).label
rule rounded: (plots -> key side -> find {preview}).label
rule first_above: (plots -> where side > {preview} -> first).label
rule count_equal: plots -> where side is {preview} -> count
"#
        ),
    );
    assert_eq!(text(&keyed, "exact"), "root");
    assert_only_violation(&keyed, "rounded", Requirement::Match, "rounded");
    assert_eq!(text(&keyed, "first_above"), "root");
    assert_eq!(keyed["count_equal"], 0);
}

/// Expressions over `two = 2` and `three = 3`, in ascending order.
/// Entries in one group denote the same number.
const ORDERED: [&[&str]; 7] = [
    &["1.4142135623730950488016887242"],
    &["sqrt two", "(sqrt (4 * two)) / 2", "(sqrt two) + 0"],
    &["1.4142135623730950488016887243"],
    &["sqrt three"],
    &["sqrt (4 * two)", "2 * sqrt two", "(sqrt two) + (sqrt two)"],
    &["three", "(sqrt three) * (sqrt three)"],
    &["(sqrt two) + (sqrt three)", "(sqrt three) + (sqrt two)"],
];

fn ordered_expressions() -> Vec<(usize, &'static str)> {
    ORDERED
        .iter()
        .enumerate()
        .flat_map(|(group, entries)| entries.iter().map(move |entry| (group, *entry)))
        .collect()
}

#[test]
fn comparisons_agree_with_real_order_in_both_directions() {
    let values = ordered_expressions();
    let mut code = String::from("spec order\ndata two: number\ndata three: number\n");
    for (i, (_, expression)) in values.iter().enumerate() {
        code.push_str(&format!("rule v{i}: {expression}\n"));
    }
    for i in 0..values.len() {
        for j in 0..values.len() {
            code.push_str(&format!("rule lt_{i}_{j}: v{i} < v{j}\n"));
            code.push_str(&format!("rule le_{i}_{j}: v{i} <= v{j}\n"));
            code.push_str(&format!("rule gt_{i}_{j}: v{i} > v{j}\n"));
            code.push_str(&format!("rule ge_{i}_{j}: v{i} >= v{j}\n"));
            code.push_str(&format!("rule is_{i}_{j}: v{i} is v{j}\n"));
        }
    }
    let answer = document::load_ok(code)
        .evaluate("order", "2026", data! {"two": 2, "three": 3})
        .unwrap();
    let held = |op: &str, i: usize, j: usize| boolean(&answer, &format!("{op}_{i}_{j}"));
    for (i, (left, a)) in values.iter().enumerate() {
        for (j, (right, b)) in values.iter().enumerate() {
            let context = format!("{a} against {b}");
            assert_eq!(held("lt", i, j), left < right, "{context}");
            assert_eq!(held("le", i, j), left <= right, "{context}");
            assert_eq!(held("gt", i, j), left > right, "{context}");
            assert_eq!(held("ge", i, j), left >= right, "{context}");
            assert_eq!(held("is", i, j), left == right, "{context}");
            // Symmetry of the returned decisions, independent of the expected order.
            assert_eq!(held("lt", i, j), held("gt", j, i), "{context}");
            assert_eq!(held("le", i, j), held("ge", j, i), "{context}");
            assert_eq!(held("is", i, j), held("is", j, i), "{context}");
            assert_eq!(
                [held("lt", i, j), held("is", i, j), held("gt", i, j)]
                    .iter()
                    .filter(|&&decided| decided)
                    .count(),
                1,
                "{context}"
            );
        }
    }
    for i in 0..values.len() {
        for j in 0..values.len() {
            for k in 0..values.len() {
                if held("le", i, j) && held("le", j, k) {
                    assert!(held("le", i, k), "transitivity at {i}, {j}, {k}");
                }
                if held("lt", i, j) && held("le", j, k) {
                    assert!(held("lt", i, k), "strict transitivity at {i}, {j}, {k}");
                }
                if held("is", i, j) && held("is", j, k) {
                    assert!(held("is", i, k), "equality at {i}, {j}, {k}");
                }
            }
        }
    }
}

#[test]
fn sorting_is_stable_for_equal_values_with_different_structures() {
    let rows = [
        ("eight", 1, 8),
        ("doubled", 2, 2),
        ("small", 1, 2),
        ("halved", 4, 2),
        ("large", 1, 32),
    ];
    let mut rules = String::from(
        "rule ascending: plots -> sort side asc\nrule descending: plots -> sort side desc\n",
    );
    for position in 1..=rows.len() {
        rules.push_str(&format!(
            "rule up{position}: (ascending -> find {position}).label\n\
             rule down{position}: (descending -> find {position}).label\n"
        ));
    }
    rules.push_str(
        "rule least: (plots -> sort side asc -> first).label\n\
         rule greatest: (plots -> sort side desc -> top 1 -> first).label\n\
         rule minimum_is_root: (plots -> min side) is (sqrt 2)\n\
         rule maximum_is_root: (plots -> max side) is (4 * sqrt 2)\n",
    );
    let answer = survey(&rows, &rules);
    let order = |prefix: &str| {
        (1..=rows.len())
            .map(|position| text(&answer, &format!("{prefix}{position}")))
            .collect::<Vec<_>>()
    };
    // `sqrt 8` and `2 * sqrt 2` tie, as do `4 * sqrt 2` and `sqrt 32`.
    // Ties keep source order in both directions.
    assert_eq!(
        order("up"),
        ["small", "eight", "doubled", "halved", "large"]
    );
    assert_eq!(
        order("down"),
        ["halved", "large", "eight", "doubled", "small"]
    );
    assert_eq!(text(&answer, "least"), "small");
    assert_eq!(text(&answer, "greatest"), "halved");
    assert!(boolean(&answer, "minimum_is_root"));
    assert!(boolean(&answer, "maximum_is_root"));
}

#[test]
fn range_keys_with_exact_endpoints_meet_at_exact_ties_and_miss_outside() {
    // Bands `sqrt 2...2 * sqrt 2` and `sqrt 8...2 * sqrt 8` touch at one exact point.
    let answer = survey(
        &[("inner", 1, 2), ("outer", 1, 8)],
        r#"
rule band_count: plots -> key band -> count
rule at_lower: (plots -> key band -> find (sqrt 2)).label
rule inside: (plots -> key band -> find 2).label
rule at_shared_edge: (plots -> key band -> find (2 * sqrt 2)).label
rule shared_edge_other_form: (plots -> key band -> find (sqrt 8)).label
rule below: (plots -> key band -> find 1.4142135623730950488016887242).label
rule at_upper: (plots -> key band -> find (4 * sqrt 2)).label
"#,
    );
    assert_eq!(answer["band_count"], 2);
    assert_eq!(text(&answer, "at_lower"), "inner");
    assert_eq!(text(&answer, "inside"), "inner");
    assert_eq!(text(&answer, "at_shared_edge"), "outer");
    assert_eq!(text(&answer, "shared_edge_other_form"), "outer");
    for rule in ["below", "at_upper"] {
        assert_only_violation(&answer, rule, Requirement::Match, rule);
    }
}

#[test]
fn overlapping_range_keys_with_exact_endpoints_conflict() {
    let rules = "rule band_count: plots -> key band -> count\n";
    // `sqrt 3` lies strictly inside `sqrt 2...2 * sqrt 2`.
    let symbolic = survey(&[("first_band", 1, 2), ("second_band", 1, 3)], rules);
    // The same overlap between rational bands `1...2` and `1.5...3` is the reference.
    let rational = document::load_ok(
        r#"
spec plot
data label: text
data side: number
rule band: side...(2 * side)
spec survey
uses plot
data plots: plot list
  -> with label: "first_band", side: 1
  -> with label: "second_band", side: 1.5
rule band_count: plots -> key band -> count
"#,
    )
    .evaluate("survey", "2026", data! {})
    .unwrap();
    let conflict = |answer: &Answer| {
        let outcome = &answer["band_count"];
        assert!(outcome.value().is_none(), "{outcome:?}");
        outcome
            .violations()
            .into_iter()
            .map(|source| (source.requirement, source.path))
            .collect::<Vec<_>>()
    };
    let expected = conflict(&rational);
    assert_eq!(expected.len(), 1);
    assert_eq!(conflict(&symbolic), expected);
}

#[test]
fn ranges_order_exact_endpoints_and_test_membership_exactly() {
    let answer = document::load_ok(
        r#"
spec bounds
data amount: number
rule root: sqrt amount
rule doubled: 2 * root
rule other_form: sqrt (4 * amount)
rule band: root...doubled
rule reversed: doubled...root
rule same_lower: (lower band) is (lower reversed)
rule same_upper: (upper band) is (upper reversed)
rule lower_is_root: (lower reversed) is root
rule upper_is_other_form: (upper reversed) is other_form
rule at_lower: root in band
rule at_upper: other_form in band
rule preview_below: 2.2360679774997896964091736687 in band
rule preview_inside: 2.2360679774997896964091736688 in band
"#,
    )
    .evaluate("bounds", "2026", data! {"amount": 5})
    .unwrap();
    for rule in [
        "same_lower",
        "same_upper",
        "lower_is_root",
        "upper_is_other_form",
        "at_lower",
        "preview_inside",
    ] {
        assert!(boolean(&answer, rule), "{rule}");
    }
    // The upper endpoint is excluded. The rounded preview lies below the root.
    for rule in ["at_upper", "preview_below"] {
        assert!(!boolean(&answer, rule), "{rule}");
    }
}

#[test]
fn undecided_values_reach_every_consumer_as_the_precision_violation() {
    // The first row needs three independent roots, which no exact form holds.
    // The second row is `2 * sqrt 3 + sqrt 5` and has a value.
    let rows = [("three_roots", 1, 2), ("two_roots", 1, 3)];
    let source = "plots.1.unresolved";
    for (rule, consumer) in [
        ("sorted", "plots -> sort unresolved asc"),
        ("least", "plots -> min unresolved"),
        ("greatest", "plots -> max unresolved"),
        ("keyed", "plots -> key unresolved -> count"),
        ("found", "(plots -> key unresolved -> find 1).label"),
        ("filtered", "plots -> where unresolved > 1 -> count"),
        ("every", "plots -> all unresolved > 1"),
        ("compared", "(plots -> first).unresolved > 1"),
        ("equal", "(plots -> first).unresolved is 1"),
        ("ranged", "(plots -> first).unresolved...10"),
        ("member", "3 in ((plots -> first).unresolved...10)"),
        ("summed", "plots -> sum unresolved"),
    ] {
        let answer = survey(&rows, &format!("rule {rule}: {consumer}\n"));
        assert_only_violation(&answer, rule, Requirement::PrecisionEnough, source);
    }
    // The decided row alone has its value and its order.
    let decided = survey(
        &rows,
        "rule value_exists: (plots -> last).unresolved > 5\nrule below: (plots -> last).unresolved < 6\n",
    );
    assert!(boolean(&decided, "value_exists"));
    assert!(boolean(&decided, "below"));
}

#[test]
fn undecided_constant_is_rejected_when_planning() {
    let mut engine = Engine::new();
    let error = document::plan_all(
        &mut engine,
        "spec constants\nrule unresolved: (sqrt 2) + (sqrt 3) + (sqrt 5)\nrule above: unresolved > 5\n",
    )
    .expect_err("three independent roots have no exact form");
    let lemma_engine::Error::Source { message, .. } = error else {
        panic!("expected a located planning error, got {error:?}")
    };
    assert_eq!(message, "constant expression requires more precision");
}
