#![cfg(feature = "compiler")]

//! Decisions about exact values: equality, order, keys, ranges and sorting.
//! Every assertion reads values and violations, never display text.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Answer, Requirement, Value};

/// Rows whose side is `scale * area / 3`, so equal lengths can be written in
/// different ways.
const PLOT: &str = r#"
spec plot
data label: text
data scale: number
data area: number
rule side: scale * area / 3
rule band: side...(2 * side)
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
        .evaluate("survey", "2026", "2026", data! {})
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
fn equal_fractions_with_different_structures_meet_as_keys() {
    let answer = survey(
        &[("north", 1, 8), ("south", 1, 5), ("east", 3, 7)],
        r#"
data wanted: number
rule doubled: (plots -> key side -> find (2 * (wanted / 3))).label
rule single: (plots -> key side -> find (4 * wanted / 6)).label
rule scaled: (plots -> key side -> find (42 / 6)).label
rule keyed_count: plots -> key side -> count
"#,
    );
    // No value was supplied for `wanted`, so both lookups keep the missing read.
    for rule in ["doubled", "single"] {
        assert_only_violation(&answer, rule, Requirement::Present, "wanted");
    }
    assert_eq!(text(&answer, "scaled"), "east");
    assert_eq!(answer["keyed_count"], 3);

    let mut code = format!("{PLOT}\nspec survey\nuses plot\ndata plots: plot list\n");
    code.push_str(
        r#"  -> with label: "north", scale: 1, area: 8
  -> with label: "south", scale: 1, area: 5
data wanted: number
rule doubled: (plots -> key side -> find (2 * (wanted / 3))).label
rule single: (plots -> key side -> find (4 * wanted / 6)).label
"#,
    );
    let answer = document::load_ok(code)
        .evaluate("survey", "2026", "2026", data! {"wanted": 4})
        .unwrap();
    assert_eq!(text(&answer, "doubled"), "north");
    assert_eq!(text(&answer, "single"), "north");
}

#[test]
fn equal_keys_with_different_structures_conflict_like_equal_integers() {
    let rules = "rule keyed_count: plots -> key side -> count\n";
    // `1 * 8 / 3` and `2 * 4 / 3` are one length. So are `1 * 6 / 3` and `2 * 3 / 3`.
    let fractions = survey(&[("north", 1, 8), ("south", 2, 4)], rules);
    let integers = survey(&[("north", 1, 6), ("south", 2, 3)], rules);
    for answer in [&fractions, &integers] {
        assert_only_violation(answer, "keyed_count", Requirement::Stated, "keyed_count");
    }
    let distinct = survey(&[("north", 1, 8), ("south", 3, 2)], rules);
    assert_eq!(distinct["keyed_count"], 2);
}

#[test]
fn a_fraction_stays_distinct_from_its_decimal() {
    let decimal = "1.3333333333333333333333333333";
    let engine = document::load_ok(format!(
        r#"
spec threshold
data amount: number
rule share: amount / 3
rule same: share is {decimal}
rule above: share > {decimal}
rule below: share < {decimal}
rule reversed_above: {decimal} < share
rule reversed_same: {decimal} is share
"#
    ));
    let answer = engine
        .evaluate("threshold", "2026", "2026", data! {"amount": 4})
        .unwrap();
    assert!(!boolean(&answer, "same"));
    assert!(!boolean(&answer, "reversed_same"));
    assert!(boolean(&answer, "above"));
    assert!(boolean(&answer, "reversed_above"));
    assert!(!boolean(&answer, "below"));

    // The decimal is not a key of the list and sorts before the fraction.
    let keyed = survey(
        &[("share", 1, 4), ("larger", 1, 5)],
        &format!(
            r#"
rule exact: (plots -> key side -> find (4 / 3)).label
rule rounded: (plots -> key side -> find {decimal}).label
rule first_above: (plots -> where side > {decimal} -> first).label
rule count_equal: plots -> where side is {decimal} -> count
"#
        ),
    );
    assert_eq!(text(&keyed, "exact"), "share");
    assert_only_violation(&keyed, "rounded", Requirement::Match, "rounded");
    assert_eq!(text(&keyed, "first_above"), "share");
    assert_eq!(keyed["count_equal"], 0);
}

/// Expressions over `two = 2` and `three = 3`, in ascending order.
/// Entries in one group denote the same number.
const ORDERED: [&[&str]; 7] = [
    &["0.6666666666666666666666666666"],
    &["two / three", "(4 * two) / 12", "(two / three) + 0"],
    &["0.6666666666666666666666666667"],
    &["three / two"],
    &[
        "(two / three) + (three / two)",
        "(three / two) + (two / three)",
    ],
    &[
        "(4 * two) / three",
        "4 * (two / three)",
        "(4 / three) + (4 / three)",
    ],
    &["three", "(three / 7) * 7"],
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
        .evaluate("order", "2026", "2026", data! {"two": 2, "three": 3})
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
        ("doubled", 2, 4),
        ("small", 1, 4),
        ("fourfold", 4, 4),
        ("large", 1, 16),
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
         rule minimum_is_small: (plots -> min side) is (4 / 3)\n\
         rule maximum_is_large: (plots -> max side) is (16 / 3)\n",
    );
    let answer = survey(&rows, &rules);
    let order = |prefix: &str| {
        (1..=rows.len())
            .map(|position| text(&answer, &format!("{prefix}{position}")))
            .collect::<Vec<_>>()
    };
    // `1 * 8 / 3` and `2 * 4 / 3` tie, as do `4 * 4 / 3` and `1 * 16 / 3`.
    // Ties keep source order in both directions.
    assert_eq!(
        order("up"),
        ["small", "eight", "doubled", "fourfold", "large"]
    );
    assert_eq!(
        order("down"),
        ["fourfold", "large", "eight", "doubled", "small"]
    );
    assert_eq!(text(&answer, "least"), "small");
    assert_eq!(text(&answer, "greatest"), "fourfold");
    assert!(boolean(&answer, "minimum_is_small"));
    assert!(boolean(&answer, "maximum_is_large"));
}

#[test]
fn range_keys_with_exact_endpoints_meet_at_exact_ties_and_miss_outside() {
    // Bands `4 / 3...8 / 3` and `8 / 3...16 / 3` touch at one exact point.
    let answer = survey(
        &[("inner", 1, 4), ("outer", 1, 8)],
        r#"
rule band_count: plots -> key band -> count
rule at_lower: (plots -> key band -> find (4 / 3)).label
rule inside: (plots -> key band -> find 2).label
rule at_shared_edge: (plots -> key band -> find (2 * (4 / 3))).label
rule shared_edge_other_form: (plots -> key band -> find (8 / 3)).label
rule below: (plots -> key band -> find 1.3333333333333333333333333333).label
rule at_upper: (plots -> key band -> find (16 / 3)).label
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
    // `5 / 3` lies strictly inside `4 / 3...8 / 3`.
    let fractions = survey(&[("first_band", 1, 4), ("second_band", 1, 5)], rules);
    // The same overlap between decimal bands `1...2` and `1.5...3` is the reference.
    let decimals = document::load_ok(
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
    .evaluate("survey", "2026", "2026", data! {})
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
    let expected = conflict(&decimals);
    assert_eq!(expected.len(), 1);
    assert_eq!(conflict(&fractions), expected);
}

#[test]
fn ranges_order_exact_endpoints_and_test_membership_exactly() {
    let answer = document::load_ok(
        r#"
spec bounds
data amount: number
rule share: amount / 3
rule doubled: 2 * share
rule other_form: 4 * amount / 6
rule band: share...doubled
rule reversed: doubled...share
rule same_lower: (lower band) is (lower reversed)
rule same_upper: (upper band) is (upper reversed)
rule lower_is_share: (lower reversed) is share
rule upper_is_other_form: (upper reversed) is other_form
rule at_lower: share in band
rule at_upper: other_form in band
rule decimal_below: 1.3333333333333333333333333333 in band
rule decimal_inside: 1.3333333333333333333333333334 in band
"#,
    )
    .evaluate("bounds", "2026", "2026", data! {"amount": 4})
    .unwrap();
    for rule in [
        "same_lower",
        "same_upper",
        "lower_is_share",
        "upper_is_other_form",
        "at_lower",
        "decimal_inside",
    ] {
        assert!(boolean(&answer, rule), "{rule}");
    }
    // The upper endpoint is excluded. The decimal lies below the fraction.
    for rule in ["at_upper", "decimal_below"] {
        assert!(!boolean(&answer, rule), "{rule}");
    }
}
