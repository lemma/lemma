use crate::compiler::error::Error;
use crate::compiler::limits::ResourceLimits;

pub mod arena;
pub mod ast;
pub mod lexer;
pub mod parser;
pub mod source;

pub use crate::compiler::literals::Value as ParsedValue;
pub use ast::*;
pub use parser::{parse_repository_qualifier_str, ParseResult};
pub use source::Source;

pub fn parse(
    content: &str,
    source_type: source::SourceType,
    limits: &ResourceLimits,
) -> Result<ParseResult, Error> {
    parser::parse(content, source_type, limits)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::{
        parse, ArithmeticComputation, CommandArg, Constraint, DataValue, Expression,
        ExpressionKind, LemmaSpec, MathematicalComputation, RangeBound, Reference, RoundingMode,
        TypeConstraintCommand, UnitArg, UnitFactor,
    };
    use crate::compiler::error::Error;
    use crate::compiler::formatting::format_parse_result;
    use crate::compiler::parsing::arena::ExprRef;
    use crate::compiler::ResourceLimits;

    /// `first op operand` for a one-step arithmetic chain.
    fn binary_arithmetic(
        node: ExprRef<'_, ExpressionKind>,
    ) -> Option<(
        ExprRef<'_, ExpressionKind>,
        ArithmeticComputation,
        ExprRef<'_, ExpressionKind>,
    )> {
        match node.kind() {
            ExpressionKind::Arithmetic { first, steps } if steps.len() == 1 => Some((
                node.child(*first),
                steps[0].op.clone(),
                node.child(steps[0].operand),
            )),
            _ => None,
        }
    }

    #[test]
    fn parse_empty_input_returns_no_specs() {
        let result = parse(
            "",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result.len(), 0);
    }

    #[test]
    fn parse_workspace_file_yields_expected_spec_datas_and_rules() {
        let input = r#"spec person
data name: "John Doe"
rule adult: true"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result.len(), 1);
        assert_eq!(result[0].name, "person");
        assert_eq!(result[0].data.len(), 1);
        assert_eq!(result[0].rules.len(), 1);
        assert_eq!(result[0].rules[0].name, "adult");
    }

    #[test]
    fn mixing_data_and_rules_is_collected_into_spec() {
        let input = r#"spec test
data name: "John"
rule is_adult: age >= 18
data age: 25
rule can_drink: age >= 21
data status: "active"
rule is_eligible: is_adult and status is "active""#;

        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result.len(), 1);
        assert_eq!(result[0].data.len(), 3);
        assert_eq!(result[0].rules.len(), 3);
    }

    #[test]
    fn parse_simple_spec_collects_data() {
        let input = r#"spec person
data name: "John"
data age: 25"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result.len(), 1);
        assert_eq!(result[0].name, "person");
        assert_eq!(result[0].data.len(), 2);
    }

    #[test]
    fn parse_dotted_spec_name_is_rejected() {
        let input = r#"spec contracts.employment.jack
data name: "Jack""#;
        let error = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .expect_err("a spec name has no '.'");
        assert!(
            error
                .to_string()
                .contains("'.' is not allowed in spec names: 'contracts.employment.jack'"),
            "got: {error}"
        );
    }

    #[test]
    fn parse_dotted_repository_name_is_rejected() {
        for (input, name) in [
            ("repo bieb.nl\n\nspec rates\ndata x: 1", "bieb.nl"),
            (
                "repo @bieb.nl/rekenen\n\nspec rates\ndata x: 1",
                "@bieb.nl/rekenen",
            ),
            (
                "spec factuur\nuses omrekening: @bieb.nl/rekenen omrekening",
                "@bieb.nl/rekenen",
            ),
        ] {
            let error = parse(
                input,
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            )
            .expect_err("a repository name has no '.'");
            assert!(
                error
                    .to_string()
                    .contains(&format!("'.' is not allowed in repository names: '{name}'")),
                "{input}: {error}"
            );
        }
    }

    #[test]
    fn parse_dotted_uses_target_is_rejected() {
        let input = "spec order
uses brackets: nl.tax.brackets";
        let error = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .expect_err("a spec name has no '.'");
        assert!(
            error
                .to_string()
                .contains("'.' is not allowed in spec names: 'nl.tax.brackets'"),
            "got: {error}"
        );
    }

    #[test]
    fn parse_slashed_spec_name() {
        let input = "spec contracts/employment/jack\ndata x: 1";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result.len(), 1);
        assert_eq!(result[0].name, "contracts/employment/jack");
    }

    #[test]
    fn parse_spec_name_no_version_tag() {
        let input = "spec myspec\nrule x: 1";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result.len(), 1);
        assert_eq!(result[0].name, "myspec");
        assert_eq!(result[0].effective_from(), None);
    }

    #[test]
    fn parse_commentary_block_is_attached_to_spec() {
        let input = r#"spec person
"""
This is a markdown comment
uses **bold** text
"""
data name: "John""#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result.len(), 1);
        assert!(result[0].commentary.is_some());
        assert!(result[0].commentary.as_ref().unwrap().contains("**bold**"));
    }

    #[test]
    fn parse_spec_with_rule_collects_rule() {
        let input = r#"spec person
rule is_adult: age >= 18"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result.len(), 1);
        assert_eq!(result[0].rules.len(), 1);
        assert_eq!(result[0].rules[0].name, "is_adult");
    }

    #[test]
    fn parse_multiple_specs_returns_all_specs() {
        let input = r#"spec person
data name: "John"

spec company
data name: "Acme Corp""#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result.len(), 2);
        assert_eq!(result[0].name, "person");
        assert_eq!(result[1].name, "company");
    }

    #[test]
    fn parse_allows_duplicate_data_names() {
        let input = r#"spec person
data name: "John"
data name: "Jane""#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_ok(),
            "Parser should succeed even with duplicate data"
        );
    }

    #[test]
    fn parse_allows_duplicate_rule_names() {
        let input = r#"spec person
rule is_adult: age >= 18
rule is_adult: age >= 21"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_ok(),
            "Parser should succeed even with duplicate rules"
        );
    }

    #[test]
    fn parse_rejects_malformed_input() {
        let input = "invalid syntax here";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(result.is_err());
    }

    #[test]
    fn parse_handles_whitespace_variants_in_expressions() {
        let test_cases = vec![
            ("spec test\nrule test: 2+3", "no spaces in arithmetic"),
            ("spec test\nrule test: age>=18", "no spaces in comparison"),
            (
                "spec test\nrule test: age >= 18 and salary>50000",
                "spaces around and keyword",
            ),
            (
                "spec test\nrule test: age  >=  18  and  salary  >  50000",
                "extra spaces",
            ),
            (
                "spec test\nrule test: \n  age >= 18 \n  and \n  salary > 50000",
                "newlines in expression",
            ),
        ];

        for (input, description) in test_cases {
            let result = parse(
                input,
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            );
            assert!(
                result.is_ok(),
                "Failed to parse {} ({}): {:?}",
                input,
                description,
                result.err()
            );
        }
    }

    #[test]
    fn parse_error_cases_are_rejected() {
        let error_cases = vec![
            (
                "spec test\ndata name: \"unclosed string",
                "unclosed string literal",
            ),
            ("spec test\nrule test: (2 + 3", "unclosed parenthesis"),
            ("spec test\nrule test: 2 + 3)", "extra closing paren"),
            ("spec test\ndata spec: 123", "reserved keyword as data name"),
            (
                "spec test\nrule rule: true",
                "reserved keyword as rule name",
            ),
        ];

        for (input, description) in error_cases {
            let result = parse(
                input,
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            );
            assert!(
                result.is_err(),
                "Expected error for {} but got success",
                description
            );
        }
    }

    #[test]
    fn parse_duration_literals_in_rules() {
        let test_cases = vec![
            ("2 year", "year"),
            ("6 month", "month"),
            ("52 week", "week"),
            ("365 day", "day"),
            ("24 hour", "hour"),
            ("60 minute", "minute"),
            ("3600 second", "second"),
            ("1000 millisecond", "millisecond"),
            ("500000 microsecond", "microsecond"),
            ("50 percent", "percent"),
        ];

        for (expr, description) in test_cases {
            let input = format!("spec test\nrule test: {}", expr);
            let result = parse(
                &input,
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            );
            assert!(
                result.is_ok(),
                "Failed to parse literal {} ({}): {:?}",
                expr,
                description,
                result.err()
            );
        }
    }

    #[test]
    fn parse_comparisons_with_duration_unit_conversions() {
        let test_cases = vec![
            (
                "(duration as hour) > 2",
                "duration conversion in comparison with parens",
            ),
            (
                "(meeting_time as minute) >= 30",
                "duration conversion with gte",
            ),
            (
                "(project_length as day) < 100",
                "duration conversion with lt",
            ),
            (
                "(delay as second) is 60",
                "duration conversion with equality",
            ),
            (
                "(1 hour) > (30 minute)",
                "duration conversions on both sides",
            ),
            ("duration as hour > 2", "duration conversion without parens"),
            (
                "meeting_time as second > 3600",
                "variable duration conversion in comparison",
            ),
            (
                "project_length as day > deadline_days",
                "two variables with duration conversion",
            ),
            (
                "duration as hour >= 1 and duration as hour <= 8",
                "multiple duration comparisons",
            ),
            (
                "(2024-06-01...2024-06-15) as day as number >= 7",
                "chained as conversion before comparison",
            ),
            ("duration as hour as number > 2", "chained as on duration"),
        ];

        for (expr, description) in test_cases {
            let input = format!("spec test\nrule test: {}", expr);
            let result = parse(
                &input,
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            );
            assert!(
                result.is_ok(),
                "Failed to parse {} ({}): {:?}",
                expr,
                description,
                result.err()
            );
        }
    }

    #[test]
    fn parse_rejects_token_after_unit_conversion() {
        let result = parse(
            "spec test\nuses lemma std\nrule ok: (2024-06-01...2024-06-15) as day foo",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        let err = result.expect_err("expected parse error");
        let msg = err.to_string();
        assert!(
            msg.contains("Unexpected token") && msg.contains("foo"),
            "expected error at 'foo', got: {}",
            msg
        );
        assert!(
            !msg.contains("Expected 'data'"),
            "should not defer to spec-level error, got: {}",
            msg
        );
    }

    #[test]
    fn parse_unit_conversion_before_next_spec() {
        let result = parse(
            r#"spec pricing
rule hourly_rate: 150 eur
  unless loyalty is "silver" then 140 eur
  unless loyalty is "gold" then 125 usd as eur

spec other
rule x: 1"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_ok(),
            "unless branch ending with 'as' must parse before next spec: {:?}",
            result.err()
        );
    }

    #[test]
    fn parse_unit_conversion_before_sibling_rule() {
        let result = parse(
            r#"spec s
rule a: 100 usd as eur
rule b: 1"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_ok(),
            "rule ending with 'as' must parse before sibling rule: {:?}",
            result.err()
        );
    }

    #[test]
    fn parse_unit_conversion_before_uses() {
        let result = parse(
            r#"spec s
rule rate: 10 usd as eur
uses lemma std
rule hour: 1 hour"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_ok(),
            "rule ending with 'as' must parse before uses: {:?}",
            result.err()
        );
    }

    /// Every token that may follow a completed rule / unless expression ending in `as`.
    #[test]
    fn parse_unit_conversion_before_expression_boundaries() {
        let cases: &[(&str, &str)] = &[
            (
                "sibling data",
                r#"spec s
rule rate: 10 usd as eur
data price: 100 eur"#,
            ),
            (
                "sibling uses",
                r#"spec s
rule rate: 10 usd as eur
uses other"#,
            ),
            (
                "sibling meta",
                r#"spec s
rule rate: 10 usd as eur
meta version: 1"#,
            ),
            (
                "another unless",
                r#"spec s
rule rate: 10 usd
  unless active then 5 usd as eur
  unless premium then 3 usd as eur"#,
            ),
            (
                "eof",
                r#"spec s
rule rate: 10 usd as eur"#,
            ),
            (
                "next repo",
                r#"spec s
rule rate: 10 usd as eur

repo other
spec t
rule x: 1"#,
            ),
            (
                "unless then before next unless",
                r#"spec s
rule rate: 10 usd
  unless a then 1 usd as eur
  unless b then 2"#,
            ),
            (
                "chained as before sibling rule",
                r#"spec s
rule rate: (2024-01-01...2024-01-02) as day as number
rule other: 1"#,
            ),
        ];

        for (label, source) in cases {
            let result = parse(
                source,
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            );
            assert!(
                result.is_ok(),
                "unit conversion before {label} must parse: {:?}",
                result.err()
            );
        }
    }

    #[test]
    fn parse_rejects_plain_number_plus_converted_operand() {
        let result = parse(
            r#"spec test
data c: measure
  -> unit eur: 1
  -> unit usd: 0.84
rule z: 5 + c as usd"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        let err = result.expect_err("expected parse error for 5 + c as usd");
        let msg = err.to_string();
        assert!(
            msg.contains("plain number") || msg.contains("each operand"),
            "expected conversion-before-+ error, got: {msg}"
        );
    }

    #[test]
    fn parse_accepts_conversion_on_each_additive_operand() {
        let cases: &[(&str, &str)] = &[
            (
                "money",
                r#"spec test
data c: measure
  -> unit eur: 1
  -> unit usd: 0.84
rule z: 5 as usd + c as usd"#,
            ),
            (
                "duration + literal",
                r#"spec test
uses lemma std
rule z: duration as hour + 1"#,
            ),
            (
                "duration + comparison",
                r#"spec test
uses lemma std
data duration: std.duration
  -> suggest 1 hour
rule z: duration as hour + 1 > 0"#,
            ),
            (
                "date range + ref",
                r#"spec test
uses lemma std
data age: date range
data c: measure
  -> unit eur: 1
rule z: age as day + c"#,
            ),
        ];
        for (label, source) in cases {
            let result = parse(
                source,
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            );
            assert!(
                result.is_ok(),
                "expected {label} to parse, got: {:?}",
                result.err()
            );
        }
    }

    fn decimal(value: &str) -> crate::compiler::DecimalNumber {
        value.parse().expect("decimal literal in test")
    }

    fn parse_single_spec(source: &str) -> LemmaSpec {
        let specs = parse(
            source,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .expect("spec must parse")
        .into_flattened_specs();
        assert_eq!(specs.len(), 1, "expected one spec, got {}", specs.len());
        specs[0].clone()
    }

    fn measure_unit_constraints(spec: &LemmaSpec) -> Vec<Constraint> {
        let mut unit_rows = Vec::new();
        for data in &spec.data {
            let DataValue::Definition { constraints, .. } = &data.value else {
                continue;
            };
            if let Some(rows) = constraints {
                for row in rows {
                    if row.command == TypeConstraintCommand::Unit {
                        unit_rows.push(row.clone());
                    }
                }
            }
        }
        unit_rows
    }

    fn unit_name_and_arg(row: &Constraint) -> (String, UnitArg) {
        let args = &row.args;
        let name = match args.first() {
            Some(CommandArg::Label(label)) => label.clone(),
            other => panic!("unit constraint needs label name, got: {:?}", other),
        };
        let unit_arg = match args.get(1) {
            Some(CommandArg::UnitExpr(unit_arg)) => unit_arg.clone(),
            other => panic!("unit constraint needs UnitExpr payload, got: {:?}", other),
        };
        (name, unit_arg)
    }

    // ─── Parse: canonical colon unit form ──────────────────────────────────

    #[test]
    fn parse_unit_colon_factor_payload() {
        let spec = parse_single_spec(
            r#"spec money_spec
data money: measure
  -> unit eur: 1.00
"#,
        );
        let rows = measure_unit_constraints(&spec);
        assert_eq!(rows.len(), 1);
        let (name, unit_arg) = unit_name_and_arg(&rows[0]);
        assert_eq!(name, "eur");
        assert_eq!(unit_arg, UnitArg::Factor(decimal("1.00")));
        assert!(!rows[0].deprecated_without_colon);
    }

    #[test]
    fn parse_unit_colon_compound_only_payload() {
        let spec = parse_single_spec(
            r#"spec rates
uses lemma std

data money: measure
  -> unit eur: 1.00

data rate: measure
  -> unit eur_per_hour: eur/hour
"#,
        );
        let rows = measure_unit_constraints(&spec);
        assert_eq!(rows.len(), 2);
        let (name, unit_arg) = unit_name_and_arg(&rows[1]);
        assert_eq!(name, "eur_per_hour");
        assert_eq!(
            unit_arg,
            UnitArg::Expr(
                crate::compiler::DecimalNumber::from(1),
                vec![
                    UnitFactor {
                        measure_ref: "eur".to_string(),
                        exp: 1,
                    },
                    UnitFactor {
                        measure_ref: "hour".to_string(),
                        exp: -1,
                    }
                ],
            )
        );
        assert!(!rows[1].deprecated_without_colon);
    }

    #[test]
    fn parse_unit_colon_numeric_prefix_and_compound_payload() {
        let spec = parse_single_spec(
            r#"spec speed
uses lemma std

data velocity: measure
  -> unit kmh: 3.6 meter/second
"#,
        );
        let rows = measure_unit_constraints(&spec);
        assert_eq!(rows.len(), 1);
        let (name, unit_arg) = unit_name_and_arg(&rows[0]);
        assert_eq!(name, "kmh");
        assert_eq!(
            unit_arg,
            UnitArg::Expr(
                decimal("3.6"),
                vec![
                    UnitFactor {
                        measure_ref: "meter".to_string(),
                        exp: 1,
                    },
                    UnitFactor {
                        measure_ref: "second".to_string(),
                        exp: -1,
                    }
                ],
            )
        );
        assert!(!rows[0].deprecated_without_colon);
    }

    // ─── Parse: dynamic scale reference payload ────────────────────────────

    #[test]
    fn parse_unit_colon_reference_payload() {
        let spec = parse_single_spec(
            r#"spec fx
data rate: number
data money: measure
  -> unit gbp: rate
"#,
        );
        let rows = measure_unit_constraints(&spec);
        assert_eq!(rows.len(), 1);
        let (name, unit_arg) = unit_name_and_arg(&rows[0]);
        assert_eq!(name, "gbp");
        assert_eq!(
            unit_arg,
            UnitArg::Reference(Reference::local("rate".to_string()))
        );
        assert!(!rows[0].deprecated_without_colon);
    }

    #[test]
    fn parse_unit_colon_dotted_reference_payload() {
        let specs = parse(
            r#"spec rate_src
data rate: number
spec consumer
uses rs: rate_src
data money: measure
  -> unit gbp: rs.rate
"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .expect("spec must parse")
        .into_flattened_specs();
        let consumer = specs
            .iter()
            .find(|s| s.name == "consumer")
            .expect("consumer spec");
        let rows = measure_unit_constraints(consumer);
        assert_eq!(rows.len(), 1);
        let (name, unit_arg) = unit_name_and_arg(&rows[0]);
        assert_eq!(name, "gbp");
        assert_eq!(
            unit_arg,
            UnitArg::Reference(Reference {
                segments: vec!["rs".to_string()],
                name: "rate".to_string(),
            })
        );
    }

    #[test]
    fn parse_unit_colon_reference_display_roundtrips() {
        let local = UnitArg::Reference(Reference::local("rate".to_string()));
        assert_eq!(format!("{local}"), "rate");
        let dotted = UnitArg::Reference(Reference {
            segments: vec!["rs".to_string()],
            name: "rate".to_string(),
        });
        assert_eq!(format!("{dotted}"), "rs.rate");
    }

    #[test]
    fn parse_unit_colon_compound_still_parses_after_reference_support() {
        // A bare identifier followed by `/` is a compound unit expression, not a
        // reference. This guards against the reference branch swallowing the
        // first factor of a compound expression.
        let spec = parse_single_spec(
            r#"spec rates
uses lemma std

data money: measure
  -> unit eur_per_hour: eur/hour
"#,
        );
        let rows = measure_unit_constraints(&spec);
        assert_eq!(rows.len(), 1);
        let (name, unit_arg) = unit_name_and_arg(&rows[0]);
        assert_eq!(name, "eur_per_hour");
        assert_eq!(
            unit_arg,
            UnitArg::Expr(
                crate::compiler::DecimalNumber::from(1),
                vec![
                    UnitFactor {
                        measure_ref: "eur".to_string(),
                        exp: 1,
                    },
                    UnitFactor {
                        measure_ref: "hour".to_string(),
                        exp: -1,
                    }
                ],
            )
        );
    }

    // ─── Parse: deprecated space-separated unit form ───────────────────────

    #[test]
    fn parse_unit_deprecated_space_factor_payload() {
        let spec = parse_single_spec(
            r#"spec money_spec
data money: measure
  -> unit eur 1.00
"#,
        );
        let rows = measure_unit_constraints(&spec);
        assert_eq!(rows.len(), 1);
        let (name, unit_arg) = unit_name_and_arg(&rows[0]);
        assert_eq!(name, "eur");
        assert_eq!(unit_arg, UnitArg::Factor(decimal("1.00")));
        assert!(rows[0].deprecated_without_colon);
    }

    #[test]
    fn parse_unit_deprecated_space_compound_only_payload() {
        let spec = parse_single_spec(
            r#"spec rates
uses lemma std

data money: measure
  -> unit eur 1.00

data rate: measure
  -> unit eur_per_hour eur/hour
"#,
        );
        let rows = measure_unit_constraints(&spec);
        assert_eq!(rows.len(), 2);
        let (name, unit_arg) = unit_name_and_arg(&rows[1]);
        assert_eq!(name, "eur_per_hour");
        assert_eq!(
            unit_arg,
            UnitArg::Expr(
                crate::compiler::DecimalNumber::from(1),
                vec![
                    UnitFactor {
                        measure_ref: "eur".to_string(),
                        exp: 1,
                    },
                    UnitFactor {
                        measure_ref: "hour".to_string(),
                        exp: -1,
                    }
                ],
            )
        );
        assert!(rows[1].deprecated_without_colon);
    }

    #[test]
    fn parse_unit_deprecated_space_numeric_prefix_and_compound_payload() {
        let spec = parse_single_spec(
            r#"spec speed
uses lemma std

data velocity: measure
  -> unit kmh 3.6 meter/second
"#,
        );
        let rows = measure_unit_constraints(&spec);
        assert_eq!(rows.len(), 1);
        let (name, unit_arg) = unit_name_and_arg(&rows[0]);
        assert_eq!(name, "kmh");
        assert_eq!(
            unit_arg,
            UnitArg::Expr(
                decimal("3.6"),
                vec![
                    UnitFactor {
                        measure_ref: "meter".to_string(),
                        exp: 1,
                    },
                    UnitFactor {
                        measure_ref: "second".to_string(),
                        exp: -1,
                    }
                ],
            )
        );
        assert!(rows[0].deprecated_without_colon);
    }

    #[test]
    fn parse_unit_deprecated_space_matches_colon_payload() {
        let canonical = parse_single_spec(
            r#"spec rates
uses lemma std

data money: measure
  -> unit eur: 1.00

data rate: measure
  -> unit eur_per_hour: eur/hour
"#,
        );
        let deprecated = parse_single_spec(
            r#"spec rates
uses lemma std

data money: measure
  -> unit eur 1.00

data rate: measure
  -> unit eur_per_hour eur/hour
"#,
        );
        let canonical_args: Vec<UnitArg> = measure_unit_constraints(&canonical)
            .iter()
            .map(|row| unit_name_and_arg(row).1)
            .collect();
        let deprecated_args: Vec<UnitArg> = measure_unit_constraints(&deprecated)
            .iter()
            .map(|row| unit_name_and_arg(row).1)
            .collect();
        assert_eq!(canonical_args, deprecated_args);
    }

    #[test]
    fn parse_unit_colon_without_payload_errors() {
        let result = parse(
            r#"spec s
data money: measure
  -> unit eur:
"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "empty unit payload after colon must not parse"
        );
    }

    fn rule_expression(source: &str, rule_name: &str) -> Expression {
        let parsed = parse(
            source,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .expect("expected parse");
        let spec = parsed
            .flatten_specs()
            .into_iter()
            .next()
            .expect("expected one spec");
        spec.rules
            .iter()
            .find(|rule| rule.name == rule_name)
            .unwrap_or_else(|| panic!("rule '{rule_name}' not found"))
            .expression
            .clone()
    }

    fn assert_multiply_range_side(
        root: ExprRef<'_, ExpressionKind>,
        range_on_left: bool,
        label: &str,
    ) {
        let Some((left, ArithmeticComputation::Multiply, right)) = binary_arithmetic(root) else {
            panic!("{label}: expected Multiply, got {:?}", root.kind());
        };
        let (range, other) = if range_on_left {
            (left, right)
        } else {
            (right, left)
        };
        assert!(
            matches!(range.kind(), ExpressionKind::RangeLiteral(..)),
            "{label}: expected RangeLiteral on {} of *, got {:?}",
            if range_on_left { "left" } else { "right" },
            range.kind()
        );
        assert!(
            !matches!(other.kind(), ExpressionKind::RangeLiteral(..)),
            "{label}: expected non-range on other side of *"
        );
    }

    #[test]
    fn parse_range_binds_tighter_than_multiply() {
        let base = r#"spec test
uses lemma std
data rate: measure -> unit eur: 1
data period_start: 2026-01-01
data period_end: 2026-01-02
"#;
        let rhs = rule_expression(
            &format!("{base}rule rhs: rate * period_start...period_end"),
            "rhs",
        );
        assert_multiply_range_side(rhs.root(), false, "rate * period_start...period_end");
        let lhs = rule_expression(
            &format!("{base}rule lhs: period_start...period_end * rate"),
            "lhs",
        );
        assert_multiply_range_side(lhs.root(), true, "period_start...period_end * rate");
    }

    #[test]
    fn parse_range_additive_right_endpoint_binds_inside_literal() {
        let expression = rule_expression(
            r#"spec test
uses lemma std
data start: date
data length: std.duration
rule valid: now in start...start + length"#,
            "valid",
        );
        let root = expression.root();
        let ExpressionKind::RangeContainment(value, range) = root.kind() else {
            panic!("expected RangeContainment, got {:?}", root.kind());
        };
        let value = root.child(*value);
        assert!(
            matches!(value.kind(), ExpressionKind::Reference(reference) if *reference == Reference::local("now".into())),
            "expected now as containment value, got {:?}",
            value.kind()
        );
        let range = root.child(*range);
        let ExpressionKind::RangeLiteral(left, right) = range.kind() else {
            panic!(
                "expected RangeLiteral as containment range, got {:?}",
                range.kind()
            );
        };
        let left = range.child(*left);
        assert!(
            matches!(left.kind(), ExpressionKind::Reference(..)),
            "expected start reference as left endpoint, got {:?}",
            left.kind()
        );
        let right = range.child(*right);
        let Some((add_left, ArithmeticComputation::Add, add_right)) = binary_arithmetic(right)
        else {
            panic!(
                "expected start + length as right endpoint, got {:?}",
                right.kind()
            );
        };
        assert!(
            matches!(add_left.kind(), ExpressionKind::Reference(..)),
            "expected start reference in right endpoint add, got {:?}",
            add_left.kind()
        );
        assert!(
            matches!(add_right.kind(), ExpressionKind::Reference(..)),
            "expected length reference in right endpoint add, got {:?}",
            add_right.kind()
        );
    }

    #[test]
    fn parse_range_multiply_with_conversion_without_inner_parens() {
        let expression = rule_expression(
            r#"spec test
uses lemma std
data money: measure -> unit eur: 1
data rate: measure -> unit eur_per_hour: eur/hour
data hourly_rate: 50 eur_per_hour
data period_start: 2026-01-01
data period_end: 2026-01-02
rule pay: (hourly_rate * period_start...period_end) as eur"#,
            "pay",
        );
        let ExpressionKind::UnitConversion(inner, _) = expression.root_kind() else {
            panic!("expected UnitConversion, got {:?}", expression.root_kind());
        };
        assert_multiply_range_side(expression.at(*inner), false, "pay");
    }

    #[test]
    fn parse_error_includes_attribute_and_parse_error_spec_name() {
        let result = parse(
            r#"
spec test
data name: "Unclosed string
data age: 25
"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );

        match result {
            Err(Error::Parsing(details)) => {
                let src = details
                    .source
                    .as_ref()
                    .expect("BUG: parsing errors always have source");
                assert_eq!(
                    src.source_type,
                    crate::compiler::parsing::source::SourceType::Volatile
                );
            }
            Err(e) => panic!("Expected Parse error, got: {e:?}"),
            Ok(_) => panic!("Expected parse error for unclosed string"),
        }
    }

    #[test]
    fn parse_single_spec_file() {
        let input = r#"spec somespec
data name: "Alice""#;
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        let specs = parsed.flatten_specs();
        assert_eq!(specs.len(), 1);
        assert_eq!(specs[0].name, "somespec");
    }

    #[test]
    fn veto_sources_cover_the_message_and_both_comparison_orders() {
        let input = r#"spec pricing
rule price: veto "Product discontinued"
rule unavailable: price is veto
rule available: price is not veto
rule discontinued: veto is price
rule listed: not veto is price
rule blocked: false unless listed then veto is price"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        let spec = &result.flatten_specs()[0];
        let written = |expression: &Expression| {
            let at = expression.root_source().expect("authored expression").span;
            &input[at.start..at.end]
        };
        assert_eq!(
            written(&spec.rules[0].expression),
            r#"veto "Product discontinued""#
        );
        assert_eq!(written(&spec.rules[1].expression), "price is veto");
        assert_eq!(written(&spec.rules[2].expression), "price is not veto");
        assert_eq!(written(&spec.rules[3].expression), "veto is price");
        assert_eq!(written(&spec.rules[4].expression), "not veto is price");
        assert_eq!(
            written(&spec.rules[5].unless_clauses[0].result),
            "veto is price"
        );
    }

    #[test]
    fn parse_uses_registry_spec_explicit_alias() {
        let input = r#"spec example
uses external: @user/workspace somespec"#;
        let specs = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(specs.len(), 1);
        assert_eq!(specs[0].data.len(), 1);
        match &specs[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { spec_ref, .. } => {
                assert_eq!(spec_ref.name, "somespec");
                let repository_hdr = spec_ref
                    .repository
                    .as_ref()
                    .expect("expected repository qualifier");
                assert_eq!(repository_hdr.name, "@user/workspace");
            }
            other => panic!("Expected Import, got: {:?}", other),
        }
    }

    #[test]
    fn parse_multiple_specs_cross_reference_in_file() {
        let input = r#"spec spec_a
data x: 10

spec spec_b
data y: 20
uses a: spec_a"#;
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        let specs = parsed.flatten_specs();
        assert_eq!(specs.len(), 2);
        assert_eq!(specs[0].name, "spec_a");
        assert_eq!(specs[1].name, "spec_b");
    }

    #[test]
    fn parse_uses_registry_spec_default_alias() {
        let input = "spec example\nuses @owner/repo somespec";
        let specs = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        match &specs[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { spec_ref, .. } => {
                assert_eq!(spec_ref.name, "somespec");
                let repository_hdr = spec_ref
                    .repository
                    .as_ref()
                    .expect("expected repository qualifier");
                assert_eq!(repository_hdr.name, "@owner/repo");
            }
            other => panic!("Expected Import, got: {:?}", other),
        }
    }

    #[test]
    fn parse_uses_local_spec_default_alias() {
        let input = "spec example\nuses myspec";
        let specs = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        match &specs[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { spec_ref, .. } => {
                assert_eq!(spec_ref.name, "myspec");
                assert!(
                    spec_ref.repository.is_none(),
                    "same-repository reference must omit repository qualifier"
                );
            }
            other => panic!("Expected Import, got: {:?}", other),
        }
    }

    #[test]
    fn parse_spec_name_with_trailing_dot_is_rejected() {
        let input = "spec myspec.\ndata x: 1";
        let error = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .expect_err("a spec name has no '.'");
        assert!(
            error
                .to_string()
                .contains("'.' is not allowed in spec names: 'myspec.'"),
            "got: {error}"
        );
    }

    #[test]
    fn parse_multiple_specs_in_same_file() {
        let input = "spec myspec_a\nrule x: 1\n\nspec myspec_b\nrule x: 2";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result.len(), 2);
        assert_eq!(result[0].name, "myspec_a");
        assert_eq!(result[1].name, "myspec_b");
    }

    #[test]
    fn parse_uses_accepts_name_only() {
        let input = "spec consumer\nuses other";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(result.is_ok(), "uses name should parse");
        let specs = result.unwrap().into_flattened_specs();
        let spec_ref = match &specs[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { spec_ref, .. } => spec_ref,
            _ => panic!("expected Import"),
        };
        assert_eq!(spec_ref.name, "other");
    }

    #[test]
    fn parse_uses_bare_year_effective() {
        let input = "spec consumer\nuses other 2026";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        let specs = result.into_flattened_specs();
        let spec_ref = match &specs[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { spec_ref, .. } => spec_ref,
            _ => panic!("expected Import"),
        };
        assert_eq!(spec_ref.name, "other");
        let eff = spec_ref.effective.as_ref().expect("effective");
        assert_eq!(eff.year, 2026);
        assert_eq!(eff.month, 1);
        assert_eq!(eff.day, 1);
    }

    #[test]
    fn parse_uses_registry_spec_ref_records_repository_and_target_spans() {
        let input = "spec consumer\nuses @iso/countries alpha2 2026";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        let spec = &result.flatten_specs()[0];
        let sr = match &spec.data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { spec_ref, .. } => spec_ref,
            _ => panic!("expected Import"),
        };
        let rs = sr
            .repository_span
            .as_ref()
            .expect("repository_span should be set for @-qualified uses");
        let ts = sr
            .target_span
            .as_ref()
            .expect("target_span should cover spec name and effective");
        assert_eq!(&input[rs.start..rs.end], "@iso/countries");
        assert_eq!(&input[ts.start..ts.end], "alpha2 2026");
    }

    #[test]
    fn parse_uses_alias_no_comma_continuation() {
        let input = "spec consumer\nuses alias: pricing retail\ndata x: 1";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        let data = &result.flatten_specs()[0].data;
        assert_eq!(data.len(), 2);
        assert_eq!(data[0].reference.name, "alias");
        let sr = match &data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { spec_ref, .. } => spec_ref,
            _ => panic!("expected Import"),
        };
        assert_eq!(sr.name, "retail");
        let repository_hdr = sr
            .repository
            .as_ref()
            .expect("expected repository qualifier");
        assert_eq!(repository_hdr.name, "pricing");
    }

    #[test]
    fn parse_data_qualified_type_with_effective_and_repository_on_uses() {
        let input = "spec consumer\nuses @iso/countries alpha2 2026-06-01\ndata country: alpha2.code -> option \"NL\"";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        let spec_ref = match &result[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { spec_ref: sr, .. } => sr,
            other => panic!("expected Import on uses row, got: {:?}", other),
        };
        assert_eq!(spec_ref.name, "alpha2");

        let eff = spec_ref
            .effective
            .as_ref()
            .expect("expected effective datetime");
        assert_eq!(eff.year, 2026);
        assert_eq!(eff.month, 6);

        let qualifier = spec_ref
            .repository
            .as_ref()
            .expect("expected repository qualifier");
        assert_eq!(qualifier.name, "@iso/countries");

        match &result[0].data[1].value {
            crate::compiler::parsing::ast::DataValue::Definition {
                base,
                constraints,
                value,
                list: _,
            } => {
                assert!(value.is_none());
                assert_eq!(
                    base.as_ref().expect("expected base"),
                    &crate::compiler::parsing::ast::ParentType::Qualified {
                        spec_alias: "alpha2".into(),
                        inner: Box::new(crate::compiler::parsing::ast::ParentType::custom("code")),
                    }
                );

                let cs = constraints
                    .as_ref()
                    .expect("expected trailing constraint chain");
                assert_eq!(cs.len(), 1);
            }
            other => panic!("expected Definition, got: {:?}", other),
        }
    }

    #[test]
    fn parse_qualified_type_with_slashed_opaque_spec_name() {
        let input = r#"
spec logistics/terms
data incoterm_type: text

spec logistics/shipping
uses logistics/terms
data incoterm: logistics/terms.incoterm_type
"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result.len(), 2);
        assert_eq!(result[0].name, "logistics/terms");
        assert_eq!(result[1].name, "logistics/shipping");
        assert_eq!(result[1].data[0].reference.name, "logistics/terms");
        let import = match &result[1].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { spec_ref, .. } => spec_ref,
            other => panic!("expected Import, got: {other:?}"),
        };
        assert_eq!(import.name, "logistics/terms");
        assert!(import.repository.is_none());
        match &result[1].data[1].value {
            crate::compiler::parsing::ast::DataValue::Definition {
                base: Some(base), ..
            } => {
                assert_eq!(
                    base,
                    &crate::compiler::parsing::ast::ParentType::Qualified {
                        spec_alias: "logistics/terms".into(),
                        inner: Box::new(crate::compiler::parsing::ast::ParentType::custom(
                            "incoterm_type",
                        )),
                    }
                );
            }
            other => panic!("expected Definition with qualified base, got: {other:?}"),
        }
    }

    #[test]
    fn parse_uses_slashed_name_alias_is_full_opaque_name() {
        let input = "spec consumer\nuses finance/units\ndata x: 1";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result[0].data[0].reference.name, "finance/units");
        let sr = match &result[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { spec_ref, .. } => spec_ref,
            other => panic!("expected Import, got: {other:?}"),
        };
        assert_eq!(sr.name, "finance/units");
        assert!(sr.repository.is_none());
    }

    #[test]
    fn parse_uses_terms_is_spec_named_terms_not_sibling_of_logistics() {
        let input = "spec logistics/shipping\nuses terms\ndata x: 1";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        assert_eq!(result[0].data[0].reference.name, "terms");
        let sr = match &result[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { spec_ref, .. } => spec_ref,
            other => panic!("expected Import, got: {other:?}"),
        };
        assert_eq!(sr.name, "terms");
        assert!(sr.repository.is_none());
    }

    #[test]
    fn parse_error_is_returned_for_garbage_input() {
        let result = parse(
            r#"
spec test
this is not valid lemma syntax @#$%
"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );

        assert!(result.is_err(), "Should fail on malformed input");
        match result {
            Err(Error::Parsing { .. }) => {
                // Expected
            }
            Err(e) => panic!("Expected Parse error, got: {e:?}"),
            Ok(_) => panic!("Expected parse error"),
        }
    }

    // ─── Parser-level pins for DataValue variants ────────────────────

    #[test]
    fn parse_local_with_literal_rejected() {
        let err = parse(
            r#"spec s
with x: 42"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap_err();
        let msg = err.to_string();
        assert!(
            msg.contains("Standalone") || msg.contains("uses"),
            "expected standalone with rejection, got: {msg}"
        );
    }

    #[test]
    fn parse_local_with_import_reference_rejected() {
        let err = parse(
            r#"spec s
uses i: inner
with copy: i.v"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap_err();
        let msg = err.to_string();
        assert!(
            msg.contains("Standalone") || msg.contains("uses"),
            "expected standalone with rejection, got: {msg}"
        );
    }

    #[test]
    fn parse_local_with_dotted_rhs_rejected() {
        let err = parse(
            r#"spec s
with x: a.something"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap_err();
        let msg = err.to_string();
        assert!(
            msg.contains("Standalone") || msg.contains("uses"),
            "expected standalone with rejection, got: {msg}"
        );
    }

    #[test]
    fn parse_local_with_multi_segment_rhs_rejected() {
        let err = parse(
            r#"spec s
with x: alpha.beta.gamma.delta"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap_err();
        let msg = err.to_string();
        assert!(
            msg.contains("Standalone") || msg.contains("uses"),
            "expected standalone with rejection, got: {msg}"
        );
    }

    /// `data x: notdotted` (local LHS, non-dotted RHS) MUST stay a
    /// Definition with an explicit custom parent — not silently reinterpreted as a Reference.
    #[test]
    fn parse_local_non_dotted_rhs_stays_definition_with_custom_base() {
        let input = r#"spec s
data x: myothertype"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        let value = &result[0].data[0].value;
        assert!(
            matches!(
                value,
                crate::compiler::parsing::ast::DataValue::Definition {
                    base: Some(crate::compiler::parsing::ast::ParentType::Custom { .. }),
                    ..
                }
            ),
            "non-dotted local RHS must stay Definition with custom base, got: {:?}",
            value
        );
    }

    /// `uses` block `-> with path: reference` stores reference in binding rhs.
    #[test]
    fn parse_uses_binding_non_dotted_rhs_is_reference() {
        let input = r#"spec s
uses child: other
  -> with slot: somename"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        let bindings = match &result[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { bindings, .. } => bindings,
            other => panic!("expected Import, got: {:?}", other),
        };
        assert_eq!(bindings.len(), 1);
        assert!(
            matches!(
                &bindings[0].rhs,
                crate::compiler::parsing::ast::UsesBindingRhs::References { targets }
                    if targets.len() == 1
            ),
            "non-dotted RHS must yield Reference; got: {:?}",
            bindings[0].rhs
        );
    }

    #[test]
    fn parse_uses_binding_keeps_ordered_aliases_in_one_binding() {
        let input = r#"spec s
uses tree: node
  -> with children: left, right"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        let bindings = match &result[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { bindings, .. } => bindings,
            other => panic!("expected Import, got: {other:?}"),
        };
        assert_eq!(bindings.len(), 1);
        assert_eq!(bindings[0].path.name, "children");
        let crate::compiler::parsing::ast::UsesBindingRhs::References { targets } =
            &bindings[0].rhs
        else {
            panic!("expected ordered references, got: {:?}", bindings[0].rhs);
        };
        assert_eq!(
            targets.iter().map(ToString::to_string).collect::<Vec<_>>(),
            ["left", "right"]
        );
    }

    #[test]
    fn parse_uses_alias_sequence_can_precede_another_field_pair() {
        let input = r#"spec s
uses tree: node
  -> with children: left, right, weight: 2"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        let bindings = match &result[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { bindings, .. } => bindings,
            other => panic!("expected Import, got: {other:?}"),
        };
        assert_eq!(bindings.len(), 2);
        assert_eq!(bindings[0].path.name, "children");
        assert_eq!(bindings[1].path.name, "weight");
    }

    #[test]
    fn parse_uses_alias_sequence_rejects_literal_member() {
        let err = parse(
            "spec s\nuses tree: node\n  -> with children: left, 2",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .expect_err("alias sequence containing a literal must fail");
        assert!(
            err.to_string().contains("cannot contain literals"),
            "unexpected error: {err}"
        );
    }

    /// `data x: spec …` is invalid; spec imports use `uses`.
    #[test]
    fn parse_data_colon_spec_rhs_is_rejected() {
        let result = parse(
            r#"
spec s
data x: spec other
"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        match result {
            Ok(_) => panic!("`data x: spec other` must fail to parse"),
            Err(err) => {
                let msg = err.to_string();
                assert!(
                    msg.contains("uses") && msg.contains("spec"),
                    "error must direct to `uses` for spec import, got: {msg}"
                );
            }
        }
    }

    /// `uses` block dotted path and dotted reference rhs preserved.
    #[test]
    fn parse_uses_binding_with_dotted_rhs_preserves_both_sides() {
        let input = r#"spec s
uses outer: other
  -> with inner: target.field"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap()
        .into_flattened_specs();
        let bindings = match &result[0].data[0].value {
            crate::compiler::parsing::ast::DataValue::Import { bindings, .. } => bindings,
            other => panic!("expected Import, got: {:?}", other),
        };
        assert_eq!(bindings.len(), 1);
        assert_eq!(bindings[0].path.segments, vec![] as Vec<String>);
        assert_eq!(bindings[0].path.name, "inner");
        match &bindings[0].rhs {
            crate::compiler::parsing::ast::UsesBindingRhs::References { targets } => {
                let [target] = targets.as_slice() else {
                    panic!("expected one reference, got: {targets:?}");
                };
                assert_eq!(target.segments, vec!["target"]);
                assert_eq!(target.name, "field");
            }
            other => panic!("expected Reference rhs, got: {:?}", other),
        }
    }

    #[test]
    fn parse_deprecated_standalone_with_is_error() {
        let input = r#"spec inner
data x: number

spec outer
uses i: inner
with i.x: 42
rule r: i.x"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        match result {
            Ok(_) => panic!("standalone with after uses must not parse"),
            Err(err) => {
                let msg = err.to_string();
                assert!(
                    msg.contains("with"),
                    "error should mention with; got: {msg}"
                );
            }
        }
    }

    #[test]
    fn parse_deprecated_standalone_with_before_uses_is_error() {
        let input = r#"spec inner
data slot: number

spec outer
with i.slot: 99
uses i: inner
rule r: i.slot"#;
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        match result {
            Ok(_) => panic!("standalone with before uses must not parse"),
            Err(err) => {
                let msg = err.to_string();
                assert!(
                    msg.contains("with"),
                    "error should mention with; got: {msg}"
                );
            }
        }
    }

    #[test]
    fn parse_standalone_with_without_matching_uses_errors() {
        let result = parse(
            r#"spec s
with outer.inner: 1"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        match result {
            Ok(_) => panic!("standalone with without uses must not parse"),
            Err(err) => {
                let msg = err.to_string();
                assert!(
                    msg.contains("with"),
                    "error should mention with; got: {msg}"
                );
            }
        }
    }

    #[test]
    fn parse_data_on_binding_path_is_rejected_with_with_hint() {
        let result = parse(
            r#"spec s
data outer.inner: 1"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        match result {
            Ok(_) => panic!("data with binding path must not parse"),
            Err(err) => {
                let msg = err.to_string();
                assert!(
                    msg.contains("with"),
                    "error should steer authors toward with; got: {msg}"
                );
            }
        }
    }

    #[test]
    fn parse_bare_file_yields_single_anonymous_repository_group() {
        let input = "spec a\ndata x: 1\nspec b\ndata y: 2";
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        assert_eq!(parsed.repositories.len(), 1);
        let (repo, specs) = parsed.repositories.iter().next().unwrap();
        assert!(repo.name.is_none());
        assert_eq!(specs.len(), 2);
        assert_eq!(specs[0].name, "a");
        assert_eq!(specs[1].name, "b");
    }

    #[test]
    fn parse_repo_sections_preserve_order_and_names() {
        let input = r#"repo r1

spec a
data x: 1

repo r2

spec b
data y: 2"#;
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        assert_eq!(parsed.repositories.len(), 2);
        let keys: Vec<_> = parsed.repositories.keys().collect();
        assert_eq!(keys[0].name.as_deref(), Some("r1"));
        assert_eq!(keys[1].name.as_deref(), Some("r2"));
    }

    #[test]
    fn parse_duplicate_repo_name_merges_spec_lists() {
        let input = r#"repo dup

spec a
data x: 1

repo dup

spec b
data y: 2"#;
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        assert_eq!(parsed.repositories.len(), 1);
        assert_eq!(parsed.flatten_specs().len(), 2);
    }

    #[test]
    fn parse_repo_with_no_specs_then_eof_yields_empty_spec_vec_for_that_repo() {
        let input = "repo empty";
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        assert_eq!(parsed.repositories.len(), 1);
        let (_, specs) = parsed.repositories.iter().next().unwrap();
        assert_eq!(specs.len(), 0);
    }

    #[test]
    fn parse_repo_followed_by_repo_without_specs_first_repo_empty_second_has_spec() {
        let input = "repo a\n\nrepo b\n\nspec s\ndata x: 1";
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        assert_eq!(parsed.repositories.len(), 2);
        let names: Vec<_> = parsed
            .repositories
            .keys()
            .map(|r| r.name.as_deref())
            .collect();
        assert_eq!(names, vec![Some("a"), Some("b")]);
        assert!(parsed.repositories.values().next().unwrap().is_empty());
        assert_eq!(parsed.repositories.values().nth(1).unwrap().len(), 1);
    }

    #[test]
    fn parse_spec_named_repo_keyword_should_be_rejected() {
        assert!(
            parse(
                "spec repo\ndata x: 1",
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            )
            .is_err(),
            "spec must not be allowed to use reserved keyword `repo` as its name"
        );
    }

    #[test]
    fn parse_repo_declaration_cannot_use_spec_keyword_as_repository_name() {
        assert!(
            parse(
                "repo spec\n\nspec z\ndata q: 1\nrule r: q",
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            )
            .is_err(),
            "repository name cannot be the token `spec`"
        );
    }

    #[test]
    fn parse_repo_declaration_cannot_use_data_keyword_as_repository_name() {
        assert!(
            parse(
                "repo data\n\nspec z\ndata q: 1\nrule r: q",
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            )
            .is_err(),
            "repository name cannot be the token `data`"
        );
    }

    #[test]
    fn parse_repo_declaration_cannot_use_rule_keyword_as_repository_name() {
        assert!(
            parse(
                "repo rule\n\nspec z\ndata q: 1\nrule r: q",
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            )
            .is_err(),
            "repository name cannot be the token `rule`"
        );
    }

    #[test]
    fn parse_data_named_repo_keyword_is_rejected() {
        let err = parse(
            "spec s\ndata repo: 1",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap_err();
        assert!(
            err.to_string().contains("repo"),
            "data named repo should not parse: {}",
            err
        );
    }

    #[test]
    fn parse_rule_named_repo_keyword_is_rejected() {
        let err = parse(
            "spec s\ndata x: 1\nrule repo: x",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap_err();
        let msg = err.to_string();
        assert!(
            msg.contains("repo") || msg.contains("reserved"),
            "rule named repo should not parse: {msg}"
        );
    }

    #[test]
    fn parse_repo_declaration_accepts_non_keyword_repository_identifier() {
        let parsed = parse(
            "repo warehouse\n\nspec z\ndata q: 1\nrule r: q",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        assert_eq!(parsed.repositories.len(), 1);
        assert_eq!(
            parsed.repositories.keys().next().unwrap().name.as_deref(),
            Some("warehouse")
        );
    }

    #[test]
    fn parse_repo_name_case_insensitive_same_repository_merged() {
        let input = "repo Foo\n\nspec a\ndata x: 1\n\nrepo foo\n\nspec b\ndata y: 2";
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        assert_eq!(
            parsed.repositories.len(),
            1,
            "Foo and foo are the same repository after canonicalization"
        );
        let specs: Vec<_> = parsed.repositories.values().next().unwrap().clone();
        assert_eq!(specs.len(), 2);
        assert_eq!(specs[0].name, "a");
        assert_eq!(specs[1].name, "b");
    }

    #[test]
    fn parse_repo_empty_name_errors() {
        let err = parse(
            "repo \nspec a\ndata x: 1",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap_err();
        assert!(
            !err.to_string().is_empty(),
            "empty repo name should not parse quietly: {err}"
        );
    }

    #[test]
    fn parse_repo_numeric_name_behavior() {
        let input = "repo 123\n\nspec a\ndata x: 1";
        let result = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        match result {
            Ok(parsed) => {
                assert_eq!(
                    parsed.repositories.keys().next().unwrap().name.as_deref(),
                    Some("123"),
                    "if numeric repo names parse, identity must be stable"
                );
            }
            Err(e) => {
                assert!(
                    !e.to_string().is_empty(),
                    "rejecting numeric repo name is ok if explicit: {e}"
                );
            }
        }
    }

    #[test]
    fn parse_duplicate_repo_three_sections_preserves_spec_order_abc() {
        let input = r#"repo dup

spec a
data x: 1

repo dup

spec b
data y: 2

repo dup

spec c
data z: 3"#;
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        assert_eq!(parsed.repositories.len(), 1);
        let specs = parsed.repositories.values().next().unwrap();
        assert_eq!(
            specs.iter().map(|s| s.name.as_str()).collect::<Vec<_>>(),
            vec!["a", "b", "c"]
        );
    }

    #[test]
    fn parse_repo_single_section_roundtrips_through_formatter() {
        let input = "repo r\n\nspec a\ndata x: 1";
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        let formatted = format_parse_result(&parsed);
        let again = parse(
            &formatted,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        assert_eq!(again.repositories.len(), parsed.repositories.len());
        assert_eq!(again.flatten_specs().len(), parsed.flatten_specs().len());
        assert_eq!(
            again.flatten_specs()[0].name,
            parsed.flatten_specs()[0].name
        );
    }

    #[test]
    fn parse_repo_two_sections_roundtrips_through_formatter() {
        let input = "repo r1\n\nspec a\ndata x: 1\n\nrepo r2\n\nspec b\ndata y: 2";
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        let formatted = format_parse_result(&parsed);
        let again = parse(
            &formatted,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        assert_eq!(again.repositories.len(), 2);
        assert_eq!(again.flatten_specs().len(), 2);
    }

    #[test]
    fn parse_repo_duplicate_merge_formatter_emits_single_repo_block_or_equivalent_parse() {
        let input = r#"repo dup

spec a
data x: 1

repo dup

spec b
data y: 2"#;
        let parsed = parse(
            input,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        let formatted = format_parse_result(&parsed);
        let again = parse(
            &formatted,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .unwrap();
        assert_eq!(
            again.repositories.len(),
            1,
            "formatted duplicate-repo file must still merge to one logical repo"
        );
        assert_eq!(again.flatten_specs().len(), 2);
    }

    #[test]
    fn parse_rejects_data_named_that_in_any_case() {
        for name in ["that", "That", "THAT"] {
            let result = parse(
                &format!("spec s\ndata {name}: 1"),
                crate::compiler::parsing::source::SourceType::Volatile,
                &ResourceLimits::representation(),
            );
            let err = result.expect_err("that is reserved");
            assert!(
                err.to_string().to_ascii_lowercase().contains("that"),
                "{name}: expected reserved-keyword error, got: {err}"
            );
        }
    }

    #[test]
    fn parse_rejects_data_named_measure() {
        let result = parse(
            "spec s\ndata measure: 1",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "data named measure (type keyword) must be rejected"
        );
    }

    #[test]
    fn parse_rejects_data_named_number() {
        let result = parse(
            "spec s\ndata number: 42",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "data named number (type keyword) must be rejected"
        );
    }

    #[test]
    fn parse_rejects_data_named_text() {
        let result = parse(
            "spec s\ndata text: \"hello\"",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "data named text (type keyword) must be rejected"
        );
    }

    #[test]
    fn parse_rejects_data_named_date() {
        let result = parse(
            "spec s\ndata date: 2024-01-01",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "data named date (type keyword) must be rejected"
        );
    }

    #[test]
    fn parse_rejects_data_named_boolean() {
        let result = parse(
            "spec s\ndata boolean: true",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "data named boolean (type keyword) must be rejected"
        );
    }

    #[test]
    fn parse_rejects_data_named_ratio() {
        let result = parse(
            "spec s\ndata ratio: 5%",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "data named ratio (type keyword) must be rejected"
        );
    }

    #[test]
    fn parse_rejects_rule_named_measure() {
        let result = parse(
            "spec s\ndata x: 1\nrule measure: x",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "rule named measure (type keyword) must be rejected"
        );
    }

    #[test]
    fn parse_rejects_rule_named_number() {
        let result = parse(
            "spec s\ndata x: 1\nrule number: x",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "rule named number (type keyword) must be rejected"
        );
    }

    #[test]
    fn parse_rejects_rule_named_text() {
        let result = parse(
            "spec s\ndata x: 1\nrule text: x",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "rule named text (type keyword) must be rejected"
        );
    }

    #[test]
    fn parse_rejects_rule_named_date() {
        let result = parse(
            "spec s\ndata x: 1\nrule date: x",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "rule named date (type keyword) must be rejected"
        );
    }

    #[test]
    fn parse_rejects_rule_named_boolean() {
        let result = parse(
            "spec s\ndata x: 1\nrule boolean: x",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "rule named boolean (type keyword) must be rejected"
        );
    }

    #[test]
    fn parse_rejects_rule_named_ratio() {
        let result = parse(
            "spec s\ndata x: 1\nrule ratio: x",
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        assert!(
            result.is_err(),
            "rule named ratio (type keyword) must be rejected"
        );
    }

    fn assert_reserved_name(source: &str) {
        let result = parse(
            source,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        );
        let message = result
            .expect_err("reserved name must not parse")
            .to_string();
        assert!(
            message.contains("reserved keyword"),
            "expected reserved-keyword error, got: {message}"
        );
    }

    #[test]
    fn parse_rejects_lower_and_upper_as_names() {
        assert_reserved_name("spec s\ndata lower: 1");
        assert_reserved_name("spec s\ndata upper: 1");
        assert_reserved_name("spec s\nrule lower: 1");
        assert_reserved_name("spec s\nrule upper: 1");
    }

    #[test]
    fn parse_constraint_lower_and_upper_still_parse() {
        let parsed = parse(
            r#"spec window
data period: date range
  -> lower 2020-01-01
  -> upper 2030-12-31
"#,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        )
        .expect("-> lower / -> upper are constraint commands");
        let spec = parsed.flatten_specs().into_iter().next().expect("one spec");
        let period = spec
            .data
            .iter()
            .find(|data| data.reference.name == "period")
            .expect("period");
        let DataValue::Definition {
            constraints: Some(rows),
            ..
        } = &period.value
        else {
            panic!("expected constraints, got {:?}", period.value);
        };
        let commands: Vec<_> = rows.iter().map(|row| row.command).collect();
        assert_eq!(
            commands,
            vec![TypeConstraintCommand::Lower, TypeConstraintCommand::Upper]
        );
    }

    fn prefix_expression(source: &str) -> Expression {
        rule_expression(source, "out")
    }

    fn prefix_parse_error(source: &str) -> String {
        match parse(
            source,
            crate::compiler::parsing::source::SourceType::Volatile,
            &ResourceLimits::representation(),
        ) {
            Err(Error::Parsing(details)) => details.message,
            other => panic!("expected parse Error, got {other:?}"),
        }
    }

    #[test]
    fn mathematical_prefixes_bind_before_binary_operators() {
        for keyword in [
            "sqrt", "sin", "cos", "tan", "asin", "acos", "atan", "log", "exp", "abs", "lower",
            "upper",
        ] {
            for tail in [
                "+ 1",
                "- 1",
                "* 2",
                "/ 2",
                "mod 2",
                "^ 2",
                "as gram",
                "> 1",
                "is 1",
                "in 0...10",
                "-> round",
            ] {
                let bare = format!("{keyword} x {tail}");
                let call = format!("{keyword}(x) {tail}");
                let parse_body = |body: &str| {
                    prefix_expression(&format!("spec pricing\ndata x: 1\nrule out: {body}"))
                };
                let parsed = parse_body(&bare);
                assert_eq!(parsed, parse_body(&call), "{bare}");
                assert_eq!(parsed, parse_body(&parsed.to_string()), "{bare}");
            }
        }
    }

    #[test]
    fn parse_prefix_operand_is_call_or_one_operand() {
        let message = prefix_parse_error(
            "spec test\nuses lemma std\ndata x: 1\ndata p: number range\ndata ok: boolean\nrule out: not x > 1",
        );
        assert!(message.contains("found '>' after it"), "{message}");
        for (bare, grouped) in [
            ("abs -1", "abs(-1)"),
            ("abs +x", "abs(x)"),
            ("abs -x", "abs(-x)"),
            ("sqrt abs -x + 2", "sqrt(abs(-x)) + 2"),
            ("lower 5...10 + 1", "lower(5...10) + 1"),
            ("upper 5...10 ^ 2", "upper(5...10) ^ 2"),
            ("upper p - lower p", "upper(p) - lower(p)"),
            ("lower ((x + 2)...10)", "lower((x + 2)...10)"),
            ("upper ((abs x)...10)", "upper((abs x)...10)"),
            ("abs -(-x)", "abs(-(-x))"),
            ("-sqrt x ^ 2", "(-sqrt(x)) ^ 2"),
            ("sqrt x ^ 2 ^ 3", "sqrt(x) ^ (2 ^ 3)"),
        ] {
            let parse_body = |body: &str| {
                prefix_expression(&format!(
                    "spec pricing\ndata x: 1\ndata p: number range\nrule out: {body}"
                ))
            };
            let parsed = parse_body(bare);
            assert_eq!(parsed, parse_body(grouped), "{bare}");
            assert_eq!(parsed, parse_body(&parsed.to_string()), "{bare}");
        }

        let abs_plus = prefix_expression(
            r#"spec test
data x: 1
rule out: abs(x) + 1"#,
        );
        let Some((left, ArithmeticComputation::Add, _)) = binary_arithmetic(abs_plus.root()) else {
            panic!("abs(x) + 1 must be add, got {abs_plus}");
        };
        assert!(matches!(
            left.kind(),
            ExpressionKind::MathematicalComputation(MathematicalComputation::Abs, _)
        ));

        let abs_sum = prefix_expression(
            r#"spec test
data x: 1
rule out: abs (x + 1)"#,
        );
        let ExpressionKind::MathematicalComputation(MathematicalComputation::Abs, operand) =
            abs_sum.root_kind()
        else {
            panic!("abs (x + 1) must be abs of a sum, got {abs_sum}");
        };
        assert!(matches!(
            abs_sum.at(*operand).kind(),
            ExpressionKind::Arithmetic { .. }
        ));

        let abs_sqrt = prefix_expression(
            r#"spec test
data x: 1
rule out: abs sqrt x"#,
        );
        let ExpressionKind::MathematicalComputation(MathematicalComputation::Abs, operand) =
            abs_sqrt.root_kind()
        else {
            panic!("abs sqrt x must be abs of sqrt, got {abs_sqrt}");
        };
        assert!(matches!(
            abs_sqrt.at(*operand).kind(),
            ExpressionKind::MathematicalComputation(MathematicalComputation::Sqrt, _)
        ));

        let lower_range = prefix_expression(
            r#"spec test
rule out: lower 5...10"#,
        );
        let ExpressionKind::RangeBound(RangeBound::Lower, operand) = lower_range.root_kind() else {
            panic!("lower 5...10 must be lower of a range, got {lower_range}");
        };
        assert!(matches!(
            lower_range.at(*operand).kind(),
            ExpressionKind::RangeLiteral(..)
        ));
        assert_eq!(
            rule_expression(
                r#"spec test
rule out: lower 5...10"#,
                "out"
            )
            .to_string(),
            "lower 5...10"
        );

        let lower_extended = prefix_expression(
            r#"spec test
data a: 1
data b: 2
rule out: lower (a...b + 1)"#,
        );
        let ExpressionKind::RangeBound(RangeBound::Lower, operand) = lower_extended.root_kind()
        else {
            panic!("expected lower of a range, got {lower_extended}");
        };
        let operand = lower_extended.at(*operand);
        let ExpressionKind::RangeLiteral(_, right) = operand.kind() else {
            panic!("+ must stay inside the range, got {:?}", operand.kind());
        };
        assert!(matches!(
            binary_arithmetic(operand.child(*right)),
            Some((_, ArithmeticComputation::Add, _))
        ));

        let not_comparison = prefix_expression(
            r#"spec test
data x: 1
rule out: not (x > 1)"#,
        );
        let ExpressionKind::LogicalNegation(operand, _) = not_comparison.root_kind() else {
            panic!("not (x > 1) must negate the comparison, got {not_comparison}");
        };
        assert!(matches!(
            not_comparison.at(*operand).kind(),
            ExpressionKind::Comparison(..)
        ));

        let not_and = prefix_expression(
            r#"spec test
data ok: boolean
rule out: not ok and ok"#,
        );
        let ExpressionKind::Logical { first, steps, .. } = not_and.root_kind() else {
            panic!("not ok and ok must be a conjunction, got {not_and}");
        };
        assert!(
            matches!(
                not_and.at(*first).kind(),
                ExpressionKind::LogicalNegation(..)
            ),
            "not applies to the first operand, got {not_and}"
        );
        assert_eq!(steps.len(), 1, "the second ok stays outside not");

        let not_or = prefix_expression(
            r#"spec test
data ok: boolean
rule out: not ok or ok"#,
        );
        let ExpressionKind::Logical { first, steps, .. } = not_or.root_kind() else {
            panic!("not ok or ok must be a disjunction, got {not_or}");
        };
        assert!(matches!(
            not_or.at(*first).kind(),
            ExpressionKind::LogicalNegation(..)
        ));
        assert_eq!(steps.len(), 1);
    }

    fn arrow_expression(body: &str) -> Expression {
        rule_expression(&format!("spec test\nrule out: {body}"), "out")
    }

    #[test]
    fn arrow_takes_the_whole_arithmetic_operand() {
        let sum = arrow_expression("a + b -> sum x");
        let ExpressionKind::ListCommand { list, .. } = sum.root_kind() else {
            panic!("a + b -> sum x must be a command on a + b, got {sum}");
        };
        assert!(matches!(
            binary_arithmetic(sum.at(*list)),
            Some((_, ArithmeticComputation::Add, _))
        ));

        let quotient = arrow_expression("total / weight -> round 0.001 eur_per_kg");
        let ExpressionKind::StepRounding {
            operand,
            mode: RoundingMode::Round,
            step,
        } = quotient.root_kind()
        else {
            panic!("total / weight -> round step must round the quotient, got {quotient}");
        };
        assert!(matches!(
            binary_arithmetic(quotient.at(*operand)),
            Some((_, ArithmeticComputation::Divide, _))
        ));
        let Some(step) = step else {
            panic!("total / weight -> round step must carry a step");
        };
        assert!(matches!(
            quotient.at(*step).kind(),
            ExpressionKind::Literal(_)
        ));

        let prefix = arrow_expression("abs saldo -> floor 1 eur");
        let ExpressionKind::StepRounding {
            operand,
            mode: RoundingMode::Floor,
            ..
        } = prefix.root_kind()
        else {
            panic!("abs saldo -> floor step must floor abs saldo, got {prefix}");
        };
        assert!(matches!(
            prefix.at(*operand).kind(),
            ExpressionKind::MathematicalComputation(MathematicalComputation::Abs, _)
        ));

        let call = arrow_expression("eind - start -> ceil(15 minute)");
        assert!(matches!(
            call.root_kind(),
            ExpressionKind::StepRounding {
                mode: RoundingMode::Ceil,
                ..
            }
        ));

        let bare = arrow_expression("x -> round");
        assert!(matches!(
            bare.root_kind(),
            ExpressionKind::StepRounding {
                mode: RoundingMode::Round,
                step: None,
                ..
            }
        ));
    }

    #[test]
    fn arrow_binds_tighter_than_comparison_and_logic() {
        let count = arrow_expression("items -> count is 0");
        let ExpressionKind::Comparison(left, _, _) = count.root_kind() else {
            panic!("items -> count is 0 must compare the count, got {count}");
        };
        assert!(matches!(
            count.at(*left).kind(),
            ExpressionKind::ListCommand { .. }
        ));

        let right = arrow_expression("limit > items -> sum cost");
        let ExpressionKind::Comparison(_, _, right_operand) = right.root_kind() else {
            panic!("limit > items -> sum cost must compare against the sum, got {right}");
        };
        assert!(matches!(
            right.at(*right_operand).kind(),
            ExpressionKind::ListCommand { .. }
        ));

        let logic = arrow_expression("ok and items -> count > 0");
        let ExpressionKind::Logical { steps, .. } = logic.root_kind() else {
            panic!("ok and items -> count > 0 must be a conjunction, got {logic}");
        };
        let ExpressionKind::Comparison(left, _, _) = logic.at(steps[0].operand).kind() else {
            panic!("second operand must be a comparison, got {logic}");
        };
        assert!(matches!(
            logic.at(*left).kind(),
            ExpressionKind::ListCommand { .. }
        ));

        let chain = arrow_expression("staff -> where paid -> sum bonus");
        let ExpressionKind::ListCommand { list, .. } = chain.root_kind() else {
            panic!("chained commands must nest left to right, got {chain}");
        };
        assert!(matches!(
            chain.at(*list).kind(),
            ExpressionKind::ListCommand { .. }
        ));
    }

    #[test]
    fn operator_after_a_command_is_a_parse_error() {
        for (body, found, command) in [
            ("lines -> sum(qty) * 2", "*", "sum(qty)"),
            ("fares -> sum - 1", "-", "sum"),
            ("speeds -> max as mps", "as", "max"),
            ("fares -> count + 1", "+", "count"),
            ("x -> round(0.01) ^ 2", "^", "round(0.01)"),
        ] {
            let message = prefix_parse_error(&format!("spec test\nrule out: {body}"));
            assert!(
                message.contains(&format!("found '{found}' after `-> {command}`")),
                "{body}: {message}"
            );
            assert!(message.contains("parentheses"), "{body}: {message}");
        }
    }

    #[test]
    fn arrow_after_bare_not_is_a_parse_error() {
        let message = prefix_parse_error("spec test\nrule out: not items -> any paid");
        assert!(
            message.contains("`not (items -> ...)`"),
            "not followed by -> must suggest parentheses: {message}"
        );
    }

    #[test]
    fn arrow_after_in_range_suggests_parentheses_around_the_command() {
        let message = prefix_parse_error("spec test\nrule out: day in periods -> first");
        assert!(
            message.contains(
                "found '->' after `day in periods`; `in` takes one range operand, \
                 so put parentheses around the command: `day in (periods -> ...)`"
            ),
            "{message}"
        );
    }

    #[test]
    fn arrow_after_in_calendar_suggests_parentheses_around_the_check() {
        let message = prefix_parse_error("spec test\nrule out: day in past calendar year -> first");
        assert!(
            message.contains("found '->' after `day in past calendar year`"),
            "{message}"
        );
        assert!(
            message.contains("`(day in past calendar year) -> ...`"),
            "{message}"
        );
    }

    #[test]
    fn prefix_rounding_suggests_the_arrow_form() {
        for (body, keyword, rewrite) in [
            ("round(x)", "round", "`x -> round`"),
            ("floor x", "floor", "`x -> floor`"),
            ("ceil (a / b)", "ceil", "`a / b -> ceil`"),
        ] {
            let message = prefix_parse_error(&format!(
                "spec test\ndata x: 1\ndata a: 1\ndata b: 1\nrule out: {body}"
            ));
            assert!(
                message.contains(&format!("`{keyword}` is written after `->`")),
                "{body}: {message}"
            );
            assert!(message.contains(rewrite), "{body}: {message}");
        }
    }

    #[test]
    fn format_prefix_operand_round_trips() {
        let source = r#"spec test
data x: 1.00
rule tight: abs(x) + 1
rule wide: abs (x + 1)
rule ends: lower 5...10
rule edge: (lower x)...(upper x)
rule round_bare: x -> round
rule round_step: x -> round(0.05) > 1
"#;
        let formatted = crate::compiler::formatting::format_source(
            source,
            crate::compiler::parsing::source::SourceType::Volatile,
        )
        .expect("format");
        let again = crate::compiler::formatting::format_source(
            &formatted,
            crate::compiler::parsing::source::SourceType::Volatile,
        )
        .expect("reformat");
        assert_eq!(formatted, again, "format must be stable");

        for rule in ["tight", "wide", "ends", "edge", "round_bare", "round_step"] {
            let original = rule_expression(source, rule);
            let reparsed = rule_expression(&formatted, rule);
            assert_eq!(
                original.to_string(),
                reparsed.to_string(),
                "{rule} changed meaning across format/parse"
            );
        }

        let tight = rule_expression(&formatted, "tight");
        let Some((left, ArithmeticComputation::Add, _)) = binary_arithmetic(tight.root()) else {
            panic!("abs(x) + 1 must stay an addition, got {}", tight);
        };
        assert!(
            matches!(
                left.kind(),
                ExpressionKind::MathematicalComputation(MathematicalComputation::Abs, _)
            ),
            "abs(x) + 1 must stay abs-then-add, got {tight}"
        );
    }
}
