#![cfg(feature = "compiler")]

//! Book scope and dependency isolation.
use lemma_engine::{data, Engine, Error};
#[test]
fn engine_run_resolves_unambiguous_spec_from_any_book() {
    let mut engine = Engine::new();
    engine.load("book scoped\nspec tax\ndata rate: 21%\ndata price: 100\nrule tax_amount: price * rate\nrule total: price + tax_amount").unwrap();
    assert!(matches!(engine.plan("tax"),Err(Error::SpecNotFound{name, book: None}) if name=="tax"));
    assert_eq!(
        engine
            .evaluate(("scoped", "tax"), "2026", "2026", data! {})
            .unwrap()["total"],
        121
    );
}
#[test]
fn engine_two_books_same_spec_name_both_loaded_planning_behavior() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"book a
spec s
data x: 1
rule r: x

book b
spec s
data x: 2
rule r: x"#,
        )
        .unwrap();
    assert!(matches!(engine.plan("s"),Err(Error::SpecNotFound{name, book: None}) if name=="s"));
    for (book, x) in [("a", 1), ("b", 2)] {
        assert_eq!(
            engine
                .evaluate((book, "s"), "2026", "2026", data! {})
                .unwrap()["r"],
            x
        );
    }
}
#[test]
fn engine_cross_book_uses_from_workspace_qualifier_in_main_spec() {
    let mut engine = Engine::new();
    engine
        .load((
            "prov.lemma",
            r#"book prov
spec provider
data x: 1
rule val: x"#,
        ))
        .unwrap();
    engine
        .load((
            "main.lemma",
            r#"spec consumer
uses dep: prov provider
rule out: dep.val"#,
        ))
        .unwrap();
    assert_eq!(
        engine
            .evaluate("consumer", "2026", "2026", data! {})
            .unwrap()["out"],
        1
    );
}
#[test]
fn engine_temporal_versions_inside_named_book_evaluate() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"book t
spec v
data x: 1
rule r: x

spec v 2020-01-01
data x: 2
rule r: x"#,
        )
        .unwrap();
    assert_eq!(
        engine
            .specs()
            .filter(|s| s.book.as_deref() == Some("t") && s.declaration.name == "v")
            .count(),
        2
    );
    for (at, x) in [("2019", 1), ("2020", 2)] {
        assert_eq!(
            engine.evaluate(("t", "v"), at, at, data! {}).unwrap()["r"],
            x
        );
    }
}
#[test]
fn mixed_case_book_lookups_preserve_temporal_and_book_scope() {
    let mut engine = Engine::new();
    engine
        .load("book Accounting\nspec tax\nrule rate: 10\nspec tax 2026\nrule rate: 12")
        .unwrap();
    engine
        .load_in("@acme/accounting", "spec tax\nrule rate: 20")
        .unwrap();

    assert_eq!(engine.specs_in("ACCOUNTING").count(), 2);
    assert_eq!(engine.specs_in("@Acme/Accounting").count(), 1);
    assert_eq!(engine.specs_in("Lemma").count(), 1);
    let plan = engine.plan(("Accounting", "Tax")).unwrap();
    assert_eq!(plan.evaluate("2025", "2026", data! {}).unwrap()["rate"], 10);
    assert_eq!(plan.evaluate("2026", "2026", data! {}).unwrap()["rate"], 12);
    assert_eq!(
        engine
            .evaluate(("@ACME/Accounting", "Tax"), "2026", "2026", data! {})
            .unwrap()["rate"],
        20
    );
}

#[test]
fn engine_list_includes_specs_declared_under_named_book() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"book z
spec one
data a: 1
rule x: a

spec two
data b: 2
rule y: b"#,
        )
        .unwrap();
    assert_eq!(
        engine
            .specs()
            .map(|s| (s.book.as_deref(), s.declaration.name.as_str()))
            .collect::<Vec<_>>(),
        [(Some("z"), "one"), (Some("z"), "two")]
    );
}
#[test]
fn engine_show_resolves_unambiguous_spec_from_named_book() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"book z
spec listed
data n: number -> minimum 0
rule r: n"#,
        )
        .unwrap();
    assert_eq!(
        engine
            .plan(("z", "listed"))
            .unwrap()
            .show("2026")
            .unwrap()
            .declaration
            .name,
        "listed"
    );
    assert!(
        matches!(engine.plan("listed"),Err(Error::SpecNotFound{name, book: None}) if name=="listed")
    );
}
#[test]
fn engine_dependency_bundle_with_book_keyword_loads() {
    let mut engine = Engine::new();
    engine
        .load_in(
            "@pkg/lib",
            ("@pkg/lib", "book @pkg/lib\nspec s\ndata x: 1\nrule r: x"),
        )
        .unwrap();
    assert_eq!(
        engine
            .evaluate(("@pkg/lib", "s"), "2026", "2026", data! {})
            .unwrap()["r"],
        1
    );
}
#[test]
fn anonymous_dependency_bundle_does_not_collide_with_workspace_main() {
    let mut engine = Engine::new();
    engine
        .load(("workspace.lemma", "spec workspace_only\ndata a: 1"))
        .unwrap();
    engine
        .load_in(
            "@iso/countries",
            ("@iso/countries", "spec dep_spec\ndata b: 2\nrule r: b"),
        )
        .unwrap();
    assert_eq!(
        engine
            .evaluate(("@iso/countries", "dep_spec"), "2026", "2026", data! {})
            .unwrap()["r"],
        2
    );
    assert_eq!(
        engine
            .evaluate("workspace_only", "2026", "2026", data! {})
            .unwrap()["a"],
        1
    );
    assert!(
        matches!(engine.plan("dep_spec"), Err(Error::SpecNotFound{name, book: None}) if name=="dep_spec")
    );
}
#[test]
fn engine_empty_book_section_then_specs_still_loads() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"book empty

book real
spec s
data x: 1
rule r: x"#,
        )
        .unwrap();
    assert_eq!(
        engine
            .specs()
            .map(|s| (s.book.as_deref(), s.declaration.name.as_str()))
            .collect::<Vec<_>>(),
        [(Some("real"), "s")]
    );
}
#[test]
fn engine_bare_file_then_book_file_coexist() {
    let mut engine = Engine::new();
    engine
        .load(("m.lemma", "spec main_only\ndata q: 1\nrule z: q"))
        .unwrap();
    engine
        .load((
            "r.lemma",
            r#"book r
spec named_only
data q: 2
rule z: q"#,
        ))
        .unwrap();
    assert_eq!(
        engine
            .evaluate("main_only", "2026", "2026", data! {})
            .unwrap()["z"],
        1
    );
    assert!(
        matches!(engine.plan("named_only"),Err(Error::SpecNotFound{name, book: None}) if name=="named_only")
    );
    assert_eq!(
        engine
            .evaluate(("r", "named_only"), "2026", "2026", data! {})
            .unwrap()["z"],
        2
    );
}
#[test]
fn engine_duplicate_spec_same_name_different_books_allowed() {
    let mut engine = Engine::new();
    engine
        .load((
            "a.lemma",
            r#"book r1
spec dup
data x: 1
rule m: x"#,
        ))
        .unwrap();
    engine
        .load((
            "b.lemma",
            r#"book r2
spec dup
data x: 2
rule m: x"#,
        ))
        .unwrap();
    assert_eq!(engine.specs().count(), 2);
    for (book, n) in [("r1", 1), ("r2", 2)] {
        assert_eq!(
            engine
                .evaluate((book, "dup"), "2026", "2026", data! {})
                .unwrap()["m"],
            n
        );
    }
}
#[test]
fn engine_duplicate_spec_same_book_across_second_load_errors() {
    let mut engine = Engine::new();
    engine
        .load((
            "one.lemma",
            r#"book shared
spec dup
data x: 1
rule m: x"#,
        ))
        .unwrap();
    let err = engine
        .load((
            "two.lemma",
            r#"book shared
spec dup
data x: 9
rule m: x"#,
        ))
        .expect_err("conflicting declaration");
    let Error::DuplicateSpec { first, second, .. } = err else {
        panic!("expected duplicate spec: {err}")
    };
    assert_eq!(first.file, "one.lemma");
    assert_eq!(second.file, "two.lemma");
}
#[test]
fn engine_bare_uses_in_named_book_errors_when_target_only_in_main_book() {
    let mut engine = Engine::new();
    engine
        .load((
            "base.lemma",
            r#"spec foundation
data k: 10
rule v: k"#,
        ))
        .unwrap();
    engine
        .load((
            "layer.lemma",
            r#"book ext
spec layered
uses u: foundation
rule w: u.v"#,
        ))
        .unwrap();
    let err = engine
        .plan(("ext", "layered"))
        .err()
        .expect("bare use must stay in its book");
    assert_eq!(
        err.to_string(),
        "layer.lemma:22..40: Spec 'layered' requires the unknown spec 'foundation'."
    );
}
#[test]
fn engine_bare_uses_in_named_book_succeeds_when_target_in_same_book() {
    let mut engine = Engine::new();
    engine
        .load((
            "bundle.lemma",
            r#"book ext
spec foundation
data k: 10
rule v: k

spec layered
uses u: foundation
rule w: u.v"#,
        ))
        .unwrap();
    assert_eq!(
        engine
            .evaluate(("ext", "layered"), "2026", "2026", data! {})
            .unwrap()["w"],
        10
    );
}
#[test]
fn dependency_cannot_merge_with_other_dependency() {
    let mut engine = Engine::new();
    engine
        .load_in("@dep/a", ("@dep/a", "book utils\nspec shared\ndata x: 1"))
        .unwrap();
    let err = engine
        .load_in("@dep/b", ("@dep/b", "book utils\nspec other\ndata y: 2"))
        .expect_err("conflicting declaration");
    assert_eq!(
        err.to_string(),
        "@dep/b:11..21: book utils already belongs to @dep/a"
    );
    assert_eq!(engine.specs().count(), 1);
}
#[test]
fn dependency_can_have_multiple_books() {
    let mut engine = Engine::new();
    engine.load_in("@pkg/bundle",("@pkg/bundle","book @pkg/core\nspec core_spec\ndata x: 1\n\nbook @pkg/utils\nspec util_spec\ndata y: 2")).unwrap();
    assert_eq!(
        engine
            .specs()
            .map(|s| (s.book.as_deref(), s.declaration.name.as_str()))
            .collect::<Vec<_>>(),
        [
            (Some("@pkg/core"), "core_spec"),
            (Some("@pkg/utils"), "util_spec")
        ]
    );
}
#[test]
fn workspace_files_can_share_book() {
    let mut engine = Engine::new();
    engine
        .load(("a.lemma", "book billing\nspec invoices\ndata x: 1"))
        .unwrap();
    engine
        .load(("b.lemma", "book billing\nspec payments\ndata y: 2"))
        .unwrap();
    assert_eq!(
        engine
            .specs()
            .map(|s| (s.book.as_deref(), s.declaration.name.as_str()))
            .collect::<Vec<_>>(),
        [(Some("billing"), "invoices"), (Some("billing"), "payments")]
    );
}
#[test]
fn dependency_and_workspace_different_names_coexist() {
    let mut engine = Engine::new();
    engine
        .load(("local.lemma", "book billing\nspec finance_spec\ndata x: 1"))
        .unwrap();
    engine
        .load_in(
            "@jack/finance",
            (
                "@jack/finance",
                "book @jack/finance\nspec finance_spec\ndata y: 2",
            ),
        )
        .unwrap();
    assert_eq!(
        engine
            .specs()
            .map(|s| (s.book.as_deref(), s.declaration.name.as_str()))
            .collect::<Vec<_>>(),
        [
            (Some("@jack/finance"), "finance_spec"),
            (Some("billing"), "finance_spec")
        ]
    );
}

#[test]
fn replacing_a_dependency_keeps_its_anonymous_book() {
    let mut engine = Engine::new();
    engine
        .load_in(
            "@iso/countries",
            ("country.lemma", "spec country\nrule code: \"NL\""),
        )
        .unwrap();
    engine
        .replace("country.lemma", "spec country\nrule code: \"BE\"")
        .unwrap();
    let answer = engine
        .evaluate(("@iso/countries", "country"), "2026", "2026", data! {})
        .unwrap();
    assert_eq!(answer["code"].format(), Some("BE"));
}

#[test]
fn workspace_cannot_add_to_a_dependency_book() {
    let mut engine = Engine::new();
    engine
        .load_in("@pkg/core", "spec taxes\nrule rate: 21%")
        .unwrap();
    let error = engine
        .load("book @pkg/core\nspec finance\nrule value: 10")
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "source-2.lemma:15..27: book @pkg/core already belongs to @pkg/core"
    );
}

#[test]
fn book_declares_a_namespace_and_repo_is_an_ordinary_identifier() {
    let mut engine = Engine::new();
    engine
        .load("book finance\nspec repo\ndata principal: 200\nrule interest: principal * 5%")
        .unwrap();
    assert_eq!(
        engine
            .evaluate(("finance", "repo"), "2026", "2026", data! {})
            .unwrap()["interest"],
        10
    );
    assert!(Engine::new()
        .load("repo finance\nspec loan\ndata principal: 200")
        .is_err());
}
