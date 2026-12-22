#![cfg(feature = "compiler")]

//! Repository scope and dependency isolation.
use lemma_engine::{data, Engine, Error};
#[test]
fn engine_run_resolves_unambiguous_spec_from_any_repo() {
    let mut engine = Engine::new();
    engine.load("repo scoped\nspec tax\ndata rate: 21%\ndata price: 100\nrule tax_amount: price * rate\nrule total: price + tax_amount").unwrap();
    assert!(
        matches!(engine.plan("tax"),Err(Error::SpecNotFound{name, repository: None}) if name=="tax")
    );
    assert_eq!(
        engine
            .evaluate(("scoped", "tax"), "2026", "2026", data! {})
            .unwrap()["total"],
        121
    );
}
#[test]
fn engine_two_repositories_same_spec_name_both_loaded_planning_behavior() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"repo a
spec s
data x: 1
rule r: x

repo b
spec s
data x: 2
rule r: x"#,
        )
        .unwrap();
    assert!(
        matches!(engine.plan("s"),Err(Error::SpecNotFound{name, repository: None}) if name=="s")
    );
    for (repo, x) in [("a", 1), ("b", 2)] {
        assert_eq!(
            engine
                .evaluate((repo, "s"), "2026", "2026", data! {})
                .unwrap()["r"],
            x
        );
    }
}
#[test]
fn engine_cross_repo_uses_from_workspace_qualifier_in_main_spec() {
    let mut engine = Engine::new();
    engine
        .load((
            "prov.lemma",
            r#"repo prov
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
fn engine_temporal_versions_inside_named_repository_evaluate() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"repo t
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
            .filter(|s| s.repository.as_deref() == Some("t") && s.declaration.name == "v")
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
fn mixed_case_repository_lookups_preserve_temporal_and_repository_scope() {
    let mut engine = Engine::new();
    engine
        .load("repo Accounting\nspec tax\nrule rate: 10\nspec tax 2026\nrule rate: 12")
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
fn engine_list_includes_specs_declared_under_named_repo() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"repo z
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
            .map(|s| (s.repository.as_deref(), s.declaration.name.as_str()))
            .collect::<Vec<_>>(),
        [(Some("z"), "one"), (Some("z"), "two")]
    );
}
#[test]
fn engine_show_resolves_unambiguous_spec_from_named_repo() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"repo z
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
        matches!(engine.plan("listed"),Err(Error::SpecNotFound{name, repository: None}) if name=="listed")
    );
}
#[test]
fn engine_dependency_bundle_with_repo_keyword_loads() {
    let mut engine = Engine::new();
    engine
        .load_in(
            "@pkg/lib",
            ("@pkg/lib", "repo @pkg/lib\nspec s\ndata x: 1\nrule r: x"),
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
        matches!(engine.plan("dep_spec"), Err(Error::SpecNotFound{name, repository: None}) if name=="dep_spec")
    );
}
#[test]
fn engine_empty_repo_section_then_specs_still_loads() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"repo empty

repo real
spec s
data x: 1
rule r: x"#,
        )
        .unwrap();
    assert_eq!(
        engine
            .specs()
            .map(|s| (s.repository.as_deref(), s.declaration.name.as_str()))
            .collect::<Vec<_>>(),
        [(Some("real"), "s")]
    );
}
#[test]
fn engine_bare_file_then_repo_file_coexist() {
    let mut engine = Engine::new();
    engine
        .load(("m.lemma", "spec main_only\ndata q: 1\nrule z: q"))
        .unwrap();
    engine
        .load((
            "r.lemma",
            r#"repo r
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
        matches!(engine.plan("named_only"),Err(Error::SpecNotFound{name, repository: None}) if name=="named_only")
    );
    assert_eq!(
        engine
            .evaluate(("r", "named_only"), "2026", "2026", data! {})
            .unwrap()["z"],
        2
    );
}
#[test]
fn engine_duplicate_spec_same_name_different_repositories_allowed() {
    let mut engine = Engine::new();
    engine
        .load((
            "a.lemma",
            r#"repo r1
spec dup
data x: 1
rule m: x"#,
        ))
        .unwrap();
    engine
        .load((
            "b.lemma",
            r#"repo r2
spec dup
data x: 2
rule m: x"#,
        ))
        .unwrap();
    assert_eq!(engine.specs().count(), 2);
    for (repo, n) in [("r1", 1), ("r2", 2)] {
        assert_eq!(
            engine
                .evaluate((repo, "dup"), "2026", "2026", data! {})
                .unwrap()["m"],
            n
        );
    }
}
#[test]
fn engine_duplicate_spec_same_repository_across_second_load_errors() {
    let mut engine = Engine::new();
    engine
        .load((
            "one.lemma",
            r#"repo shared
spec dup
data x: 1
rule m: x"#,
        ))
        .unwrap();
    let err = engine
        .load((
            "two.lemma",
            r#"repo shared
spec dup
data x: 9
rule m: x"#,
        ))
        .expect_err("conflicting declaration");
    let Error::DuplicateSpec { first, second } = err else {
        panic!("expected duplicate spec: {err}")
    };
    assert_eq!(first.file, "one.lemma");
    assert_eq!(second.file, "two.lemma");
}
#[test]
fn engine_bare_uses_in_named_repo_errors_when_target_only_in_main_repo() {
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
            r#"repo ext
spec layered
uses u: foundation
rule w: u.v"#,
        ))
        .unwrap();
    let err = engine
        .plan(("ext", "layered"))
        .err()
        .expect("bare use must stay in its repository");
    assert_eq!(
        err.to_string(),
        "layer.lemma:22..40: unknown spec foundation required by layered"
    );
}
#[test]
fn engine_bare_uses_in_named_repo_succeeds_when_target_in_same_repo() {
    let mut engine = Engine::new();
    engine
        .load((
            "bundle.lemma",
            r#"repo ext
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
        .load_in("@dep/a", ("@dep/a", "repo utils\nspec shared\ndata x: 1"))
        .unwrap();
    let err = engine
        .load_in("@dep/b", ("@dep/b", "repo utils\nspec other\ndata y: 2"))
        .expect_err("conflicting declaration");
    assert_eq!(
        err.to_string(),
        "@dep/b:11..21: repository utils already belongs to @dep/a"
    );
    assert_eq!(engine.specs().count(), 1);
}
#[test]
fn dependency_can_have_multiple_repos() {
    let mut engine = Engine::new();
    engine.load_in("@pkg/bundle",("@pkg/bundle","repo @pkg/core\nspec core_spec\ndata x: 1\n\nrepo @pkg/utils\nspec util_spec\ndata y: 2")).unwrap();
    assert_eq!(
        engine
            .specs()
            .map(|s| (s.repository.as_deref(), s.declaration.name.as_str()))
            .collect::<Vec<_>>(),
        [
            (Some("@pkg/core"), "core_spec"),
            (Some("@pkg/utils"), "util_spec")
        ]
    );
}
#[test]
fn workspace_files_can_share_repo() {
    let mut engine = Engine::new();
    engine
        .load(("a.lemma", "repo billing\nspec invoices\ndata x: 1"))
        .unwrap();
    engine
        .load(("b.lemma", "repo billing\nspec payments\ndata y: 2"))
        .unwrap();
    assert_eq!(
        engine
            .specs()
            .map(|s| (s.repository.as_deref(), s.declaration.name.as_str()))
            .collect::<Vec<_>>(),
        [(Some("billing"), "invoices"), (Some("billing"), "payments")]
    );
}
#[test]
fn dependency_and_workspace_different_names_coexist() {
    let mut engine = Engine::new();
    engine
        .load(("local.lemma", "repo billing\nspec finance_spec\ndata x: 1"))
        .unwrap();
    engine
        .load_in(
            "@jack/finance",
            (
                "@jack/finance",
                "repo @jack/finance\nspec finance_spec\ndata y: 2",
            ),
        )
        .unwrap();
    assert_eq!(
        engine
            .specs()
            .map(|s| (s.repository.as_deref(), s.declaration.name.as_str()))
            .collect::<Vec<_>>(),
        [
            (Some("@jack/finance"), "finance_spec"),
            (Some("billing"), "finance_spec")
        ]
    );
}

#[test]
fn replacing_a_dependency_keeps_its_anonymous_repository() {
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
fn workspace_cannot_add_to_a_dependency_repository() {
    let mut engine = Engine::new();
    engine
        .load_in("@pkg/core", "spec taxes\nrule rate: 21%")
        .unwrap();
    let error = engine
        .load("repo @pkg/core\nspec finance\nrule value: 10")
        .unwrap_err();
    assert_eq!(
        error.to_string(),
        "source-2.lemma:15..27: repository @pkg/core already belongs to @pkg/core"
    );
}
