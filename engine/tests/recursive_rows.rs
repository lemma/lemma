#![cfg(feature = "compiler")]
use lemma_engine::{data, Engine};

const FOLDER: &str = "spec folder
uses folder -> with depth: next_depth
data depth: number
data folders: folder list
rule next_depth: depth + 1
rule deepest: depth unless folders -> count > 0 then folders -> max folders.deepest";

#[test]
fn parent_depth_and_sibling_isolation() {
    let mut engine = Engine::new();
    engine.load(FOLDER).unwrap();
    let plan = engine.plan("folder").unwrap();
    let response = plan
        .evaluate(
            "2026",
            "2026",
            data! {"depth":1,"folders":[{},{"folders":[{"folders":[{}]},{}]}]},
        )
        .unwrap();
    assert_eq!(response["deepest"], 4);
    assert!(plan
        .evaluate("2026", "2026", data! {"depth":1,"folders":[{"depth":9}]})
        .is_err());
    assert!(plan.input_kind("2026", "depth").is_ok());
    assert!(plan.input_kind("2026", "folders.1.depth").is_err());
}

#[test]
fn invalid_parent_arguments() {
    for (binding, expected) in [
        ("depth: deepest", "Circular"),
        ("depth: \"x\"", "number"),
        ("absent: 3", "absent"),
        ("deepest: 3", "deepest"),
        ("depth: folder.depth", "folder"),
    ] {
        let mut engine = Engine::new();
        engine
            .load(&FOLDER.replace("depth: next_depth", binding))
            .unwrap();
        let err = engine.plan("folder").err().expect("invalid binding");
        assert!(err.to_string().contains(expected), "{binding}: {err}");
    }
}

#[test]
fn each_sibling_passes_its_own_rule_to_children_lazily() {
    let mut engine = Engine::new();
    engine
        .load(
            "spec branch
uses branch -> with rate: adjusted
data rate: number
data increment: number
data branches: branch list
rule adjusted: rate + increment
rule total: rate + (branches -> sum branches.total)
rule count_branches: branches -> count",
        )
        .unwrap();
    let plan = engine.plan("branch").unwrap();
    let answer = plan
        .evaluate(
            "2026",
            "2026",
            data! {
                "rate":2, "increment":1,
                "branches":[{"increment":2,"branches":[{}]}, {"increment":7,"branches":[{},{}]}]
            },
        )
        .unwrap();
    assert_eq!(answer["count_branches"], 2);
    assert_eq!(answer["total"], 33);
    let absent = plan
        .evaluate(
            "2026",
            "2026",
            data! {
                "rate":2, "increment":1,
                "branches":[{"branches":[{}]}, {"branches":[{},{}]}]
            },
        )
        .unwrap();
    assert_eq!(absent["count_branches"], 2);
    assert_eq!(
        absent["total"]
            .violations()
            .into_iter()
            .map(|cause| cause.path)
            .collect::<Vec<_>>(),
        ["branches.1.increment", "branches.2.increment"]
    );
    let unused = plan
        .evaluate("2026", "2026", data! {"branches":[{},{}]})
        .unwrap();
    assert_eq!(unused["count_branches"], 2);
}

#[test]
fn literal_argument_does_not_replace_root_input() {
    let mut engine = Engine::new();
    engine
        .load(&FOLDER.replace("depth: next_depth", "depth: 6"))
        .unwrap();
    let plan = engine.plan("folder").unwrap();
    let root = plan.evaluate("2026", "2026", data! {"depth":2}).unwrap();
    assert_eq!(root["deepest"], 2);
    let child = plan
        .evaluate("2026", "2026", data! {"folders":[{}]})
        .unwrap();
    assert_eq!(child["deepest"], 6);
}

#[test]
fn portable_row_bindings_are_rechecked_before_use() {
    use lemma_engine::core::math::rationals::{from_i64, same};
    use lemma_engine::runtime::{ExecutionPlan, Input, ReqVal, ResultValue, Value};
    let encoded = lemma_engine::compile(
        "folder.lemma",
        FOLDER,
        lemma_engine::Selection {
            repository: None,
            name: "folder",
            instant: 0,
        },
        &lemma_engine::ResourceLimits::representation(),
    )
    .unwrap()
    .into_bytes()
    .unwrap();
    let plan = ExecutionPlan::from_bytes(&encoded, encoded.len()).unwrap();
    let mut input = Input::default();
    input.set(&plan, "depth", ReqVal::Num(from_i64(3))).unwrap();
    input.set(&plan, "folders", ReqVal::Rows(1)).unwrap();
    let mut answer = plan.evaluate(input).unwrap();
    let Some(ResultValue::Value(Value::Number(result))) = answer.get("deepest").unwrap() else {
        panic!("expected a number")
    };
    assert!(same(&result, &from_i64(4)));
    let mut doc: serde_json::Value = serde_json::from_slice(&encoded).unwrap();
    let definition = doc["definitions"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|d| d.get("row_arguments").is_some())
        .unwrap();
    let args = definition["row_arguments"][0][1].as_array_mut().unwrap();
    args.push(args[0].clone());
    let duplicate = serde_json::to_vec(&doc).unwrap();
    assert!(matches!(
        ExecutionPlan::from_bytes(&duplicate, duplicate.len()),
        Err(lemma_engine::runtime::CodecError::Admission(_))
    ));
}

#[test]
fn recursive_template_has_no_public_outcome() {
    let mut engine = Engine::new();
    engine.load(FOLDER).unwrap();
    let answer = engine
        .evaluate("folder", "2026", "2026", data! {"depth":1, "folders":[{}]})
        .unwrap();
    assert_eq!(answer["DEEPEST"], 2);
    assert_eq!(
        answer.iter().map(|(name, _)| name).collect::<Vec<_>>(),
        ["depth", "folders", "next_depth", "deepest"]
    );
    assert!(answer.get("folder").is_none());
}

#[test]
fn configured_parts_pass_their_rate_to_recursive_rows() {
    let mut engine = Engine::new();
    engine
        .load(
            "spec part
uses part -> with rate: rate
data rate: number
data cost: number
data parts: part list
rule total: cost * rate + (parts -> sum parts.total)

spec machine
uses part -> with rate: rate
data rate: number
data parts: part list
rule total: (parts -> sum parts.total) + part.total",
        )
        .unwrap();
    let plan = engine.plan("machine").unwrap();
    let request = data! {
        "rate":2,
        "parts":[{"cost":10, "parts":[{"cost":100, "parts":[{"cost":5}]}]}],
        "part.cost":1,
        "part.parts":[{"cost":1000}]
    };
    let answer = plan.evaluate("2026", "2026", request).unwrap();
    assert_eq!(answer["total"], 2232);
    for invalid in [
        data! {"rate":2, "parts":[{"rate":3}]},
        data! {"rate":2, "parts":[{"parts":[{"rate":3}]}]},
    ] {
        assert!(plan.evaluate("2026", "2026", invalid).is_err());
    }
}

#[test]
fn recursive_lessons_read_the_scale_of_their_school() {
    let mut engine = Engine::new();
    engine
        .load(
            "spec pupil
data grade_scale: number
data answers: number
rule grade: answers * grade_scale

spec lesson
uses pupil -> with grade_scale: grade_scale
uses lesson -> with grade_scale: grade_scale
data grade_scale: number
data pupils: pupil list
data lessons: lesson list
rule grades: (pupils -> sum pupils.grade) + (lessons -> sum lessons.grades)

spec school
uses lesson -> with grade_scale: grade_scale
data grade_scale: number
rule grades: lesson.grades

spec district
uses school -> with grade_scale: grade_scale
data grade_scale: number
data schools: school list
rule grades: schools -> sum schools.grades",
        )
        .unwrap();
    let plan = engine.plan("district").unwrap();
    let supplied = data! {
        "grade_scale":2,
        "schools":[{
            "lesson.pupils":[{"answers":1}],
            "lesson.lessons":[{
                "pupils":[{"answers":10}],
                "lessons":[{"pupils":[{"answers":100}]}]
            }]
        }]
    };
    let answer = plan.evaluate("2026", "2026", supplied).unwrap();
    assert_eq!(answer["grades"], 222);
    let absent = data! {
        "schools":[{"lesson.lessons":[{"pupils":[{"answers":10}]}]}]
    };
    let answer = plan.evaluate("2026", "2026", absent).unwrap();
    assert_eq!(answer["grades"].needed().paths(), ["grade_scale"]);
}
