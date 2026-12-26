use lemma_engine::core::{
    eval::{
        cells::{num_of, path_segments},
        heap::Seg,
        outcome::Outcome,
        query::machine::RequiredKeys,
    },
    math::rationals::{from_i64, small_integer},
};
use lemma_engine::runtime::{CodecError, ExecutionPlan, Input, ReqVal, Segment};

/// Run the same assertions against the native and WebAssembly runtime.
pub fn verify(bytes: &[u8]) {
    assert!(matches!(
        ExecutionPlan::from_bytes(bytes, bytes.len() - 1),
        Err(CodecError::TooLarge)
    ));
    let plan = ExecutionPlan::from_bytes(bytes, bytes.len()).expect("admit payroll");
    check_rows(&plan);
    check_spec_list(&plan);
    let pay = plan
        .key(&[Segment::Member("pay".into())])
        .expect("pay rule");
    let [Seg::Label(label)] = pay.as_slice() else {
        panic!("expected pay label")
    };
    let hours = [Segment::Member("hours".into())];
    let key = plan.key(&hours).expect("hours input");
    let mut missing = plan.evaluate(Input::default()).expect("empty request");
    assert!(matches!(
        missing.outcome(*label),
        Some(Outcome::Violation(_))
    ));
    let now = plan
        .key(&[Segment::Member("now".into())])
        .expect("calculation clock");
    let overdue = plan
        .key(&[Segment::Member("overdue".into())])
        .expect("overdue rule");
    let [Seg::Label(overdue)] = overdue.as_slice() else {
        panic!("expected overdue label")
    };
    let (needed, known) = missing.query(*overdue).unwrap().expect("clock dependency");
    assert!(needed.spells(&now));
    assert!(!known.spells(&now));
    // UTC microseconds since 0001-01-01, at midnight on 2026-01-01.
    let deadline = 63_902_822_400_000_000;
    for (instant, expected) in [(deadline, 0), (deadline + 1, 1), (deadline - 1, 0)] {
        let mut input = Input::default();
        input.supply_instant(now.clone(), instant);
        let answer = plan.evaluate(input).expect("clock request");
        let Some(Outcome::Val(value)) = answer.outcome(*overdue) else {
            panic!("expected overdue flag")
        };
        assert_eq!(
            small_integer(&num_of(answer.heap(), value).expect("numeric flag")),
            Some(expected)
        );
    }
    let mut retained = None;
    for _ in 0..2 {
        let (needed, known) = missing.query(*label).unwrap().expect("pay dependencies");
        assert!(needed.spells(&key));
        assert!(!known.spells(&key));
        let Some(RequiredKeys::Keys(keys)) = missing.required(*label).unwrap() else {
            panic!("expected required hours")
        };
        assert_eq!(keys.len(), 1);
        let current = (keys[0], missing.heap().cells.len());
        if let Some(first) = retained {
            assert_eq!(first, current);
        }
        retained = Some(current);
        assert_eq!(
            plan.caller_path(&path_segments(missing.heap(), keys[0]))
                .expect("missing input"),
            hours
        );
    }

    for (n, expected) in [(7, 140), (0, 0), (7, 140)] {
        let mut input = Input::default();
        input.supply(key.clone(), ReqVal::Num(from_i64(n)));
        let mut answer = plan.evaluate(input).expect("hours request");
        let Some(Outcome::Val(value)) = answer.outcome(*label) else {
            panic!("expected pay")
        };
        assert_eq!(
            small_integer(&num_of(answer.heap(), value).expect("numeric pay")),
            Some(expected)
        );
        let explanation = answer.trace(*label).unwrap().expect("explain pay");
        assert!(explanation.iter().any(|step| step.member_root
            && !step.step.reads.is_empty()
            && step
                .origins
                .iter()
                .any(|origin| origin.declaration == "pay" && origin.span.file == "payroll.lemma")));
        let (needed, known) = answer.query(*label).unwrap().expect("pay dependencies");
        assert!(!needed.spells(&key));
        assert!(known.spells(&key));
        assert_eq!(
            small_integer(&num_of(answer.heap(), value).expect("retained pay")),
            Some(expected)
        );
    }
}

fn check_rows(plan: &ExecutionPlan) {
    let path = [Segment::Member("extras".into())];
    let row_input = |count| {
        let mut input = Input::default();
        input.supply(plan.key(&path).expect("extras"), ReqVal::Rows(count));
        input
    };
    // One plan evaluates a request of any number of rows.
    for rows in [0, 3, 1_000] {
        let mut answer = plan.evaluate(row_input(rows)).expect("extra rows");
        let Some(Outcome::Val(kept)) = answer
            .outcome_at(&[Segment::Member("kept".into())])
            .unwrap()
        else {
            panic!("expected retained row count")
        };
        assert_eq!(
            small_integer(&num_of(answer.heap(), kept).expect("row count")),
            Some(rows as i128)
        );
    }
    let bonus_path = |row| {
        [
            path[0].clone(),
            Segment::Position(row),
            Segment::Member("bonus".into()),
        ]
    };
    let bonuses = plan
        .key(&[Segment::Member("bonuses".into())])
        .expect("bonuses rule");
    let [Seg::Label(label)] = bonuses.as_slice() else {
        panic!("expected bonuses label")
    };
    let mut partial = plan.evaluate(row_input(1)).expect("one open adjustment");
    let first = bonus_path(1);
    let key = plan.key(&first).expect("first bonus");
    let (needed, known) = partial
        .query(*label)
        .unwrap()
        .expect("adjustment dependencies");
    assert!(needed.spells(&key));
    assert!(!known.spells(&key));
    // The list may be empty in another request, so no single bonus is mandatory.
    let Some(RequiredKeys::Keys(rows)) = partial.required(*label).unwrap() else {
        panic!("expected finite mandatory keys")
    };
    assert!(rows.is_empty());

    let doubled = plan.label("doubled").expect("repeated bonuses rule");
    let (needed, known) = partial
        .query(doubled)
        .unwrap()
        .expect("repeated row dependencies");
    assert!(needed.spells(&key));
    assert!(!known.spells(&key));

    let row_needs = partial
        .query_at(&first)
        .unwrap()
        .expect("first row dependencies")
        .0;
    assert!(row_needs.spells(&key));
    assert!(!row_needs.spells(&plan.key(&bonus_path(2)).expect("second bonus")));

    let award = plan.label("award_amount").expect("award rule");
    let award_path = [
        Segment::Application("award".into()),
        Segment::Member("bonus".into()),
    ];
    let award_key = plan.key(&award_path).expect("award bonus");
    let mut retained = None;
    for _ in 0..2 {
        let (needed, known) = partial.query(award).unwrap().expect("award dependencies");
        assert!(needed.spells(&award_key));
        assert!(!known.spells(&award_key));
        let Some(RequiredKeys::Keys(keys)) = partial.required(award).unwrap() else {
            panic!("expected mandatory award input")
        };
        assert_eq!(keys.len(), 1);
        assert_eq!(
            plan.caller_path(&path_segments(partial.heap(), keys[0]))
                .as_deref(),
            Some(award_path.as_slice())
        );
        let current = (keys[0], partial.heap().cells.len());
        if let Some(previous) = retained {
            assert_eq!(previous, current);
        }
        retained = Some(current);
    }

    let mut input = row_input(2);
    for (row, value) in [(1, 200), (2, 300)] {
        let key = plan.key(&bonus_path(row)).expect("row bonus");
        input.supply(key, ReqVal::Num(from_i64(value)));
    }
    let mut answer = plan.evaluate(input).expect("two adjustments");
    let Some(Outcome::Val(twice)) = answer.outcome(doubled) else {
        panic!("expected repeated bonuses")
    };
    assert_eq!(
        small_integer(&num_of(answer.heap(), twice).expect("repeated total")),
        Some(1000)
    );
    let (needed, known) = answer
        .query(doubled)
        .unwrap()
        .expect("paid bonus dependencies");
    for row in [1, 2] {
        let bonus = plan.key(&bonus_path(row)).expect("row bonus");
        assert!(known.spells(&bonus));
        assert!(!needed.spells(&bonus));
    }
    let trace = answer
        .trace(doubled)
        .unwrap()
        .expect("explain repeated rows");
    for row in [1, 2] {
        let path = bonus_path(row);
        assert!(trace.iter().any(|step| {
            step.member_root
                && trace.instance(step) == path[..2]
                && step
                    .origins
                    .iter()
                    .any(|origin| origin.declaration == "bonus")
        }));
    }
    // A count of 2^32 must keep both rows, even on a 32-bit target.
    let Some(Outcome::Val(kept)) = answer
        .outcome_at(&[Segment::Member("kept".into())])
        .unwrap()
    else {
        panic!("expected retained row count")
    };
    assert_eq!(
        small_integer(&num_of(answer.heap(), kept).expect("row count")),
        Some(2)
    );
    let Some(Outcome::Val(total)) = answer
        .outcome_at(&[Segment::Member("bonuses".into())])
        .unwrap()
    else {
        panic!("expected total bonuses")
    };
    assert_eq!(
        small_integer(&num_of(answer.heap(), total).expect("numeric bonuses")),
        Some(500)
    );
}

#[cfg(target_arch = "wasm32")]
mod wasm {
    use std::cell::RefCell;

    thread_local! {
        static ARTIFACT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn artifact_buffer(length: usize) -> *mut u8 {
        ARTIFACT.with_borrow_mut(|bytes| {
            bytes.resize(length, 0);
            bytes.as_mut_ptr()
        })
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn run_smoke() {
        ARTIFACT.with_borrow(|bytes| super::verify(bytes));
    }
}

fn check_spec_list(plan: &ExecutionPlan) {
    let label = plan.label("total_extra").unwrap();
    for hours in [None, Some(4), None] {
        let mut input = Input::default();
        input.set(plan, "benefits", ReqVal::Rows(2)).unwrap();
        for (index, tag) in [(1, "adjustment"), (2, "allowance")] {
            input
                .set(
                    plan,
                    &format!("benefits.{index}.spec"),
                    ReqVal::Text(tag.chars().map(u32::from).collect()),
                )
                .unwrap();
        }
        input
            .set(
                plan,
                "benefits.1.adjustment.bonus",
                ReqVal::Num(from_i64(95)),
            )
            .unwrap();
        if let Some(hours) = hours {
            input
                .set(
                    plan,
                    "benefits.2.allowance.hours",
                    ReqVal::Num(from_i64(hours)),
                )
                .unwrap();
        }
        let mut answer = plan.evaluate(input).unwrap();
        let key = answer
            .key(&lemma_engine::runtime::segments("benefits.2.hours").unwrap())
            .unwrap();
        let (open, known) = answer.query(label).unwrap().unwrap();
        assert_eq!(open.spells(&key), hours.is_none());
        assert_eq!(known.spells(&key), hours.is_some());
        match (hours, answer.outcome(label)) {
            (Some(_), Some(Outcome::Val(id))) => assert_eq!(
                small_integer(&num_of(answer.heap(), id).unwrap()),
                Some(115)
            ),
            (None, Some(Outcome::Violation(_))) => (),
            _ => panic!("expected a total exactly when hours are supplied"),
        }
    }
}
