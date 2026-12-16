use lemma_engine::core::{
    eval::{
        cells::{num_of, path_segments},
        heap::Seg,
        outcome::Outcome,
        query::machine::MustKeys,
    },
    math::rationals::{from_i64, small_integer},
};
use lemma_engine::runtime::{
    CodecError, ExecutionPlan, Input, Limits, LoadError, ReqVal, RequestError, Segment,
};

pub const LIMITS: Limits = Limits {
    steps: 5000,
    rows: 2,
};

pub const LARGE: Limits = Limits {
    steps: 1_000_000,
    rows: 1_000,
};

/// The same valid program can require more workspace than a narrow host admits.
pub fn verify_large(bytes: &[u8]) {
    let plan = ExecutionPlan::from_bytes(bytes, bytes.len(), LARGE);
    if usize::BITS == 32 {
        assert!(matches!(
            plan,
            Err(CodecError::Admission(LoadError::Representation(
                "program exceeds 32-bit vector bounds"
            )))
        ));
    } else {
        assert_eq!(plan.expect("native payroll").limits().rows, LARGE.rows);
    }
}

/// Run the same assertions against the native and WebAssembly runtime.
pub fn verify(bytes: &[u8]) {
    assert!(matches!(
        ExecutionPlan::from_bytes(bytes, bytes.len() - 1, LIMITS),
        Err(CodecError::TooLarge)
    ));
    let host = Limits {
        steps: LIMITS.steps - 1,
        ..LIMITS
    };
    assert!(matches!(
        ExecutionPlan::from_bytes(bytes, bytes.len(), host),
        Err(CodecError::Admission(LoadError::HostLimits))
    ));
    let plan = ExecutionPlan::from_bytes(bytes, bytes.len(), LIMITS).expect("admit payroll");
    check_rows(&plan);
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
    let mut retained = None;
    for _ in 0..2 {
        let start = missing.heap().cells.len();
        let (needed, known) = missing.query(*label).expect("pay dependencies");
        assert!(needed.spells(&key));
        assert!(!known.spells(&key));
        if usize::BITS == 32 {
            assert_eq!(missing.heap().cells.len(), start);
        }
        let Some(MustKeys::Keys(keys)) = missing.must(*label) else {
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
        let before_trace = answer.heap().cells.len();
        let explanation = answer.trace(*label).expect("explain pay");
        assert!(explanation.iter().any(|step| step.member_root
            && !step.step.reads.is_empty()
            && step
                .origins
                .iter()
                .any(|origin| origin.declaration == "pay" && origin.span.file == "payroll.lemma")));
        let (needed, known) = answer.query(*label).expect("pay dependencies");
        assert!(!needed.spells(&key));
        assert!(known.spells(&key));
        if usize::BITS == 32 {
            assert_eq!(answer.heap().cells.len(), before_trace);
        }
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
    assert!(matches!(
        plan.evaluate(row_input(3)),
        Err(RequestError::Intake)
    ));
    assert!(matches!(
        plan.evaluate(row_input(1 << 26)),
        Err(RequestError::TooLarge)
    ));
    // The row value alone fits the input buffer. Its expanded execution
    // charge exceeds the narrow budget before Core checks the row limit.
    let expanded = plan.evaluate(row_input(65_536));
    if usize::BITS == 32 {
        assert!(matches!(expanded, Err(RequestError::TooLarge)));
        assert!(matches!(
            plan.evaluate(row_input(1 << 24)),
            Err(RequestError::TooLarge)
        ));
    } else {
        assert!(matches!(expanded, Err(RequestError::Intake)));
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
    let (needed, known) = partial.query(*label).expect("adjustment dependencies");
    assert!(needed.spells(&key));
    assert!(!known.spells(&key));
    // The list may be empty in another request, so no single bonus is mandatory.
    let Some(MustKeys::Keys(rows)) = partial.must(*label) else {
        panic!("expected finite mandatory keys")
    };
    assert!(rows.is_empty());

    let doubled = plan.label("doubled").expect("repeated bonuses rule");
    let (needed, known) = partial.query(doubled).expect("repeated row dependencies");
    assert!(needed.spells(&key));
    assert!(!known.spells(&key));

    let row_needs = partial.needed_at(&first).expect("first row dependencies");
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
        let (needed, known) = partial.query(award).expect("award dependencies");
        assert!(needed.spells(&award_key));
        assert!(!known.spells(&award_key));
        let Some(MustKeys::Keys(keys)) = partial.must(award) else {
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
    let (needed, known) = answer.query(doubled).expect("paid bonus dependencies");
    for row in [1, 2] {
        let bonus = plan.key(&bonus_path(row)).expect("row bonus");
        assert!(known.spells(&bonus));
        assert!(!needed.spells(&bonus));
    }
    let owned = answer.heap().cells.len();
    let trace = answer.trace(doubled).expect("explain repeated rows");
    for row in [1, 2] {
        let path = bonus_path(row);
        assert!(trace.iter().any(|step| {
            step.member_root
                && step.instance == path[..2]
                && step
                    .origins
                    .iter()
                    .any(|origin| origin.declaration == "bonus")
        }));
    }
    if usize::BITS == 32 {
        assert_eq!(answer.heap().cells.len(), owned);
    }
    // A count of 2^32 must keep both rows, even on a 32-bit target.
    let Some(Outcome::Val(kept)) = answer.outcome_at(&[Segment::Member("kept".into())]) else {
        panic!("expected retained row count")
    };
    assert_eq!(
        small_integer(&num_of(answer.heap(), kept).expect("row count")),
        Some(2)
    );
    let Some(Outcome::Val(total)) = answer.outcome_at(&[Segment::Member("bonuses".into())]) else {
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
    pub extern "C" fn run_smoke(large: bool) {
        ARTIFACT.with_borrow(|bytes| {
            if large {
                super::verify_large(bytes);
            } else {
                super::verify(bytes);
            }
        });
    }
}
