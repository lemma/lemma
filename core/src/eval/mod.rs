//! Evaluation: the heap of values, the outcomes and the memo of places.

/// A step that gives the outcome the Lean rule gives, which is none for a case no typed program
/// reaches: that is a bug, named by the text.
macro_rules! done_or_bug {
    ($reads:expr, $outcome:expr, $case:literal) => {
        match $outcome {
            Some(o) => crate::eval::outcome::Stepped::Done($reads, o),
            None => panic!(concat!("BUG: no rule applies: ", $case)),
        }
    };
}

pub mod cells;
pub mod context;
pub mod copies;
pub mod given;
pub mod heap;
pub mod intake;
pub mod keyed;
pub mod lists;
pub mod machine;
pub mod orders;
pub mod outcome;
pub mod outcomes;
pub mod reads;
pub mod request;
pub mod stacks;
pub mod steps;
pub mod steps_lists;
pub mod units;

use crate::eval::context::Ctx;
use crate::eval::heap::Heap;
use crate::eval::outcome::{Memo, Place};

/// `eval`: the answer for the root places (Lean `Functions.eval`).
pub fn eval(ctx: &Ctx, heap: &mut Heap) -> Memo {
    let roots = ctx.root_places(heap);
    let mut memo = Memo::new();
    machine::run(ctx, heap, &mut memo, &roots, false);
    memo
}

/// `sweep`: the answer for the swept places (Lean `Functions.sweep`).
pub fn sweep(ctx: &Ctx, heap: &mut Heap) -> Memo {
    let roots = ctx.root_places(heap);
    let mut memo = Memo::new();
    machine::run(ctx, heap, &mut memo, &roots, true);
    memo
}

/// `explain`: the answer for a place with its reads (Lean `Functions.explain`).
pub fn explain(ctx: &Ctx, heap: &mut Heap, place: Place) -> Memo {
    let mut memo = Memo::new();
    machine::run_place(ctx, heap, &mut memo, place);
    memo
}

/// `intake`: whether a request is accepted by a plan (Lean `Functions.intake`).
pub fn intake(ctx: &Ctx, heap: &mut Heap, rows_limit: usize) -> bool {
    intake::intake(ctx, heap, rows_limit)
}

#[cfg(test)]
mod tests;
