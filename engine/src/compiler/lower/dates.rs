//! A date is a duration from the UTC origin. Keep date typing through
//! emission so treating a duration as a date requires an explicit origin.
use super::{from_u128, ratio, Elem, Form, Graph, Meas, Op, Span};
use crate::runtime::math::rationals::from_i64;

pub(super) fn duration() -> Elem {
    Elem::Measure(Meas::Dimension(vec![(0, 1)]))
}

impl Graph {
    pub(super) fn duration_unit(&mut self, d: usize, at: &Span, unit: usize) -> usize {
        let receiver = self.push(at, Form::SelfInstance(d), vec![]);
        self.push(at, Form::Unit(unit), vec![receiver])
    }

    pub(super) fn date(&mut self, d: usize, at: &Span, micros: u64) -> usize {
        let seconds = ratio(false, from_u128(micros.into()), from_u128(1_000_000));
        let n = self.push(at, Form::Number(seconds), vec![]);
        let unit = self.duration_unit(d, at, 0);
        self.push(at, Form::Date, vec![n, unit])
    }

    pub(super) fn guard_shift(&mut self, i: usize, d: usize, op: Op, time: bool) {
        let at = self.nodes[i].at.clone();
        let args = std::mem::take(&mut self.nodes[i].parts);
        let raw = self.push(&at, Form::Shift(op), args);
        let parts = self.checked_date_parts(d, &at, raw, time);
        self.nodes[i].form = Form::Choose;
        self.nodes[i].parts = parts;
    }
    pub(super) fn checked_date_parts(
        &mut self,
        d: usize,
        at: &Span,
        raw: usize,
        time: bool,
    ) -> Vec<usize> {
        let mut parts = vec![raw];
        for (invalid, goal) in self.date_checks(d, at, raw, time) {
            let failure = self.push(at, Form::Violation(goal, raw), vec![raw]);
            parts.extend([invalid, failure]);
        }
        parts
    }

    pub(super) fn date_checks(
        &mut self,
        d: usize,
        at: &Span,
        raw: usize,
        time: bool,
    ) -> [(usize, usize); 2] {
        let micros = self.duration_unit(d, at, 1);
        let n = self.push(at, Form::DateCount, vec![raw, micros]);
        let zero = self.push(at, Form::Number(from_i64(0)), vec![]);
        let one = self.push(at, Form::Number(from_i64(1)), vec![]);
        let end = self.push(
            at,
            Form::Number(from_i64(if time {
                172_800_000_000
            } else {
                crate::compiler::resolve::END as i64
            })),
            vec![],
        );
        let rem = self.push(at, Form::Primitive(Op::Mod), vec![n, one]);
        let fractional = self.push(at, Form::Primitive(Op::Is), vec![rem, zero]);
        let (op, lower) = if time {
            (
                Op::Le,
                self.push(at, Form::Number(from_i64(-86_400_000_000)), vec![]),
            )
        } else {
            (Op::Lt, zero)
        };
        let fractional = self.push(at, Form::Primitive(Op::Not), vec![fractional]);
        let before = self.push(at, Form::Primitive(op), vec![n, lower]);
        let after = self.push(at, Form::Primitive(Op::Ge), vec![n, end]);
        let invalid = self.push(
            at,
            Form::Junction(crate::compiler::parsing::LogicalConnective::Or),
            vec![before, after],
        );
        [
            (
                invalid,
                if time {
                    crate::runtime::goal::TIME_RANGE
                } else {
                    crate::runtime::goal::DATE_RANGE
                },
            ),
            (fractional, crate::runtime::goal::WHOLE_MICROSECONDS),
        ]
    }
}
