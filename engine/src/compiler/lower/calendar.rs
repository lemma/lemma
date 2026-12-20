//! Gregorian arithmetic on local calendar days. Number months from March of year zero
//! so that a leap day always ends the last month of a computational year.
use super::{units::Unit, Error, Form, Graph, Op, Scope, Span};
use crate::compiler::parsing::{CalendarPeriodUnit, DateCalendarKind};
use crate::runtime::math::rationals::from_i64;

pub(super) struct Calendar<'a> {
    g: &'a mut Graph,
    d: usize,
    at: Span,
    next: usize,
    application: usize,
    offset: Option<usize>,
}
struct Civil {
    month: usize,
    day: usize,
    clock: usize,
}

impl Graph {
    pub(super) fn calendar_scale(name: &str) -> Option<(bool, i64)> {
        let scale = match name {
            "month" | "second" | "microsecond" => 1,
            "year" => 12,
            "week" => 604800,
            "day" => 86400,
            "hour" => 3600,
            "minute" => 60,
            _ => return None,
        };
        Some((matches!(name, "month" | "year"), scale))
    }

    pub(super) fn calendar_unit(&mut self, d: usize, name: &str, at: &Span) -> Option<usize> {
        let (months, scale) = Self::calendar_scale(name)?;
        let base = if months {
            self.month_unit(d, at)
        } else {
            self.duration_unit(d, at, usize::from(name == "microsecond"))
        };
        if scale == 1 {
            return Some(base);
        }
        let n = self.push(at, Form::Number(from_i64(scale)), vec![]);
        Some(self.push(at, Form::Primitive(Op::Mul), vec![n, base]))
    }
    pub(super) fn month_unit(&mut self, d: usize, at: &Span) -> usize {
        let measure = *self.measures.month.get_or_insert_with(|| {
            self.measures.spans.push(at.clone());
            self.measures.spans.len()
        });
        let unit = if let Some(&(_, u)) = self
            .measures
            .tables
            .get(&d)
            .into_iter()
            .flatten()
            .find(|(name, u)| name == "month" && u.measure == measure)
        {
            u
        } else {
            let one = from_i64(1);
            let size = self.push(at, Form::Number(one.clone()), vec![]);
            self.measures.constants.insert(size, one);
            let u = Unit {
                measure,
                label: self
                    .measures
                    .tables
                    .values()
                    .flatten()
                    .find(|(name, u)| name == "month" && u.measure == measure)
                    .map_or(0, |(_, u)| u.label),
                size,
            };
            self.measures
                .tables
                .entry(d)
                .or_default()
                .push(("month".into(), u));
            u
        };
        let receiver = self.push(at, Form::SelfInstance(d), vec![]);
        self.push(at, Form::NamedUnit(unit), vec![receiver])
    }
}
impl<'a> Calendar<'a> {
    // Keep shared civil arithmetic in the callee. Its only inputs are
    // arguments evaluated in the calling frame, including any row binders.
    pub(super) fn new<'s>(
        g: &'a mut Graph,
        caller: usize,
        i: usize,
        scopes: &mut Vec<Scope<'s>>,
        spec: &'s crate::compiler::parsing::LemmaSpec,
    ) -> Result<Self, Error> {
        let mut args = g.nodes[i].parts.clone();
        let offset = g.clock_offsets.get(&args[0]).copied().map(|value| {
            let label = args.len();
            args.push(value);
            label
        });
        let mut calendar = Self::with_inputs(g, caller, i, scopes, spec, args)?;
        calendar.offset = offset;
        Ok(calendar)
    }

    pub(super) fn with_inputs<'s>(
        g: &'a mut Graph,
        caller: usize,
        i: usize,
        scopes: &mut Vec<Scope<'s>>,
        spec: &'s crate::compiler::parsing::LemmaSpec,
        args: Vec<usize>,
    ) -> Result<Self, Error> {
        let at = g.nodes[i].at.clone();
        let d = scopes.len();
        scopes.push(Scope::new(
            spec,
            None,
            None,
            &at,
            Some(caller),
            scopes[caller].key,
        )?);
        let next = args.len();
        for (label, &arg) in args.iter().enumerate() {
            g.bindings.insert((d, label), arg);
            let input = g.push(&at, Form::Argument((d, label)), vec![]);
            g.member(d, label, format!("#input{label}"), input);
        }
        let app = 2 * scopes[caller].labels.len() + g.nodes.len();
        let application = g.push(&at, Form::Application(d, app, (0..next).collect()), args);
        Ok(Self {
            g,
            d,
            at,
            next,
            application,
            offset: None,
        })
    }
    fn input(&mut self, label: usize) -> usize {
        self.g.push(&self.at, Form::Name((self.d, label)), vec![])
    }
    fn finish(&mut self, i: usize, result: usize) {
        self.g.member(self.d, self.next, "#result".into(), result);
        self.g.nodes[i].form = Form::Projection((self.d, self.next));
        self.g.nodes[i].parts = vec![self.application];
    }
    fn save(&mut self, id: usize) -> usize {
        let label = self.next;
        self.next += 1;
        self.g
            .member(self.d, label, format!("#calendar{label}"), id);
        self.g.push(&self.at, Form::Name((self.d, label)), vec![])
    }
    fn n(&mut self, n: i64) -> usize {
        self.g.push(&self.at, Form::Number(from_i64(n)), vec![])
    }
    fn op(&mut self, op: Op, a: usize, b: usize) -> usize {
        self.g.push(&self.at, Form::Primitive(op), vec![a, b])
    }
    fn by(&mut self, op: Op, a: usize, b: i64) -> usize {
        let n = self.n(b);
        self.op(op, a, n)
    }
    fn div(&mut self, a: usize, b: i64) -> usize {
        let x = self.by(Op::Div, a, b);
        self.g.push(&self.at, Form::Primitive(Op::Floor), vec![x])
    }
    fn seconds(&mut self, x: usize) -> usize {
        let unit = self.g.duration_unit(self.d, &self.at, 0);
        let id = self.g.push(&self.at, Form::DateCount, vec![x, unit]);
        let local = if let Some(label) = self.offset {
            let delta = self.input(label);
            self.op(Op::Add, id, delta)
        } else {
            id
        };
        self.save(local)
    }
    fn days(&mut self, x: usize) -> (usize, usize) {
        let t = self.seconds(x);
        let day = self.div(t, 86400);
        (self.save(day), t)
    }
    fn civil(&mut self, x: usize) -> Civil {
        let (days, t) = self.days(x);
        let midnight = self.by(Op::Mul, days, 86400);
        let clock = self.op(Op::Sub, t, midnight);
        let z = self.by(Op::Add, days, 306);
        let era = self.div(z, 146097);
        let era = self.save(era);
        let whole = self.by(Op::Mul, era, 146097);
        let doe = self.op(Op::Sub, z, whole);
        let doe = self.save(doe);
        let mut adjusted = doe;
        for (op, n) in [(Op::Sub, 1460), (Op::Add, 36524), (Op::Sub, 146096)] {
            let a = self.div(doe, n);
            adjusted = self.op(op, adjusted, a);
        }
        let yoe = self.div(adjusted, 365);
        let yoe = self.save(yoe);
        let years = self.by(Op::Mul, yoe, 365);
        let fourth = self.div(yoe, 4);
        let century = self.div(yoe, 100);
        let y = self.op(Op::Add, years, fourth);
        let y = self.op(Op::Sub, y, century);
        let doy = self.op(Op::Sub, doe, y);
        let doy = self.save(doy);
        let m = self.by(Op::Mul, doy, 5);
        let m = self.by(Op::Add, m, 2);
        let m = self.div(m, 153);
        let m = self.save(m);
        let prior = self.prior(m);
        let day = self.op(Op::Sub, doy, prior);
        let centuries = self.by(Op::Mul, era, 4800);
        let months = self.by(Op::Mul, yoe, 12);
        let base = self.op(Op::Add, centuries, months);
        let month = self.op(Op::Add, base, m);
        Civil {
            month: self.save(month),
            day,
            clock,
        }
    }
    fn prior(&mut self, m: usize) -> usize {
        let days = self.by(Op::Mul, m, 153);
        let days = self.by(Op::Add, days, 2);
        self.div(days, 5)
    }
    fn start(&mut self, month: usize) -> usize {
        let year = self.div(month, 12);
        let year = self.save(year);
        let full = self.by(Op::Mul, year, 12);
        let rem = self.op(Op::Sub, month, full);
        let prior = self.prior(rem);
        let mut days = self.by(Op::Mul, year, 365);
        for (op, n) in [(Op::Add, 4), (Op::Sub, 100), (Op::Add, 400)] {
            let leap = self.div(year, n);
            days = self.op(op, days, leap);
        }
        let days = self.op(Op::Add, days, prior);
        let days = self.by(Op::Sub, days, 306);
        self.save(days)
    }
    fn shifted(&mut self, c: &Civil, n: usize) -> usize {
        let month = self.op(Op::Add, c.month, n);
        let month = self.save(month);
        let next = self.by(Op::Add, month, 1);
        let start = self.start(month);
        let stop = self.start(next);
        let last = self.by(Op::Sub, stop, 1);
        let target = self.op(Op::Add, start, c.day);
        let clip = self.op(Op::Gt, target, last);
        let day = self
            .g
            .push(&self.at, Form::Choose, vec![target, clip, last]);
        let secs = self.by(Op::Mul, day, 86400);
        let local = self.op(Op::Add, secs, c.clock);
        let instant = if let Some(label) = self.offset {
            let delta = self.input(label);
            self.op(Op::Sub, local, delta)
        } else {
            local
        };
        let second = self.g.duration_unit(self.d, &self.at, 0);
        let raw = self.g.push(&self.at, Form::Date, vec![instant, second]);
        self.save(raw)
    }
    pub(super) fn span(&mut self) -> usize {
        let value = self.input(0);
        let [lower, upper] = self.g.range_bounds(&self.at, value);
        let first = self.civil(lower);
        let last = self.civil(upper);
        let n = self.op(Op::Sub, last.month, first.month);
        let n = self.save(n);
        let candidate = self.shifted(&first, n);
        let over = self.op(Op::Gt, candidate, upper);
        let previous = self.by(Op::Sub, n, 1);
        let count = self.g.push(&self.at, Form::Choose, vec![n, over, previous]);
        let month = self.g.month_unit(self.d, &self.at);
        let result = self.op(Op::Mul, count, month);
        self.g.member(self.d, self.next, "#result".into(), result);
        self.g.push(
            &self.at,
            Form::Projection((self.d, self.next)),
            vec![self.application],
        )
    }
    pub(super) fn shift(&mut self, i: usize, op: Op) {
        let x = self.input(0);
        let months = self.input(1);
        let month = self.g.month_unit(self.d, &self.at);
        let n = self.op(Op::Div, months, month);
        let n = self.save(n);
        let rem = self.by(Op::Mod, n, 1);
        let whole = self.by(Op::Is, rem, 0);
        let fractional = self.g.push(&self.at, Form::Primitive(Op::Not), vec![whole]);
        let delta = if matches!(op, Op::Sub) {
            self.by(Op::Mul, n, -1)
        } else {
            n
        };
        let c = self.civil(x);
        let raw = self.shifted(&c, delta);
        let mut parts = self.g.checked_date_parts(self.d, &self.at, raw, false);
        let fail = self.g.push(
            &self.at,
            Form::Violation(crate::runtime::goal::MONTHS_WHOLE, raw),
            vec![n],
        );
        parts.extend([fractional, fail]);
        let result = self.g.push(&self.at, Form::Choose, parts);
        self.finish(i, result);
    }
    fn period(&mut self, x: usize, unit: CalendarPeriodUnit) -> usize {
        match unit {
            CalendarPeriodUnit::Week => {
                let (day, _) = self.days(x);
                self.div(day, 7)
            }
            CalendarPeriodUnit::Month => self.civil(x).month,
            CalendarPeriodUnit::Year => {
                let m = self.civil(x).month;
                let jan = self.by(Op::Add, m, 2);
                self.div(jan, 12)
            }
        }
    }
    pub(super) fn membership(
        &mut self,
        i: usize,
        kind: DateCalendarKind,
        unit: CalendarPeriodUnit,
    ) {
        let now = self.input(0);
        let tested = self.input(1);
        let current = self.period(now, unit);
        let target = match kind {
            DateCalendarKind::Past => self.by(Op::Sub, current, 1),
            DateCalendarKind::Future => self.by(Op::Add, current, 1),
            _ => current,
        };
        let value = self.period(tested, unit);
        let test = self.op(Op::Is, value, target);
        let result = if matches!(kind, DateCalendarKind::NotIn) {
            self.g.push(&self.at, Form::Primitive(Op::Not), vec![test])
        } else {
            test
        };
        self.finish(i, result);
    }
}
