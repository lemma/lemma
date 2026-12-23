//! Units: the product of the sizes of units to their exponents, the
//! value of a unit and of a supplied amount, the size of a unit. Lean `unitProduct`,
//! `suppliedProduct`, `unitOut`, `suppliedOut`, `sizeOut`, `sizePlaces`.

use crate::eval::cells::{instance_of_value, try_num_of, FrameBuffer};
use crate::eval::context::Ctx;
use crate::eval::heap::{number_draft, Draft, Heap, MeasDraft, Requirement};
use crate::eval::outcome::{Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::{raise, try_raise_limit, try_raise_scale, try_strict, Strict};
use crate::eval::reads::{try_gather, Gathered};
use crate::eval::storage::{Stop, Storage};
use crate::ir::syntax::Op;
use crate::math::rationals::{self, Exact, Rational};
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::typing::Slot;

/// The product of the sizes, or the primitive that fails first (its cause is `beyondExact`).
pub enum Product {
    Done(Rational),
    Fails(Op),
}

/// The product of the sizes of units to their exponents, from the accumulator, in the order of
/// the factors: Lean `unitProduct`. Every size is greater than zero.
fn try_unit_product<M: TableBuffer<u32>>(
    host: &mut M,
    mut acc: Rational,
    sizes: &[Rational],
    exponents: &[i64],
) -> Result<Product, Stop> {
    let mut i = 0;
    loop {
        if i >= sizes.len() {
            return Ok(Product::Done(acc));
        }
        let exponent = rationals::from_i64(exponents[i]);
        let power = match rationals::try_power(host, &sizes[i], &exponent)? {
            Exact::TooLarge => return Ok(Product::Fails(Op::Pow)),
            Exact::Value(p) => p,
        };
        acc = match rationals::try_product(host, &acc, &power, false)? {
            Exact::TooLarge => return Ok(Product::Fails(Op::Mul)),
            Exact::Value(next) => next,
        };
        i += 1;
    }
}

/// The supplied number is scaled only after all unit factors succeed.
fn try_supplied_product<M: TableBuffer<u32>>(
    host: &mut M,
    n: &Rational,
    sizes: &[Rational],
    exponents: &[i64],
) -> Result<Product, Stop> {
    match try_unit_product(host, rationals::one(), sizes, exponents)? {
        Product::Fails(op) => Ok(Product::Fails(op)),
        Product::Done(p) => match rationals::try_product(host, n, &p, false)? {
            Exact::Value(x) => Ok(Product::Done(x)),
            Exact::TooLarge => Ok(Product::Fails(Op::Mul)),
        },
    }
}

/// The sizes that values are, when there are as many as exponents and each is greater than zero.
fn try_sizes_of<M: TableBuffer<Rational> + TableBuffer<u32>>(
    heap: &Heap,
    vs: &[usize],
    count: usize,
    host: &mut M,
) -> Result<Option<Vec<Rational>>, Stop> {
    if vs.len() != count {
        return Ok(None);
    }
    let mut sizes = host.fresh(count)?;
    let mut i = 0;
    loop {
        if i >= vs.len() {
            return Ok(Some(sizes));
        }
        let q = match try_num_of(heap, vs[i], host)? {
            Some(q) => q,
            None => return Ok(None),
        };
        if rationals::is_zero(&q) || rationals::is_negative(&q) {
            return Ok(None);
        }
        sizes.push(q);
        i += 1;
    }
}

pub(super) trait AmountBuffer: TableBuffer<u32> + TableBuffer<Rational> {
    fn amount(
        &mut self,
        heap: &mut Heap,
        value: &Rational,
        measure: MeasDraft,
    ) -> Result<usize, Stop>;
    fn limit(&mut self, ctx: Ctx, heap: &mut Heap, frame: usize, op: Op) -> Result<Outcome, Stop>;
}

impl AmountBuffer for Direct {
    fn amount(
        &mut self,
        heap: &mut Heap,
        value: &Rational,
        measure: MeasDraft,
    ) -> Result<usize, Stop> {
        Ok(heap.intern(Draft::Amount(number_draft(value), measure)))
    }

    fn limit(&mut self, ctx: Ctx, heap: &mut Heap, frame: usize, op: Op) -> Result<Outcome, Stop> {
        Ok(raise(ctx, heap, frame, Requirement::WithinExactLimit(op)))
    }
}

impl<M: Storage> AmountBuffer for M {
    fn amount(
        &mut self,
        heap: &mut Heap,
        value: &Rational,
        measure: MeasDraft,
    ) -> Result<usize, Stop> {
        heap.try_amount(value, measure, self)
    }

    fn limit(&mut self, ctx: Ctx, heap: &mut Heap, frame: usize, op: Op) -> Result<Outcome, Stop> {
        try_raise_limit(ctx, heap, frame, op, self)
    }
}

/// Unit expressions use the product itself. Supplied amounts scale it by
/// the input and have a ratio measure when there are no unit factors.
pub(super) struct Conversion<'a> {
    pub supplied: Option<&'a Rational>,
    pub exponents: &'a [i64],
    pub dimension: &'a [(usize, i64)],
}

pub(crate) fn try_calculate<M: TableBuffer<u32>>(
    host: &mut M,
    supplied: Option<&Rational>,
    sizes: &[Rational],
    exponents: &[i64],
) -> Result<Product, Stop> {
    match supplied {
        None => try_unit_product(host, rationals::one(), sizes, exponents),
        Some(n) => try_supplied_product(host, n, sizes, exponents),
    }
}

pub(super) fn try_convert<M: AmountBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    conversion: Conversion,
    vs: &[usize],
    host: &mut M,
) -> Result<Option<Outcome>, Stop> {
    let exponents = conversion.exponents;
    let Some(sizes) = try_sizes_of(heap, vs, exponents.len(), host)? else {
        return Ok(None);
    };
    let product = try_calculate(host, conversion.supplied, &sizes, exponents)?;
    let out = match product {
        Product::Done(p) => {
            if conversion.supplied.is_some() && exponents.is_empty() {
                return Ok(Some(Outcome::Val(host.amount(
                    heap,
                    &p,
                    MeasDraft::Ratio,
                )?)));
            }
            Outcome::Val(host.amount(heap, &p, MeasDraft::Dimension(conversion.dimension))?)
        }
        Product::Fails(op) => host.limit(ctx, heap, frame, op)?,
    };
    Ok(Some(out))
}

fn direct_conversion(result: Result<Option<Outcome>, Stop>) -> Option<Outcome> {
    match result {
        Ok(outcome) => outcome,
        Err(_) => panic!("BUG: a direct unit conversion fits its operands"),
    }
}

/// The product of the unit sizes in the requested dimension.
pub fn unit_out(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    exponents: &[i64],
    dimension: &[(usize, i64)],
    vs: &[usize],
) -> Option<Outcome> {
    direct_conversion(try_convert(
        ctx,
        heap,
        frame,
        Conversion {
            supplied: None,
            exponents,
            dimension,
        },
        vs,
        &mut Direct,
    ))
}

/// A supplied number scaled by the product of the unit sizes.
pub fn supplied_out(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    n: &Rational,
    exponents: &[i64],
    dimension: &[(usize, i64)],
    vs: &[usize],
) -> Option<Outcome> {
    direct_conversion(try_convert(
        ctx,
        heap,
        frame,
        Conversion {
            supplied: Some(n),
            exponents,
            dimension,
        },
        vs,
        &mut Direct,
    ))
}

pub(super) trait SizeBuffer: TableBuffer<u32> + TableBuffer<Place> {
    fn raise_scale(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        measure: usize,
        unit: usize,
        value: Rational,
    ) -> Result<Outcome, Stop>;
}

impl SizeBuffer for Direct {
    fn raise_scale(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        measure: usize,
        unit: usize,
        value: Rational,
    ) -> Result<Outcome, Stop> {
        Ok(raise(
            ctx,
            heap,
            frame,
            Requirement::ScalePositive(measure, unit, value),
        ))
    }
}

impl<M: Storage> SizeBuffer for M {
    fn raise_scale(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        measure: usize,
        unit: usize,
        value: Rational,
    ) -> Result<Outcome, Stop> {
        try_raise_scale(ctx, heap, frame, measure, unit, &value, self)
    }
}

/// The size of a unit in an instance, from the outcome of its table row.
pub(super) fn size_out<M: SizeBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    measure: usize,
    unit: usize,
    outcome: &Outcome,
    host: &mut M,
) -> Result<Option<Outcome>, Stop> {
    match outcome {
        Outcome::Violation(v) => Ok(Some(Outcome::Violation(*v))),
        Outcome::Val(v) => match try_num_of(heap, *v, host)? {
            Some(q) => {
                if rationals::is_zero(&q) || rationals::is_negative(&q) {
                    Ok(Some(host.raise_scale(ctx, heap, frame, measure, unit, q)?))
                } else {
                    Ok(Some(Outcome::Val(*v)))
                }
            }
            None => Ok(None),
        },
    }
}

pub(super) struct UnitTerms<'a> {
    pub frame: usize,
    pub supplied: Option<&'a Rational>,
    pub names: &'a [(usize, usize)],
    pub exponents: &'a [i64],
    pub measures: &'a [(usize, i64)],
}

pub(super) fn append_operands<T: Copy, M: Slot<T>>(
    host: &mut M,
    mut row: Vec<T>,
    sizes: &[T],
) -> Result<Vec<T>, Stop> {
    let mut i = 0;
    while i < sizes.len() {
        host.store(&mut row, sizes[i])?;
        i += 1;
    }
    Ok(row)
}

fn finish_values<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    terms: UnitTerms,
    vs: &[usize],
    host: &mut M,
) -> Result<Outcome, Stop> {
    let dimension = ctx.try_factors_dimension_narrow(terms.measures, host)?;
    let conversion = Conversion {
        supplied: terms.supplied,
        exponents: terms.exponents,
        dimension: &dimension,
    };
    let sizes = &vs[terms.names.len()..];
    match try_convert(ctx, heap, terms.frame, conversion, sizes, host)? {
        Some(o) => Ok(o),
        None => panic!("BUG: a unit has the sizes of its units"),
    }
}

/// A missing size suspends before either operand buffer is extended.
/// The strict merge retains the operands before the size reads.
pub(super) fn try_finish_unit<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    terms: UnitTerms,
    reads: Vec<Place>,
    os: Vec<Outcome>,
    host: &mut M,
) -> Result<Stepped, Stop> {
    let sizes = try_size_places(ctx, heap, terms.names, &os, host)?;
    let os_sizes = match try_gather(memo, &sizes, host)? {
        Gathered::Need(p) => return Ok(Stepped::Need(p, 0)),
        Gathered::Got(x) => x,
    };
    let reads = append_operands(host, reads, &sizes)?;
    let all = append_operands(host, os, &os_sizes)?;
    let result = match try_strict(heap, &all, host)? {
        Strict::Violation(o) => o,
        Strict::Values(vs) => finish_values(ctx, heap, terms, &vs, host)?,
    };
    Ok(Stepped::Done(reads, result))
}

/// The place of the size of a unit, in the instance that an outcome is, if it is one.
fn size_place<M: FrameBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    name: (usize, usize),
    o: &Outcome,
    host: &mut M,
) -> Result<Option<Place>, Stop> {
    Ok(match o {
        Outcome::Val(v) => match instance_of_value(heap, *v) {
            Some(j) => {
                let frame = host.frame(heap, j, None)?;
                Some(Place {
                    frame,
                    expr: ctx.size_of_expr(name.0, name.1),
                })
            }
            None => None,
        },
        Outcome::Violation(_) => None,
    })
}

/// The places of the sizes of the units named, in the instances that are values among the
/// outcomes of the operands, in order: Lean `sizePlaces`.
pub fn size_places(
    ctx: Ctx,
    heap: &mut Heap,
    names: &[(usize, usize)],
    os: &[Outcome],
) -> Vec<Place> {
    match try_size_places(ctx, heap, names, os, &mut Direct) {
        Ok(places) => places,
        Err(_) => panic!("BUG: direct size places fit the operand and heap bounds"),
    }
}

pub(super) fn try_size_places<M: FrameBuffer + TableBuffer<Place>>(
    ctx: Ctx,
    heap: &mut Heap,
    names: &[(usize, usize)],
    os: &[Outcome],
    host: &mut M,
) -> Result<Vec<Place>, Stop> {
    let mut places = host.fresh(names.len())?;
    let mut i = 0;
    while i < names.len() && i < os.len() {
        if let Some(p) = size_place(ctx, heap, names[i], &os[i], host)? {
            places.push(p);
        }
        i += 1;
    }
    Ok(places)
}

/// Whether a frame is the size frame of its instance: no binder and no owner (Lean
/// `Φ = Φ.instance.sizeFrame`).
pub fn is_size_frame(heap: &Heap, frame: usize) -> bool {
    crate::eval::cells::frame_is_bare(heap, frame)
        && crate::eval::cells::frame_owner(heap, frame).is_none()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::storage::Reservations;

    #[test]
    fn reading_unit_sizes_reserves_once_and_stops_before_later_operands() {
        use crate::eval::cells::value_num;
        use crate::math::naturals::power_of_two;

        let mut heap = Heap::new();
        let size = rationals::whole(false, power_of_two(130));
        let large = value_num(&mut heap, size.clone());
        let zero = value_num(&mut heap, rationals::zero());
        let negative = value_num(&mut heap, rationals::from_i64(-1));
        let flag = heap.intern(Draft::Bool(true));
        let mut host = Reservations {
            sizes: vec![23],
            grants: usize::MAX,
        };
        assert!(try_sizes_of(&heap, &[large], 2, &mut host)
            .unwrap()
            .is_none());
        assert_eq!(host.sizes, [23]);
        let result = try_sizes_of(&heap, &[large, large], 2, &mut host)
            .unwrap()
            .unwrap();
        assert_eq!(result.len(), 2);
        assert!(result.iter().all(|q| rationals::same(&size, q)));
        assert_eq!(host.sizes[1], 2);
        assert!(host.sizes.len() > 2);
        for grants in 1..host.sizes.len() {
            let mut denied = Reservations {
                sizes: vec![23],
                grants,
            };
            assert!(matches!(
                try_sizes_of(&heap, &[large, large], 2, &mut denied),
                Err(Stop::Refused)
            ));
            assert_eq!(denied.sizes, host.sizes[..=grants]);
        }
        for bad in [negative, zero, flag] {
            let mut stopped = Reservations {
                sizes: vec![23],
                grants: 2,
            };
            assert!(try_sizes_of(&heap, &[bad, large], 2, &mut stopped)
                .unwrap()
                .is_none());
            assert_eq!(stopped.sizes, [23, 2]);
        }
    }

    #[test]
    fn supplied_products_stop_at_the_first_overflow_or_denied_limb() {
        let two = rationals::from_i64(2);
        let three = rationals::from_i64(3);
        for (powers, expected) in [
            ([130, -130], Product::Done(three.clone())),
            ([32768, 0], Product::Fails(Op::Pow)),
            ([32767, 1], Product::Fails(Op::Mul)),
            ([32767, 0], Product::Fails(Op::Mul)),
        ] {
            let sizes = [two.clone(), two.clone()];
            let mut host = Reservations {
                sizes: vec![13],
                grants: usize::MAX,
            };
            let result = try_supplied_product(&mut host, &three, &sizes, &powers).unwrap();
            match (result, expected) {
                (Product::Done(a), Product::Done(b)) => assert!(rationals::same(&a, &b)),
                (Product::Fails(Op::Pow), Product::Fails(Op::Pow)) => {
                    let mut first = Reservations {
                        sizes: vec![13],
                        grants: usize::MAX,
                    };
                    assert!(matches!(
                        try_unit_product(&mut first, rationals::one(), &sizes[..1], &powers[..1]),
                        Ok(Product::Fails(Op::Pow))
                    ));
                    assert_eq!(host.sizes, first.sizes);
                }
                (Product::Fails(Op::Mul), Product::Fails(Op::Mul)) => {}
                _ => panic!("the amount must preserve the first failing primitive"),
            }
            assert!(host.sizes.len() > 1);
            for grants in 1..host.sizes.len() {
                let mut stopped = Reservations {
                    sizes: vec![13],
                    grants,
                };
                assert!(matches!(
                    try_supplied_product(&mut stopped, &three, &sizes, &powers),
                    Err(Stop::Refused)
                ));
                assert_eq!(stopped.sizes, host.sizes[..=grants]);
            }
        }
    }
}
