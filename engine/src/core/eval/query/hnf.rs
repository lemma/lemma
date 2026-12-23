//! The Hermite normal form of integer vectors, and whether an integer vector is in the integer
//! span of others (Lean `engine/verification/lean/Specification/Ir/Hnf.lean`, `hnf`, `member`).
//!
//! The vectors are the rows of a matrix. Column by column, Euclid on two rows gathers the greatest
//! common divisor of the column into one row, the pivot, and leaves the others zero there; the
//! pivot is made positive and the rows of the earlier pivots are reduced by it. Every operation is
//! a row operation of determinant 1 or -1, so the rows keep their integer span. A vector is in the
//! span iff reducing it by the pivots in column order leaves zero.
//!
//! The integers have any size. A sum, a product or a division needs room for the limbs of its
//! operands (`storage::room`); without it, the operation stops for the indices.

use crate::eval::storage::{self, Stop};
use crate::math::naturals::{self, Natural};
use crate::math::orders::Order;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;

/// An integer of any size: a sign and a magnitude, zero not negative.
#[derive(Clone)]
pub struct Integer {
    pub negative: bool,
    pub magnitude: Natural,
}

/// An integer of a sign and a magnitude, zero not negative.
fn signed(negative: bool, magnitude: Natural) -> Integer {
    if naturals::is_zero(&magnitude) {
        Integer {
            negative: false,
            magnitude,
        }
    } else {
        Integer {
            negative,
            magnitude,
        }
    }
}

/// The integer of a sign and a magnitude, zero not negative.
pub fn from_sign_magnitude(negative: bool, magnitude: Natural) -> Integer {
    signed(negative, magnitude)
}

/// Zero.
pub fn zero() -> Integer {
    signed(false, naturals::zero())
}

/// A machine integer as an integer.
pub fn from_i128(x: i128) -> Integer {
    if x < 0 {
        signed(true, naturals::from_u128((-(x + 1)) as u128 + 1))
    } else {
        signed(false, naturals::from_u128(x as u128))
    }
}

/// Whether an integer is zero.
pub fn is_zero(a: &Integer) -> bool {
    naturals::is_zero(&a.magnitude)
}

/// Whether an integer is below zero.
pub fn is_negative(a: &Integer) -> bool {
    a.negative
}

/// Whether two integers are equal.
pub fn same(a: &Integer, b: &Integer) -> bool {
    a.negative == b.negative && naturals::same(&a.magnitude, &b.magnitude)
}

/// The integer with the other sign.
pub fn negate(a: &Integer) -> Integer {
    match try_negate(&mut Direct, a) {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct sign reversal cannot refuse storage"),
    }
}

fn try_negate<M: TableBuffer<u32>>(host: &mut M, a: &Integer) -> Result<Integer, Stop> {
    Ok(signed(
        !a.negative,
        naturals::try_copy(host, &a.magnitude.limbs)?,
    ))
}

/// Room for the limbs of two operands: each at most an eighth of the indices there are.
fn operands_room(a: &Integer, b: &Integer) -> Result<(), Stop> {
    storage::room(naturals::limb_count(&a.magnitude))?;
    storage::room(naturals::limb_count(&b.magnitude))
}

/// The sum of two integers.
pub fn add(a: &Integer, b: &Integer) -> Result<Integer, Stop> {
    try_add(&mut Direct, a, b)
}

fn try_add<M: TableBuffer<u32>>(host: &mut M, a: &Integer, b: &Integer) -> Result<Integer, Stop> {
    operands_room(a, b)?;
    if a.negative == b.negative {
        Ok(signed(
            a.negative,
            naturals::try_add(host, &a.magnitude, &b.magnitude)?,
        ))
    } else {
        match naturals::compare(&a.magnitude, &b.magnitude) {
            Order::Less => Ok(signed(
                b.negative,
                naturals::try_subtract(host, &b.magnitude, &a.magnitude)?,
            )),
            Order::Equal => Ok(zero()),
            Order::Greater => Ok(signed(
                a.negative,
                naturals::try_subtract(host, &a.magnitude, &b.magnitude)?,
            )),
        }
    }
}

/// The difference of two integers.
pub fn subtract(a: &Integer, b: &Integer) -> Result<Integer, Stop> {
    try_subtract(&mut Direct, a, b)
}

fn try_subtract<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Integer,
    b: &Integer,
) -> Result<Integer, Stop> {
    let negative = try_negate(host, b)?;
    try_add(host, a, &negative)
}

/// Two signs differ (Aeneas has no model of `!=` on booleans).
fn opposite(a: bool, b: bool) -> bool {
    if a {
        !b
    } else {
        b
    }
}

/// The product of two integers.
pub fn multiply(a: &Integer, b: &Integer) -> Result<Integer, Stop> {
    try_multiply(&mut Direct, a, b)
}

fn try_multiply<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Integer,
    b: &Integer,
) -> Result<Integer, Stop> {
    operands_room(a, b)?;
    Ok(signed(
        opposite(a.negative, b.negative),
        naturals::try_multiply(host, &a.magnitude, &b.magnitude)?,
    ))
}

/// A quotient and a remainder of the Euclidean division: `a = quotient * b + remainder` with
/// `0 <= remainder < |b|` (Lean `Int.ediv`, `Int.emod`).
pub struct Division {
    pub quotient: Integer,
    pub remainder: Integer,
}

/// The Euclidean division of an integer by another, which is not zero.
pub fn divide(a: &Integer, b: &Integer) -> Result<Division, Stop> {
    try_divide(&mut Direct, a, b)
}

fn try_divide<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Integer,
    b: &Integer,
) -> Result<Division, Stop> {
    if is_zero(b) {
        panic!("BUG: an integer is divided by zero in the Hermite normal form");
    }
    operands_room(a, b)?;
    let division = naturals::try_divide(host, &a.magnitude, &b.magnitude)?;
    if !a.negative || naturals::is_zero(&division.remainder) {
        Ok(Division {
            quotient: signed(opposite(a.negative, b.negative), division.quotient),
            remainder: signed(false, division.remainder),
        })
    } else {
        let one = naturals::try_small(host, 1)?;
        let quotient = naturals::try_add(host, &division.quotient, &one)?;
        let remainder = naturals::try_subtract(host, &b.magnitude, &division.remainder)?;
        Ok(Division {
            quotient: signed(!b.negative, quotient),
            remainder: signed(false, remainder),
        })
    }
}

/// A row of a Hermite normal form and its pivot: the row is zero before the column of the pivot
/// and above zero at it.
#[derive(Clone)]
pub struct Pivot {
    pub column: usize,
    pub row: Vec<Integer>,
}

/// The row of `width` zeros.
fn zeros<M: TableBuffer<Integer>>(host: &mut M, width: usize) -> Result<Vec<Integer>, Stop> {
    let mut out = host.fresh(width)?;
    let mut i = 0;
    while i < width {
        out.push(zero());
        i += 1;
    }
    Ok(out)
}

fn difference_at<M: TableBuffer<Integer> + TableBuffer<u32>>(
    host: &mut M,
    a: &Integer,
    q: &Integer,
    b: &Integer,
) -> Result<Integer, Stop> {
    let p = try_multiply(host, q, b)?;
    try_subtract(host, a, &p)
}

/// The row `a - q * b` of `width` entries.
fn minus_multiple<M: TableBuffer<Integer> + TableBuffer<u32>>(
    host: &mut M,
    a: &[Integer],
    q: &Integer,
    b: &[Integer],
    width: usize,
) -> Result<Vec<Integer>, Stop> {
    if is_zero(q) {
        return copied(host, a, width);
    }
    let mut out = host.fresh(width)?;
    let mut i = 0;
    while i < width {
        let difference = difference_at(host, &a[i], q, &b[i])?;
        out.push(difference);
        i += 1;
    }
    Ok(out)
}

/// Copy the row and its nested limb buffers.
fn copied<M: TableBuffer<Integer> + TableBuffer<u32>>(
    host: &mut M,
    a: &[Integer],
    width: usize,
) -> Result<Vec<Integer>, Stop> {
    let mut out = host.fresh(width)?;
    let mut i = 0;
    while i < width {
        let magnitude = naturals::try_copy(host, &a[i].magnitude.limbs)?;
        out.push(Integer {
            negative: a[i].negative,
            magnitude,
        });
        i += 1;
    }
    Ok(out)
}

/// The row `-a` of `width` entries.
fn negated<M: TableBuffer<Integer> + TableBuffer<u32>>(
    host: &mut M,
    a: &[Integer],
    width: usize,
) -> Result<Vec<Integer>, Stop> {
    let mut out = host.fresh(width)?;
    let mut i = 0;
    while i < width {
        let negative = try_negate(host, &a[i])?;
        out.push(negative);
        i += 1;
    }
    Ok(out)
}

/// Euclid on two rows at a column: while the second is not zero there, the pair `(a, b)` becomes
/// `(b, a - q * b)` with `q` the Euclidean quotient of their entries in the column. The second is
/// then zero in the column, and the first is not, unless both were.
fn euclid<M: TableBuffer<Integer> + TableBuffer<u32>>(
    host: &mut M,
    mut a: Vec<Integer>,
    mut b: Vec<Integer>,
    column: usize,
    width: usize,
) -> Result<(Vec<Integer>, Vec<Integer>), Stop> {
    while !is_zero(&b[column]) {
        let q = try_divide(host, &a[column], &b[column])?.quotient;
        let r = minus_multiple(host, &a, &q, &b, width)?;
        a = b;
        b = r;
    }
    Ok((a, b))
}

fn reduce_pivot<M: TableBuffer<Integer> + TableBuffer<u32>>(
    host: &mut M,
    pivot: &Pivot,
    row: &[Integer],
    column: usize,
    width: usize,
) -> Result<Pivot, Stop> {
    let q = try_divide(host, &pivot.row[column], &row[column])?.quotient;
    Ok(Pivot {
        column: pivot.column,
        row: minus_multiple(host, &pivot.row, &q, row, width)?,
    })
}

/// The rows of the earlier pivots, each less the multiple of a new pivot at a column that leaves
/// its entry there at least zero and below the pivot.
fn reduced_above<M: TableBuffer<Integer> + TableBuffer<u32> + TableBuffer<Pivot>>(
    host: &mut M,
    done: &[Pivot],
    row: &[Integer],
    column: usize,
    width: usize,
) -> Result<Vec<Pivot>, Stop> {
    let mut out: Vec<Pivot> = host.fresh(done.len() + 1)?;
    let mut i = 0;
    while i < done.len() {
        let reduced = reduce_pivot(host, &done[i], row, column, width)?;
        out.push(reduced);
        i += 1;
    }
    Ok(out)
}

/// Panics unless a row has `width` entries.
fn check_width(row: &[Integer], width: usize) {
    if row.len() != width {
        panic!("BUG: a vector of the Hermite normal form has another width");
    }
}

fn copy_matrix<M: TableBuffer<Integer> + TableBuffer<u32> + TableBuffer<Vec<Integer>>>(
    host: &mut M,
    vectors: &[Vec<Integer>],
    width: usize,
) -> Result<Vec<Vec<Integer>>, Stop> {
    let mut rest: Vec<Vec<Integer>> = host.fresh(vectors.len())?;
    let mut i = 0;
    while i < vectors.len() {
        check_width(&vectors[i], width);
        let row = copied(host, &vectors[i], width)?;
        rest.push(row);
        i += 1;
    }
    Ok(rest)
}

fn reduce_column<
    M: TableBuffer<Integer> + TableBuffer<u32> + TableBuffer<Vec<Integer>> + TableBuffer<Pivot>,
>(
    host: &mut M,
    rest: &[Vec<Integer>],
    mut done: Vec<Pivot>,
    column: usize,
    width: usize,
) -> Result<(Vec<Pivot>, Vec<Vec<Integer>>), Stop> {
    let (acc, others) = gather(host, rest, column, width)?;
    if !is_zero(&acc[column]) {
        let row = if is_negative(&acc[column]) {
            negated(host, &acc, width)?
        } else {
            acc
        };
        done = reduced_above(host, &done, &row, column, width)?;
        done.push(Pivot { column, row });
    }
    Ok((done, others))
}

/// The Hermite normal form of vectors of `width` entries, without its zero rows: the pivots in
/// increasing columns, each row zero before its column and above zero at it, every other pivot
/// row at least zero and below the pivot in that column. Its rows have the integer span of the
/// vectors.
pub fn hnf(vectors: &[Vec<Integer>], width: usize) -> Result<Vec<Pivot>, Stop> {
    try_hnf(&mut Direct, vectors, width)
}

fn try_hnf<
    M: TableBuffer<Integer> + TableBuffer<u32> + TableBuffer<Vec<Integer>> + TableBuffer<Pivot>,
>(
    host: &mut M,
    vectors: &[Vec<Integer>],
    width: usize,
) -> Result<Vec<Pivot>, Stop> {
    let mut rest = copy_matrix(host, vectors, width)?;
    let mut done: Vec<Pivot> = Vec::new();
    let mut column = 0;
    while column < width {
        let (basis, others) = reduce_column(host, &rest, done, column, width)?;
        done = basis;
        rest = others;
        column += 1;
    }
    Ok(done)
}

fn gather_row<M: TableBuffer<Integer> + TableBuffer<u32>>(
    host: &mut M,
    acc: Vec<Integer>,
    source: &[Integer],
    column: usize,
    width: usize,
) -> Result<(Vec<Integer>, Vec<Integer>), Stop> {
    let row = copied(host, source, width)?;
    euclid(host, acc, row, column, width)
}

/// Euclid of the rows at a column, one after the other, into a row that starts as zeros: that
/// row, which holds the greatest common divisor of the column, and the other rows, zero there.
fn gather<M: TableBuffer<Integer> + TableBuffer<u32> + TableBuffer<Vec<Integer>>>(
    host: &mut M,
    rest: &[Vec<Integer>],
    column: usize,
    width: usize,
) -> Result<(Vec<Integer>, Vec<Vec<Integer>>), Stop> {
    let mut acc = zeros(host, width)?;
    let mut others: Vec<Vec<Integer>> = host.fresh(rest.len())?;
    let mut j = 0;
    while j < rest.len() {
        let (a, b) = gather_row(host, acc, &rest[j], column, width)?;
        acc = a;
        others.push(b);
        j += 1;
    }
    Ok((acc, others))
}

fn reduce_target<M: TableBuffer<Integer> + TableBuffer<u32>>(
    host: &mut M,
    y: Vec<Integer>,
    pivot: &Pivot,
    width: usize,
) -> Result<(Vec<Integer>, bool), Stop> {
    let column = pivot.column;
    let division = try_divide(host, &y[column], &pivot.row[column])?;
    if is_zero(&division.remainder) {
        let next = minus_multiple(host, &y, &division.quotient, &pivot.row, width)?;
        Ok((next, true))
    } else {
        Ok((y, false))
    }
}

fn is_zero_row(y: &[Integer], width: usize) -> bool {
    let mut all_zero = true;
    let mut j = 0;
    while all_zero && j < width {
        all_zero = is_zero(&y[j]);
        j += 1;
    }
    all_zero
}

/// Whether a vector of `width` entries is in the integer span of the rows of a Hermite normal
/// form: in column order, the entry at each pivot is a multiple of the pivot, and the vector less
/// those multiples of the rows is zero.
pub fn reduces(basis: &[Pivot], x: &[Integer], width: usize) -> Result<bool, Stop> {
    try_reduces(&mut Direct, basis, x, width)
}

fn try_reduces<M: TableBuffer<Integer> + TableBuffer<u32>>(
    host: &mut M,
    basis: &[Pivot],
    x: &[Integer],
    width: usize,
) -> Result<bool, Stop> {
    check_width(x, width);
    let mut y = copied(host, x, width)?;
    let mut divides = true;
    let mut i = 0;
    while divides && i < basis.len() {
        let (next, exact) = reduce_target(host, y, &basis[i], width)?;
        y = next;
        divides = exact;
        i += 1;
    }
    Ok(divides && is_zero_row(&y, width))
}

/// Whether an integer vector is in the integer span of a list of integer vectors of its width.
pub fn member(vectors: &[Vec<Integer>], x: &[Integer]) -> Result<bool, Stop> {
    try_member(&mut Direct, vectors, x)
}

pub(super) fn try_member<
    M: TableBuffer<Integer> + TableBuffer<u32> + TableBuffer<Vec<Integer>> + TableBuffer<Pivot>,
>(
    host: &mut M,
    vectors: &[Vec<Integer>],
    x: &[Integer],
) -> Result<bool, Stop> {
    let width = x.len();
    let basis = try_hnf(host, vectors, width)?;
    try_reduces(host, &basis, x, width)
}

#[cfg(test)]
mod tests {
    use super::{
        add, divide, from_i128, hnf, is_zero, member, multiply, same, subtract, Integer, Pivot,
    };

    fn int(x: i128) -> Integer {
        from_i128(x)
    }

    fn row(xs: &[i128]) -> Vec<Integer> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < xs.len() {
            out.push(int(xs[i]));
            i += 1;
        }
        out
    }

    fn rows(xss: &[&[i128]]) -> Vec<Vec<Integer>> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < xss.len() {
            out.push(row(xss[i]));
            i += 1;
        }
        out
    }

    fn same_row(a: &[Integer], b: &[Integer]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        let mut i = 0;
        while i < a.len() {
            if !same(&a[i], &b[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// The form has exactly these pivot columns and rows.
    fn assert_form(form: &[Pivot], columns: &[usize], expected: &[&[i128]]) {
        assert_eq!(form.len(), columns.len());
        assert_eq!(form.len(), expected.len());
        let mut i = 0;
        while i < form.len() {
            assert_eq!(form[i].column, columns[i]);
            assert!(same_row(&form[i].row, &row(expected[i])), "row {i}");
            i += 1;
        }
    }

    /// 2^100.
    fn big() -> Integer {
        let mut x = int(1);
        let mut i = 0;
        while i < 100 {
            x = multiply(&x, &int(2)).expect("the integers of a test have room");
            i += 1;
        }
        x
    }

    #[test]
    fn integer_arithmetic() {
        assert!(same(
            &add(&int(-7), &int(3)).expect("the integers of a test have room"),
            &int(-4)
        ));
        assert!(same(
            &add(&int(7), &int(-7)).expect("the integers of a test have room"),
            &int(0)
        ));
        assert!(is_zero(&int(0)));
        assert!(same(
            &subtract(&int(-7), &int(-9)).expect("the integers of a test have room"),
            &int(2)
        ));
        assert!(same(
            &multiply(&int(-3), &int(-4)).expect("the integers of a test have room"),
            &int(12)
        ));
        assert!(same(
            &multiply(&int(-3), &int(0)).expect("the integers of a test have room"),
            &int(0)
        ));
        assert!(
            !multiply(&int(-3), &int(0))
                .expect("the integers of a test have room")
                .negative
        );
        assert!(same(
            &from_i128(i128::MIN),
            &subtract(&from_i128(i128::MIN + 1), &int(1))
                .expect("the integers of a test have room")
        ));
        let cases: [(i128, i128); 8] = [
            (7, 2),
            (-7, 2),
            (7, -2),
            (-7, -2),
            (6, 3),
            (-6, 3),
            (6, -3),
            (-6, -3),
        ];
        let mut i = 0;
        while i < cases.len() {
            let (a, b) = cases[i];
            let d = divide(&int(a), &int(b)).expect("the integers of a test have room");
            let r = a.rem_euclid(b);
            assert!(same(&d.quotient, &int((a - r) / b)), "{a} / {b}");
            assert!(same(&d.remainder, &int(r)), "{a} % {b}");
            i += 1;
        }
    }

    #[test]
    #[should_panic(expected = "BUG: an integer is divided by zero")]
    fn divide_by_zero_is_a_bug() {
        divide(&int(1), &int(0)).expect("the integers of a test have room");
    }

    #[test]
    fn known_form_upper_triangular() {
        let vs = rows(&[&[3, 3, 1, 4], &[0, 1, 0, 0], &[0, 0, 19, 16], &[0, 0, 0, 3]]);
        assert_form(
            &hnf(&vs, 4).expect("the integers of a test have room"),
            &[0, 1, 2, 3],
            &[&[3, 0, 1, 1], &[0, 1, 0, 0], &[0, 0, 19, 1], &[0, 0, 0, 3]],
        );
    }

    #[test]
    fn known_form_of_mixed_rows() {
        // The lattice of (2, 4) and (4, 2): (4, 2) - 2 (2, 4) = (0, -6).
        let vs = rows(&[&[2, 4], &[4, 2]]);
        assert_form(
            &hnf(&vs, 2).expect("the integers of a test have room"),
            &[0, 1],
            &[&[2, 4], &[0, 6]],
        );
        // Rows that are not in column order, with a zero column and a skipped pivot.
        let vs = rows(&[&[0, 0, 4, 2], &[0, 0, 6, 1], &[0, 0, 0, 5]]);
        assert_form(
            &hnf(&vs, 4).expect("the integers of a test have room"),
            &[2, 3],
            &[&[0, 0, 2, 0], &[0, 0, 0, 1]],
        );
    }

    #[test]
    fn refusing_a_span_allocation_preserves_the_request_prefix() {
        use crate::eval::storage::Reservations;

        let vectors = rows(&[&[-2, -4], &[4, 2]]);
        for (target, expected) in [([-2, 2], true), ([2, 2], false)] {
            let input = row(&target);
            let found =
                Reservations::check_prefixes(|host| super::try_member(host, &vectors, &input));
            assert_eq!(found, expected);
        }
    }

    #[test]
    fn negative_entries() {
        let vs = rows(&[&[-4, 0], &[6, 0]]);
        assert_form(
            &hnf(&vs, 2).expect("the integers of a test have room"),
            &[0],
            &[&[2, 0]],
        );
        assert!(member(&vs, &row(&[-2, 0])).expect("the integers of a test have room"));
        assert!(member(&vs, &row(&[10, 0])).expect("the integers of a test have room"));
        assert!(!member(&vs, &row(&[1, 0])).expect("the integers of a test have room"));
        assert!(!member(&vs, &row(&[2, 1])).expect("the integers of a test have room"));
        let vs = rows(&[&[-3, -5]]);
        assert_form(
            &hnf(&vs, 2).expect("the integers of a test have room"),
            &[0],
            &[&[3, 5]],
        );
    }

    #[test]
    fn zero_vectors() {
        let vs = rows(&[&[0, 0], &[0, 0]]);
        assert_form(
            &hnf(&vs, 2).expect("the integers of a test have room"),
            &[],
            &[],
        );
        assert!(member(&vs, &row(&[0, 0])).expect("the integers of a test have room"));
        assert!(!member(&vs, &row(&[1, 0])).expect("the integers of a test have room"));
        assert!(!member(&vs, &row(&[0, -1])).expect("the integers of a test have room"));
        let none: Vec<Vec<Integer>> = Vec::new();
        assert!(member(&none, &row(&[0, 0, 0])).expect("the integers of a test have room"));
        assert!(!member(&none, &row(&[0, 0, 7])).expect("the integers of a test have room"));
        assert!(member(&none, &row(&[])).expect("the integers of a test have room"));
        let vs = rows(&[&[0, 0], &[0, 3], &[0, 0]]);
        assert_form(
            &hnf(&vs, 2).expect("the integers of a test have room"),
            &[1],
            &[&[0, 3]],
        );
    }

    #[test]
    fn duplicate_rows() {
        let vs = rows(&[&[3, 6], &[3, 6], &[3, 6]]);
        assert_form(
            &hnf(&vs, 2).expect("the integers of a test have room"),
            &[0],
            &[&[3, 6]],
        );
        assert!(member(&vs, &row(&[-6, -12])).expect("the integers of a test have room"));
        assert!(!member(&vs, &row(&[1, 2])).expect("the integers of a test have room"));
        assert!(!member(&vs, &row(&[3, 7])).expect("the integers of a test have room"));
    }

    #[test]
    fn integer_span_not_rational_span() {
        // `length` is in the rational span of `2 length`, not in the integer one.
        let vs = rows(&[&[2]]);
        assert!(!member(&vs, &row(&[1])).expect("the integers of a test have room"));
        assert!(member(&vs, &row(&[4])).expect("the integers of a test have room"));
        assert!(member(&vs, &row(&[0])).expect("the integers of a test have room"));
        let vs = rows(&[&[2, 4], &[4, 2]]);
        assert!(member(&vs, &row(&[2, -2])).expect("the integers of a test have room"));
        assert!(member(&vs, &row(&[0, 6])).expect("the integers of a test have room"));
        assert!(!member(&vs, &row(&[0, 3])).expect("the integers of a test have room"));
        assert!(!member(&vs, &row(&[1, 0])).expect("the integers of a test have room"));
        assert!(!member(&vs, &row(&[2, 1])).expect("the integers of a test have room"));
        // In the span only through a combination of all three: no two have greatest common
        // divisor 1.
        let vs = rows(&[&[6], &[10], &[15]]);
        assert_form(
            &hnf(&vs, 1).expect("the integers of a test have room"),
            &[0],
            &[&[1]],
        );
        assert!(member(&vs, &row(&[1])).expect("the integers of a test have room"));
        assert!(
            !member(&rows(&[&[6], &[10]]), &row(&[1])).expect("the integers of a test have room")
        );
    }

    #[test]
    fn nonzero_outside_the_pivot_columns() {
        let vs = rows(&[&[1, 0, 0], &[0, 0, 1]]);
        assert!(!member(&vs, &row(&[0, 1, 0])).expect("the integers of a test have room"));
        assert!(member(&vs, &row(&[5, 0, -3])).expect("the integers of a test have room"));
    }

    #[test]
    fn big_entries() {
        let b = big();
        let vs = vec![
            vec![
                multiply(&b, &int(3)).expect("the integers of a test have room"),
                int(0),
            ],
            vec![
                multiply(&b, &int(5)).expect("the integers of a test have room"),
                int(1),
            ],
        ];
        // 2 (3b, 0) - (5b, 1) = (b, -1); the determinant is 3b, so the second pivot is 3.
        let form = hnf(&vs, 2).expect("the integers of a test have room");
        assert_eq!(form.len(), 2);
        assert!(same_row(&form[0].row, &[b.clone(), int(2)]));
        assert!(same_row(&form[1].row, &row(&[0, 3])));
        assert!(member(&vs, &[b.clone(), int(-1)]).expect("the integers of a test have room"));
        assert!(member(&vs, &[b.clone(), int(5)]).expect("the integers of a test have room"));
        assert!(!member(&vs, &[b.clone(), int(0)]).expect("the integers of a test have room"));
        assert!(!member(&vs, &[b.clone(), int(7)]).expect("the integers of a test have room"));
        assert!(!member(
            &vs,
            &[
                subtract(&b, &int(1)).expect("the integers of a test have room"),
                int(0)
            ]
        )
        .expect("the integers of a test have room"));
    }

    #[test]
    #[should_panic(expected = "BUG: a vector of the Hermite normal form has another width")]
    fn another_width_is_a_bug() {
        member(&rows(&[&[1, 2, 3]]), &row(&[1, 2])).expect("the integers of a test have room");
    }
}
