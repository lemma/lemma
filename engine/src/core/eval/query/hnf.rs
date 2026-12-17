//! The Hermite normal form of integer vectors, and whether an integer vector is in the integer
//! span of others (Lean `engine/verification/lean/Specification/Ir/Hnf.lean`, `hnf`, `member`), and whether the
//! rows that `member` meets have room (`member_room`, Lean `Hnf.MemberRoom`).
//!
//! The vectors are the rows of a matrix. Column by column, Euclid on two rows gathers the greatest
//! common divisor of the column into one row, the pivot, and leaves the others zero there; the
//! pivot is made positive and the rows of the earlier pivots are reduced by it. Every operation is
//! a row operation of determinant 1 or -1, so the rows keep their integer span. A vector is in the
//! span iff reducing it by the pivots in column order leaves zero.

use crate::math::naturals::{self, Natural};
use crate::math::orders::Order;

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
    signed(!a.negative, a.magnitude.clone())
}

/// The sum of two integers.
pub fn add(a: &Integer, b: &Integer) -> Integer {
    if a.negative == b.negative {
        signed(a.negative, naturals::add(&a.magnitude, &b.magnitude))
    } else {
        match naturals::compare(&a.magnitude, &b.magnitude) {
            Order::Less => signed(b.negative, naturals::subtract(&b.magnitude, &a.magnitude)),
            Order::Equal => zero(),
            Order::Greater => signed(a.negative, naturals::subtract(&a.magnitude, &b.magnitude)),
        }
    }
}

/// The difference of two integers.
pub fn subtract(a: &Integer, b: &Integer) -> Integer {
    add(a, &negate(b))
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
pub fn multiply(a: &Integer, b: &Integer) -> Integer {
    signed(
        opposite(a.negative, b.negative),
        naturals::multiply(&a.magnitude, &b.magnitude),
    )
}

/// A quotient and a remainder of the Euclidean division: `a = quotient * b + remainder` with
/// `0 <= remainder < |b|` (Lean `Int.ediv`, `Int.emod`).
pub struct Division {
    pub quotient: Integer,
    pub remainder: Integer,
}

/// The Euclidean division of an integer by another, which is not zero.
pub fn divide(a: &Integer, b: &Integer) -> Division {
    if is_zero(b) {
        panic!("BUG: an integer is divided by zero in the Hermite normal form");
    }
    let division = naturals::divide(&a.magnitude, &b.magnitude);
    if !a.negative || naturals::is_zero(&division.remainder) {
        Division {
            quotient: signed(opposite(a.negative, b.negative), division.quotient),
            remainder: signed(false, division.remainder),
        }
    } else {
        let quotient = naturals::add(&division.quotient, &naturals::one());
        Division {
            quotient: signed(!b.negative, quotient),
            remainder: signed(false, naturals::subtract(&b.magnitude, &division.remainder)),
        }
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
fn zeros(width: usize) -> Vec<Integer> {
    let mut out = Vec::with_capacity(width);
    let mut i = 0;
    while i < width {
        out.push(zero());
        i += 1;
    }
    out
}

/// The row `a - q * b` of `width` entries.
fn minus_multiple(a: &[Integer], q: &Integer, b: &[Integer], width: usize) -> Vec<Integer> {
    if is_zero(q) {
        return copied(a, width);
    }
    let mut out = Vec::with_capacity(width);
    let mut i = 0;
    while i < width {
        out.push(subtract(&a[i], &multiply(q, &b[i])));
        i += 1;
    }
    out
}

/// The row `a` of `width` entries.
fn copied(a: &[Integer], width: usize) -> Vec<Integer> {
    let mut out = Vec::with_capacity(width);
    let mut i = 0;
    while i < width {
        out.push(a[i].clone());
        i += 1;
    }
    out
}

/// The row `-a` of `width` entries.
fn negated(a: &[Integer], width: usize) -> Vec<Integer> {
    let mut out = Vec::with_capacity(width);
    let mut i = 0;
    while i < width {
        out.push(negate(&a[i]));
        i += 1;
    }
    out
}

/// Euclid on two rows at a column: while the second is not zero there, the pair `(a, b)` becomes
/// `(b, a - q * b)` with `q` the Euclidean quotient of their entries in the column. The second is
/// then zero in the column, and the first is not, unless both were.
fn euclid(
    mut a: Vec<Integer>,
    mut b: Vec<Integer>,
    column: usize,
    width: usize,
) -> (Vec<Integer>, Vec<Integer>) {
    while !is_zero(&b[column]) {
        let q = divide(&a[column], &b[column]).quotient;
        let r = minus_multiple(&a, &q, &b, width);
        a = b;
        b = r;
    }
    (a, b)
}

/// The rows of the earlier pivots, each less the multiple of a new pivot at a column that leaves
/// its entry there at least zero and below the pivot.
fn reduced_above(done: &[Pivot], row: &[Integer], column: usize, width: usize) -> Vec<Pivot> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < done.len() {
        let q = divide(&done[i].row[column], &row[column]).quotient;
        out.push(Pivot {
            column: done[i].column,
            row: minus_multiple(&done[i].row, &q, row, width),
        });
        i += 1;
    }
    out
}

/// Panics unless a row has `width` entries.
fn check_width(row: &[Integer], width: usize) {
    if row.len() != width {
        panic!("BUG: a vector of the Hermite normal form has another width");
    }
}

/// The Hermite normal form of vectors of `width` entries, without its zero rows: the pivots in
/// increasing columns, each row zero before its column and above zero at it, every other pivot
/// row at least zero and below the pivot in that column. Its rows have the integer span of the
/// vectors.
pub fn hnf(vectors: &[Vec<Integer>], width: usize) -> Vec<Pivot> {
    let mut rest: Vec<Vec<Integer>> = Vec::with_capacity(vectors.len());
    let mut i = 0;
    while i < vectors.len() {
        check_width(&vectors[i], width);
        rest.push(vectors[i].clone());
        i += 1;
    }
    let mut done: Vec<Pivot> = Vec::new();
    let mut column = 0;
    while column < width {
        let mut acc = zeros(width);
        let mut others: Vec<Vec<Integer>> = Vec::with_capacity(rest.len());
        let mut j = 0;
        while j < rest.len() {
            let (a, b) = euclid(acc, rest[j].clone(), column, width);
            acc = a;
            others.push(b);
            j += 1;
        }
        if !is_zero(&acc[column]) {
            let row = if is_negative(&acc[column]) {
                negated(&acc, width)
            } else {
                acc
            };
            done = reduced_above(&done, &row, column, width);
            done.push(Pivot { column, row });
        }
        rest = others;
        column += 1;
    }
    done
}

/// Whether a vector of `width` entries is in the integer span of the rows of a Hermite normal
/// form: in column order, the entry at each pivot is a multiple of the pivot, and the vector less
/// those multiples of the rows is zero.
pub fn reduces(basis: &[Pivot], x: &[Integer], width: usize) -> bool {
    check_width(x, width);
    let mut y = copied(x, width);
    let mut divides = true;
    let mut i = 0;
    while divides && i < basis.len() {
        let column = basis[i].column;
        let division = divide(&y[column], &basis[i].row[column]);
        if is_zero(&division.remainder) {
            y = minus_multiple(&y, &division.quotient, &basis[i].row, width);
            i += 1;
        } else {
            divides = false;
        }
    }
    let mut j = 0;
    while divides && j < width {
        divides = is_zero(&y[j]);
        j += 1;
    }
    divides
}

/// Whether an integer vector is in the integer span of a list of integer vectors of its width.
pub fn member(vectors: &[Vec<Integer>], x: &[Integer]) -> bool {
    let width = x.len();
    reduces(&hnf(vectors, width), x, width)
}

/// The most limbs that the magnitude of an integer met by `member` may have for the planner to
/// accept the program (Lean `Hnf.roomLimbs`).
/// A product and its carry need up to twice this length plus two limbs before normalization.
pub const ROOM_LIMBS: usize = if usize::MAX == u32::MAX as usize {
    1 << 26
} else {
    1 << 30
};

/// Every entry of a row has at most `ROOM_LIMBS` limbs (Lean `Roomy` of each entry).
fn roomy(row: &[Integer]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < row.len() {
        ok = naturals::limb_count(&row[i].magnitude) <= ROOM_LIMBS;
        i += 1;
    }
    ok
}

/// Every row of the pivots has entries of at most `ROOM_LIMBS` limbs.
fn pivots_roomy(done: &[Pivot]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < done.len() {
        ok = roomy(&done[i].row);
        i += 1;
    }
    ok
}

/// `euclid`, stopped at the first row it meets with an entry of more than `ROOM_LIMBS` limbs (Lean
/// `euclidRows`: the two rows it starts from and the new row of each step); the flag is whether
/// every row it met is within.
fn euclid_room(
    mut a: Vec<Integer>,
    mut b: Vec<Integer>,
    column: usize,
    width: usize,
) -> (Vec<Integer>, Vec<Integer>, bool) {
    let mut ok = roomy(&a) && roomy(&b);
    while ok && !is_zero(&b[column]) {
        let q = divide(&a[column], &b[column]).quotient;
        let r = minus_multiple(&a, &q, &b, width);
        a = b;
        b = r;
        ok = roomy(&b);
    }
    (a, b, ok)
}

/// `hnf`, stopped at the first row it meets with an entry of more than `ROOM_LIMBS` limbs (Lean
/// `hnfRows`: per column the rows of each `euclid`, and, when the column has a pivot, its row and
/// the rows of the earlier pivots before they are reduced); the flag is whether every row it met is
/// within, and then the pivots are those of `hnf`.
fn hnf_room(vectors: &[Vec<Integer>], width: usize) -> (Vec<Pivot>, bool) {
    let mut rest: Vec<Vec<Integer>> = Vec::with_capacity(vectors.len());
    let mut i = 0;
    while i < vectors.len() {
        check_width(&vectors[i], width);
        rest.push(vectors[i].clone());
        i += 1;
    }
    let mut done: Vec<Pivot> = Vec::new();
    let mut ok = true;
    let mut column = 0;
    while ok && column < width {
        let mut acc = zeros(width);
        let mut others: Vec<Vec<Integer>> = Vec::with_capacity(rest.len());
        let mut j = 0;
        while ok && j < rest.len() {
            let (a, b, within) = euclid_room(acc, rest[j].clone(), column, width);
            acc = a;
            others.push(b);
            ok = within;
            j += 1;
        }
        if ok && !is_zero(&acc[column]) {
            let row = if is_negative(&acc[column]) {
                negated(&acc, width)
            } else {
                acc
            };
            ok = roomy(&row) && pivots_roomy(&done);
            if ok {
                done = reduced_above(&done, &row, column, width);
                done.push(Pivot { column, row });
            }
        }
        rest = others;
        column += 1;
    }
    (done, ok)
}

/// `reduces`, stopped at the first row it meets with an entry of more than `ROOM_LIMBS` limbs (Lean
/// `reducesRows`: the vector at each pivot it reaches and the row of that pivot, and the vector left
/// when it passes every pivot); whether every row it met is within.
fn reduces_room(basis: &[Pivot], x: &[Integer], width: usize) -> bool {
    check_width(x, width);
    let mut y = copied(x, width);
    let mut ok = true;
    let mut divides = true;
    let mut i = 0;
    while ok && divides && i < basis.len() {
        ok = roomy(&y) && roomy(&basis[i].row);
        if ok {
            let column = basis[i].column;
            let division = divide(&y[column], &basis[i].row[column]);
            if is_zero(&division.remainder) {
                y = minus_multiple(&y, &division.quotient, &basis[i].row, width);
                i += 1;
            } else {
                divides = false;
            }
        }
    }
    if ok && divides {
        ok = roomy(&y);
    }
    ok
}

/// Whether every row that `member` meets on a list of vectors and a vector of their width has
/// entries of at most `ROOM_LIMBS` limbs (Lean `Hnf.MemberRoom`). It stops at the first row past
/// them, so it computes with integers of at most twice that many limbs and one more.
pub fn member_room(vectors: &[Vec<Integer>], x: &[Integer]) -> bool {
    let width = x.len();
    let (basis, ok) = hnf_room(vectors, width);
    ok && reduces_room(&basis, x, width)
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
            x = multiply(&x, &int(2));
            i += 1;
        }
        x
    }

    #[test]
    fn integer_arithmetic() {
        assert!(same(&add(&int(-7), &int(3)), &int(-4)));
        assert!(same(&add(&int(7), &int(-7)), &int(0)));
        assert!(is_zero(&int(0)));
        assert!(same(&subtract(&int(-7), &int(-9)), &int(2)));
        assert!(same(&multiply(&int(-3), &int(-4)), &int(12)));
        assert!(same(&multiply(&int(-3), &int(0)), &int(0)));
        assert!(!multiply(&int(-3), &int(0)).negative);
        assert!(same(
            &from_i128(i128::MIN),
            &subtract(&from_i128(i128::MIN + 1), &int(1))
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
            let d = divide(&int(a), &int(b));
            let r = a.rem_euclid(b);
            assert!(same(&d.quotient, &int((a - r) / b)), "{a} / {b}");
            assert!(same(&d.remainder, &int(r)), "{a} % {b}");
            i += 1;
        }
    }

    #[test]
    #[should_panic(expected = "BUG: an integer is divided by zero")]
    fn divide_by_zero_is_a_bug() {
        divide(&int(1), &int(0));
    }

    #[test]
    fn known_form_upper_triangular() {
        let vs = rows(&[&[3, 3, 1, 4], &[0, 1, 0, 0], &[0, 0, 19, 16], &[0, 0, 0, 3]]);
        assert_form(
            &hnf(&vs, 4),
            &[0, 1, 2, 3],
            &[&[3, 0, 1, 1], &[0, 1, 0, 0], &[0, 0, 19, 1], &[0, 0, 0, 3]],
        );
    }

    #[test]
    fn known_form_of_mixed_rows() {
        // The lattice of (2, 4) and (4, 2): (4, 2) - 2 (2, 4) = (0, -6).
        let vs = rows(&[&[2, 4], &[4, 2]]);
        assert_form(&hnf(&vs, 2), &[0, 1], &[&[2, 4], &[0, 6]]);
        // Rows that are not in column order, with a zero column and a skipped pivot.
        let vs = rows(&[&[0, 0, 4, 2], &[0, 0, 6, 1], &[0, 0, 0, 5]]);
        assert_form(&hnf(&vs, 4), &[2, 3], &[&[0, 0, 2, 0], &[0, 0, 0, 1]]);
    }

    #[test]
    fn negative_entries() {
        let vs = rows(&[&[-4, 0], &[6, 0]]);
        assert_form(&hnf(&vs, 2), &[0], &[&[2, 0]]);
        assert!(member(&vs, &row(&[-2, 0])));
        assert!(member(&vs, &row(&[10, 0])));
        assert!(!member(&vs, &row(&[1, 0])));
        assert!(!member(&vs, &row(&[2, 1])));
        let vs = rows(&[&[-3, -5]]);
        assert_form(&hnf(&vs, 2), &[0], &[&[3, 5]]);
    }

    #[test]
    fn zero_vectors() {
        let vs = rows(&[&[0, 0], &[0, 0]]);
        assert_form(&hnf(&vs, 2), &[], &[]);
        assert!(member(&vs, &row(&[0, 0])));
        assert!(!member(&vs, &row(&[1, 0])));
        assert!(!member(&vs, &row(&[0, -1])));
        let none: Vec<Vec<Integer>> = Vec::new();
        assert!(member(&none, &row(&[0, 0, 0])));
        assert!(!member(&none, &row(&[0, 0, 7])));
        assert!(member(&none, &row(&[])));
        let vs = rows(&[&[0, 0], &[0, 3], &[0, 0]]);
        assert_form(&hnf(&vs, 2), &[1], &[&[0, 3]]);
    }

    #[test]
    fn duplicate_rows() {
        let vs = rows(&[&[3, 6], &[3, 6], &[3, 6]]);
        assert_form(&hnf(&vs, 2), &[0], &[&[3, 6]]);
        assert!(member(&vs, &row(&[-6, -12])));
        assert!(!member(&vs, &row(&[1, 2])));
        assert!(!member(&vs, &row(&[3, 7])));
    }

    #[test]
    fn integer_span_not_rational_span() {
        // `length` is in the rational span of `2 length`, not in the integer one.
        let vs = rows(&[&[2]]);
        assert!(!member(&vs, &row(&[1])));
        assert!(member(&vs, &row(&[4])));
        assert!(member(&vs, &row(&[0])));
        let vs = rows(&[&[2, 4], &[4, 2]]);
        assert!(member(&vs, &row(&[2, -2])));
        assert!(member(&vs, &row(&[0, 6])));
        assert!(!member(&vs, &row(&[0, 3])));
        assert!(!member(&vs, &row(&[1, 0])));
        assert!(!member(&vs, &row(&[2, 1])));
        // In the span only through a combination of all three: no two have greatest common
        // divisor 1.
        let vs = rows(&[&[6], &[10], &[15]]);
        assert_form(&hnf(&vs, 1), &[0], &[&[1]]);
        assert!(member(&vs, &row(&[1])));
        assert!(!member(&rows(&[&[6], &[10]]), &row(&[1])));
    }

    #[test]
    fn nonzero_outside_the_pivot_columns() {
        let vs = rows(&[&[1, 0, 0], &[0, 0, 1]]);
        assert!(!member(&vs, &row(&[0, 1, 0])));
        assert!(member(&vs, &row(&[5, 0, -3])));
    }

    #[test]
    fn big_entries() {
        let b = big();
        let vs = vec![
            vec![multiply(&b, &int(3)), int(0)],
            vec![multiply(&b, &int(5)), int(1)],
        ];
        // 2 (3b, 0) - (5b, 1) = (b, -1); the determinant is 3b, so the second pivot is 3.
        let form = hnf(&vs, 2);
        assert_eq!(form.len(), 2);
        assert!(same_row(&form[0].row, &[b.clone(), int(2)]));
        assert!(same_row(&form[1].row, &row(&[0, 3])));
        assert!(member(&vs, &[b.clone(), int(-1)]));
        assert!(member(&vs, &[b.clone(), int(5)]));
        assert!(!member(&vs, &[b.clone(), int(0)]));
        assert!(!member(&vs, &[b.clone(), int(7)]));
        assert!(!member(&vs, &[subtract(&b, &int(1)), int(0)]));
    }

    #[test]
    #[should_panic(expected = "BUG: a vector of the Hermite normal form has another width")]
    fn another_width_is_a_bug() {
        member(&rows(&[&[1, 2, 3]]), &row(&[1, 2]));
    }
}
