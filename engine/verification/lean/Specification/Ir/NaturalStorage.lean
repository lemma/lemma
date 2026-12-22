module
public import Specification.Ir.Preparation

@[expose] public section

namespace Lemma.Ir.Execution

/-- A natural uses base 2^32 and stores four bytes per limb. A zero result
owns no limbs. The working vector is retained if already canonical. -/
def limbEvents (working significant : Nat) : List Event :=
  freshEvents working 4 ++ if significant = working then [] else freshEvents significant 4

/-- The arithmetic work vector includes the carry slot for addition and
all possible high limbs for multiplication. The representation of the
result determines whether a shorter allocation is needed. -/
def addLimbEvents (left right significant : Nat) : List Event :=
  limbEvents (max left right + 1) significant

def subtractLimbEvents (left significant : Nat) : List Event :=
  limbEvents left significant

def productLimbEvents (left right significant : Nat) : List Event :=
  limbEvents (left + right) significant

/-- A nonzero single digit owns one limb. A zero remainder uses the
empty magnitude. Scaling allows one carry, including when the low digit
is supplied independently of the multiplicand. Division by one limb
rewrites a copy of the input, then keeps its significant prefix. -/
def digitEvents (digit : Nat) : List Event :=
  freshEvents (if digit = 0 then 0 else 1) 4

def scaleLimbEvents (input significant : Nat) : List Event :=
  limbEvents (input + 1) significant

def shortDivisionEvents (input quotient : Nat) : List Event :=
  limbEvents input quotient

/-- Each request describes a real copy or an arithmetic work vector.
A product can retain its work vector or take a shorter canonical copy. -/
inductive LimbWrites (limit : Nat) : List Event → Prop where
  | empty : LimbWrites limit []
  | copy {n} : n ≤ limit → LimbWrites limit (freshEvents n 4)
  | work {n k} : k ≤ n → n ≤ limit → LimbWrites limit (limbEvents n k)
  | append {xs ys} : LimbWrites limit xs → LimbWrites limit ys → LimbWrites limit (xs ++ ys)

/-- Shifting one nonzero digit allocates its final representation once.
Dropping low limbs reserves only the surviving suffix. Noncanonical
inputs can require one shorter copy before the result is returned. -/
def shiftedDigitEvents (offset : Nat) : List Event :=
  freshEvents (offset + 1) 4

def highLimbEvents (width dropped significant : Nat) : List Event :=
  limbEvents (width - dropped) significant

/-- Division may reserve a leading zero and a carry on the dividend.
It uses one scaled dividend, at most two vectors for the scaled divisor,
two for the quotient and two for the unscaled remainder. -/
def DivisionWrites (width : Nat) (events : List Event) : Prop :=
  LimbWrites (width + 2) events ∧ events.length ≤ 7

/-- Each pair of Euclidean steps halves the nonzero divisor. The initial
two arguments are copied once, before the first division. -/
def GcdWrites (width bits : Nat) (events : List Event) : Prop :=
  LimbWrites (width + 2) events ∧ events.length ≤ 2 + 14 * bits

/-- An arbitrary fraction needs one greatest common divisor and, only
when it is reducible, two more divisions. The common width bounds the
input magnitudes in limbs. -/
def FractionWrites (width : Nat) (events : List Event) : Prop :=
  LimbWrites (width + 2) events ∧ events.length ≤ 16 + 14 * (32 * width)

/-- Compact fractions are reduced in registers. A result that cannot be
stored inline needs at most two eight-limb buffers and their trims. -/
def WideFractionWrites (events : List Event) : Prop :=
  LimbWrites 8 events ∧ events.length ≤ 4

/-- Starting with the single limb for one, each exponent bit needs
one square and at most one additional product. Either operation may
shorten its working buffer to the actual significant length. -/
def NaturalPowerWrites (width bits : Nat) (events : List Event) : Prop :=
  LimbWrites (2 * width) events ∧ events.length ≤ 1 + 4 * bits

end Lemma.Ir.Execution
