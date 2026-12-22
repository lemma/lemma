module
public import Proofs.Math.ApproximateTrace

/-! The projections used by the numerical loop invariants. Each projection
must reproduce the value of the corresponding checked call and account for
every limb reservation, including all earlier iterations. -/
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Ir.Execution
open Lemma.math.naturals (Natural)
open Lemma.math.roots (Guess Bracket)
namespace Lemma.Proofs.Approximate.Watch.roots

variable (watch : Monitor)

def half (a : Natural) : Result Natural := do
  let two ← small watch 2#u32
  let d ← divide watch a two
  ok d.quotient

def nearer (a x : Natural) : Result Natural := do
  let d ← divide watch a x
  let sum ← add watch x d.quotient
  half watch sum

def guess (a x : Natural) : Result Guess := do
  let y ← nearer watch a x
  ok ⟨x,y⟩

def positive_square_root_loop.body (a : Natural) (x : Guess) : Result (ControlFlow Guess Guess) := do
  let b ← math.roots.improves x
  if b then
    let y ← guess watch a x.next
    ok (cont y)
  else ok (done x)

noncomputable def positive_square_root_loop (a : Natural) (x : Guess) : Result Guess :=
  loop (positive_square_root_loop.body watch a) x

noncomputable def positive_square_root (a : Natural) : Result Natural := do
  let bits ← math.naturals.bit_length a
  let k ← bits / 2#usize
  let e ← k + 1#usize
  let start ← naturals.power_of_two watch e
  let x ← guess watch a start
  let y ← positive_square_root_loop watch a x
  ok y.current

noncomputable def floorRoot (a : Natural) : Result Natural := do
  let b ← math.naturals.is_zero a
  if b then zero watch else positive_square_root watch a

noncomputable def perfectSquare (a : Natural) : Result (Option Natural) := do
  let r ← floorRoot watch a
  let s ← multiply watch r r
  let b ← math.naturals.same s a
  if b then ok (some r) else ok none

def power_at_most (x e a : Natural) : Result Bool := do
  let p ← power watch x e
  match p with
  | none => ok false
  | some y => math.naturals.at_most y a

def halved (x : Bracket) (a e : Natural) : Result Bracket := do
  let n ← add watch x.lower x.upper
  let m ← half watch n
  let b ← power_at_most watch m e a
  if b then ok ⟨m,x.upper⟩ else ok ⟨x.lower,m⟩

def is_wide (x : Bracket) : Result Bool := do
  let o ← one watch
  let n ← add watch x.lower o
  let b ← math.naturals.at_most x.upper n
  ok (¬ b)

def tested (x : Bracket) : Result (Bracket × Bool) := do
  let wide ← is_wide watch x
  ok (x,wide)

def bisectStep (x : Bracket) (a e : Natural) : Result (Bracket × Bool) := do
  let y ← halved watch x a e
  tested watch y

def bisected_loop.body (a e : Natural) (x : Bracket × Bool) :
    Result (ControlFlow (Bracket × Bool) (Bracket × Bool)) := do
  if x.2 then
    let y ← bisectStep watch x.1 a e
    ok (cont y)
  else ok (done x)

noncomputable def bisected_loop (a e : Natural) (x : Bracket × Bool) : Result (Bracket × Bool) :=
  loop (bisected_loop.body watch a e) x

noncomputable def bisected (a e : Natural) : Result Natural := do
  let n ← math.naturals.bit_length a
  let d ← math.naturals.lowest_limb e
  let j ← lift (UScalar.cast .Usize d)
  let i ← n / j
  let bits ← i + 1#usize
  let lower ← one watch
  let upper ← naturals.power_of_two watch bits
  let start ← tested watch ⟨lower,upper⟩
  let x ← bisected_loop watch a e start
  ok x.1.lower

def when_power (r e a : Natural) : Result (Option Natural) := do
  let p ← power watch r e
  match p with
  | none => ok none
  | some y =>
    let b ← math.naturals.same y a
    if b then ok (some r) else ok none

noncomputable def exactRoot (a e : Natural) : Result (Option Natural) := do
  let b ← math.naturals.is_one a
  if b then
    let o ← one watch
    ok (some o)
  else
    let small ← math.roots.is_below_bits e a
    if small then
      let x ← bisected watch a e
      when_power watch x e a
    else ok none

end Lemma.Proofs.Approximate.Watch.roots
