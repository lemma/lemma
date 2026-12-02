module
public import Proofs.Steps.GivenReadsBase

/-! Package F2-C3: the items of a supplied list (`ReadsItems`): appending an item, splitting at a
position. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir

theorem gvr_items_snoc {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ I l Tm e xs rs os) {x : ReqVal} {r : List Place} {o : Outcome}
    (hx : ReadsSup c M Φ I l Tm (.elem e) x r o) :
    ReadsItems c M Φ I l Tm e (xs ++ [x]) (rs ++ r) (os ++ [o]) := by
  induction xs generalizing rs os with
  | nil =>
    cases h
    simpa using ReadsItems.cons hx ReadsItems.nil
  | cons y ys ih =>
    cases h with
    | cons h1 h2 => simpa [List.append_assoc] using ReadsItems.cons h1 (ih h2)

theorem gvr_items_append {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs ys : List ReqVal} {rs rt : List Place} {os ot : List Outcome}
    (h : ReadsItems c M Φ I l Tm e xs rs os) (h' : ReadsItems c M Φ I l Tm e ys rt ot) :
    ReadsItems c M Φ I l Tm e (xs ++ ys) (rs ++ rt) (os ++ ot) := by
  induction xs generalizing rs os with
  | nil =>
    cases h
    simpa using h'
  | cons y ys ih =>
    cases h with
    | cons h1 h2 => simpa [List.append_assoc] using ReadsItems.cons h1 (ih h2)

theorem gvr_items_length_eq {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ I l Tm e xs rs os) : os.length = xs.length := by
  induction xs generalizing rs os with
  | nil => cases h; rfl
  | cons y ys ih =>
    cases h with
    | cons h1 h2 => simp [ih h2]

/-- A derivation of the items of `xs ++ ys` is one of `xs` and one of `ys`. -/
theorem gvr_items_split {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs ys : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ I l Tm e (xs ++ ys) rs os) :
    ∃ rs1 os1 rs2 os2, rs = rs1 ++ rs2 ∧ os = os1 ++ os2 ∧
      ReadsItems c M Φ I l Tm e xs rs1 os1 ∧ ReadsItems c M Φ I l Tm e ys rs2 os2 := by
  induction xs generalizing rs os with
  | nil => exact ⟨[], [], rs, os, rfl, rfl, ReadsItems.nil, by simpa using h⟩
  | cons x xs ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨a, b, c', d, rfl, rfl, h3, h4⟩ := ih h2
      exact ⟨_ ++ a, _ :: b, c', d, by simp, rfl, ReadsItems.cons h1 h3, h4⟩

theorem gvr_items_one {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {x : ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ I l Tm e [x] rs os) :
    ∃ r o, rs = r ∧ os = [o] ∧ ReadsSup c M Φ I l Tm (.elem e) x r o := by
  cases h with
  | cons h1 h2 =>
    cases h2
    exact ⟨_, _, by simp, rfl, h1⟩


/-- A derivation of the items is a derivation of each item, the places of each item in turn. -/
theorem gvr_items_toList {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ I l Tm e xs rs os) :
    ∃ rl : List (List Place), rl.length = xs.length ∧ rs = rl.flatten ∧
      ∀ (k : Nat) (x : ReqVal), xs[k]? = some x → ∃ r o, rl[k]? = some r ∧ os[k]? = some o ∧
        ReadsSup c M Φ I l Tm (.elem e) x r o := by
  induction xs generalizing rs os with
  | nil => cases h; exact ⟨[], rfl, rfl, fun k x hx => by simp at hx⟩
  | cons y ys ih =>
    cases h with
    | cons h1 h2 =>
      rename_i r1 rr o oo
      obtain ⟨rl, hl, hrs, hk⟩ := ih h2
      refine ⟨r1 :: rl, by simp [hl], by simp [hrs], ?_⟩
      intro k x hx
      cases k with
      | zero =>
        simp at hx
        subst hx
        exact ⟨_, _, rfl, rfl, h1⟩
      | succ k =>
        obtain ⟨r, o', a, b, c'⟩ := hk k x (by simpa using hx)
        exact ⟨r, o', by simpa using a, by simpa using b, c'⟩


theorem gvr_items_two {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {x y : ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ I l Tm e [x, y] rs os) :
    ∃ r1 o1 r2 o2, rs = r1 ++ r2 ∧ os = [o1, o2] ∧
      ReadsSup c M Φ I l Tm (.elem e) x r1 o1 ∧ ReadsSup c M Φ I l Tm (.elem e) y r2 o2 := by
  cases h with
  | cons h1 h2 =>
    cases h2 with
    | cons h3 h4 =>
      cases h4
      exact ⟨_, _, _, _, by simp, rfl, h1, h3⟩

end Lemma.Link
