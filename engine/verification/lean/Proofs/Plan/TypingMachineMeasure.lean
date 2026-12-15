module
public import Proofs.Plan.TypingMachineFrame

/-! The lists and the numbers of the loop of `Typer::least`: the stack of the Rust is the active
frames, the top last, followed by stale ones; the measure of the loop is the weight of the active
frames. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-! ## The lists -/

theorem stack_get_top {α : Type} (f : α) (rest junk : List α) :
    (((f :: rest).reverse ++ junk)[rest.length]? = some f) := by
  simp [List.reverse_cons]

theorem stack_set_top {α : Type} (f f2 : α) (rest junk : List α) :
    ((f :: rest).reverse ++ junk).set rest.length f2 = (f2 :: rest).reverse ++ junk := by
  simp [List.reverse_cons, List.set_append_right]

theorem stack_get_below {α : Type} (f f' : α) (rest' junk : List α) :
    (((f :: f' :: rest').reverse ++ junk)[rest'.length]? = some f') := by
  simp [List.reverse_cons]

theorem stack_set_below {α : Type} (f f' f2 : α) (rest' junk : List α) :
    ((f :: f' :: rest').reverse ++ junk).set rest'.length f2 =
      (f2 :: rest').reverse ++ (f :: junk) := by
  simp [List.reverse_cons, List.set_append_right]

theorem stack_set_stale {α : Type} (g j0 : α) (rs js : List α) :
    (rs.reverse ++ (j0 :: js)).set rs.length g = (g :: rs).reverse ++ js := by
  simp [List.reverse_cons, List.set_append_right]

/-! ## The weights -/

theorem tmB_pos : 0 < tmB := by unfold tmB; omega

theorem tmB_pow_pos (n : Nat) : 0 < tmB ^ n := Nat.pow_pos tmB_pos

/-- A new top frame for an earlier expression weighs less than the top frame did. -/
theorem tmMu_push {g f : plan.typing.Frame} {rest : List plan.typing.Frame}
    (hlt : g.expr.val < f.expr.val) (hRg : tmR g < tmB) (hRf : 1 ≤ tmR f) :
    tmMu (g :: f :: rest) < tmMu (f :: rest) := by
  simp only [tmMu, tmWait]
  have h1 : tmR g * tmB ^ g.expr.val < tmB ^ f.expr.val := by
    calc tmR g * tmB ^ g.expr.val < tmB * tmB ^ g.expr.val :=
          Nat.mul_lt_mul_of_pos_right hRg (tmB_pow_pos _)
      _ = tmB ^ (g.expr.val + 1) := by rw [Nat.pow_succ]; ring
      _ ≤ tmB ^ f.expr.val := Nat.pow_le_pow_right tmB_pos hlt
  have h2 : tmR f * tmB ^ f.expr.val = (tmR f - 1) * tmB ^ f.expr.val + tmB ^ f.expr.val := by
    obtain ⟨k, hk⟩ : ∃ k, tmR f = k + 1 := ⟨tmR f - 1, by omega⟩
    rw [hk]
    simp [Nat.add_mul]
  omega

/-- The top frame has less to do. -/
theorem tmMu_top {f f2 : plan.typing.Frame} {rest : List plan.typing.Frame}
    (he : f2.expr = f.expr) (hR : tmR f2 < tmR f) : tmMu (f2 :: rest) < tmMu (f :: rest) := by
  simp only [tmMu]
  rw [he]
  have := Nat.mul_lt_mul_of_pos_right hR (tmB_pow_pos f.expr.val)
  omega

/-- The top frame is replaced by one that has less to do: the one below it weighs what it did. -/
theorem tmMu_pop {f f' f2 : plan.typing.Frame} {rest : List plan.typing.Frame}
    (he : f2.expr = f'.expr) (hR : tmR f2 + 1 ≤ tmR f') (hRf : 1 ≤ tmR f) :
    tmMu (f2 :: rest) < tmMu (f :: f' :: rest) := by
  simp only [tmMu, tmWait]
  rw [he]
  have h1 : tmR f2 ≤ tmR f' - 1 := by omega
  have h2 := Nat.mul_le_mul_right (tmB ^ f'.expr.val) h1
  have h3 : 0 < tmR f * tmB ^ f.expr.val := Nat.mul_pos (by omega) (tmB_pow_pos _)
  omega

theorem tmMu_pos {f : plan.typing.Frame} {rest : List plan.typing.Frame} (hRf : 1 ≤ tmR f) :
    0 < tmMu (f :: rest) := by
  simp only [tmMu]
  have : 0 < tmR f * tmB ^ f.expr.val := Nat.mul_pos (by omega) (tmB_pow_pos _)
  omega

end Lemma.Link
