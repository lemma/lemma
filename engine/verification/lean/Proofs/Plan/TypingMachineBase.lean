module
public import Proofs.Plan.TypingMachineScopes
public import Proofs.Plan.OccParts

/-! The functions of the typer end with a value (`Spec'`). A `push` ends when its `Vec` is not full, which
the lemmas take as a hypothesis (`TypingMachineRoom.lean` shows that it is not). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

/-- The function returns a value that satisfies `Q`. -/
def Spec' {α : Type} (x : Result α) (Q : α → Prop) : Prop :=
  ∃ a, x = .ok a ∧ Q a

theorem Spec'.of_ok {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Spec' (.ok a) Q :=
  ⟨a, rfl, h⟩

theorem Spec'.of_ok' {α : Type} {x : Result α} {a : α} {Q : α → Prop} (hx : x = .ok a) (h : Q a) :
    Spec' x Q := ⟨a, hx, h⟩

theorem Spec'.of_spec {α : Type} {x : Result α} {Q : α → Prop} (h : x ⦃ Q ⦄) : Spec' x Q :=
  Lemma.Proofs.spec_imp_exists h

theorem Spec'.mono {α : Type} {x : Result α} {Q R : α → Prop} (h : Spec' x Q)
    (hr : ∀ a, Q a → R a) : Spec' x R := by
  obtain ⟨a, ha, hq⟩ := h
  exact ⟨a, ha, hr a hq⟩

theorem Spec'.bind {α β : Type} {x : Result α} {f : α → Result β} {Q : α → Prop} {R : β → Prop}
    (h : Spec' x Q) (hf : ∀ a, Q a → Spec' (f a) R) : Spec' (Std.bind x f) R := by
  obtain ⟨a, ha, hq⟩ := h
  rw [ha, Std.bind_ok]
  exact hf a hq

theorem Spec'.of_spec_bind {α β : Type} {x : Result α} {f : α → Result β} {Q : α → Prop}
    {R : β → Prop} (hx : x ⦃ Q ⦄) (hf : ∀ a, Q a → Spec' (f a) R) : Spec' (Std.bind x f) R :=
  Spec'.bind (Spec'.of_spec hx) hf

theorem Spec'.push {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    Spec' (alloc.vec.Vec.push v x) (fun v1 => v1.val = v.val ++ [x]) :=
  Spec'.of_spec (alloc.vec.Vec.push_spec v x h)

/-- `step` for a function whose result `x` has the property `hx`, in a goal of `Spec'`. -/
macro "sstep " x:ident hx:ident : tactic =>
  `(tactic| (apply Spec'.of_spec_bind; (· step as ⟨sstepX, sstepH⟩; exact sstepH); intro $x $hx))

/-- The loop, with a measure that goes down. -/
theorem loop_spec' {α β : Type} (measure : α → Nat) (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β)) (x : α)
    (hBody : ∀ x, inv x → Spec' (body x) fun r =>
      match r with
      | .done y => post y
      | .cont x' => inv x' ∧ measure x' < measure x)
    (hInv : inv x) : Spec' (loop body x) post := by
  suffices h : ∀ n x, measure x = n → inv x → Spec' (loop body x) post from h _ x rfl hInv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hi
    unfold loop
    obtain ⟨r, hr, hq⟩ := hBody x hi
    rw [hr, Std.bind_ok]
    cases r with
    | done y => exact Spec'.of_ok hq
    | cont x' => exact ih (measure x') (by omega) x' rfl hq.1

end Lemma.Link
