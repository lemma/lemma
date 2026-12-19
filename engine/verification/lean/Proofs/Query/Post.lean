module

public import Generated.Funs

/-! Partial correctness for the growth of the query of the Rust.

`Post x Q`: when `x` returns a value, the value is in `Q`. A failure and a run without an end are no
claim here: `QueryCorrect` and `MustCorrect` exclude both. The bounds of the sizes are proven with it
(`QueryWork`, `MustWork`), one lemma for each function. -/

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Data.Coinductive Lean.Order

namespace Lemma.Proofs

/-- The effects under which a failure satisfies every claim. -/
@[reducible]
def anyWP : EffectWP RustEffect where
  State := Unit
  wp effect _ _ :=
    match effect with
    | .fail _ => True

instance : EffectWP.Monotonic anyWP where
  wp_monotonic := by rintro ⟨_⟩ _ _ _ _ _; trivial

instance : EffectWP.Conjunctive anyWP where
  wp_conj := by rintro ⟨_⟩ _ _ _ _; trivial

unseal Result

/-- When `x` returns a value, the value is in `Q`. -/
def Post {α : Type} (x : Result α) (Q : α → Prop) : Prop :=
  DWLP anyWP x (fun a _ => Q a) ()

theorem post_ok {α : Type} {a : α} {Q : α → Prop} : Post (.ok a) Q ↔ Q a := DWLP.ret_iff

theorem Post.out {α : Type} {x : Result α} {Q : α → Prop} (h : Post x Q) {a : α}
    (e : x = .ok a) : Q a := post_ok.mp (e ▸ h)

theorem post_mono {α : Type} {x : Result α} {P Q : α → Prop} (h : Post x P)
    (hm : ∀ a, P a → Q a) : Post x Q :=
  DWLP.mono h fun a _ => hm a

theorem post_bind {α β : Type} {x : Result α} {k : α → Result β} {P : α → Prop} {Q : β → Prop}
    (h : Post x P) (hk : ∀ a, P a → Post (k a) Q) : Post (Std.bind x k) Q :=
  DWLP.bind (k := k) h fun a _ => hk a

theorem post_div {α : Type} {Q : α → Prop} : Post (.div : Result α) Q := DWLP.div

theorem post_fail {α : Type} {e : Error} {Q : α → Prop} : Post (.fail e : Result α) Q := by
  rw [Result.fail_eq_vis]; exact DWLP.vis trivial

theorem post_admissible {α : Type} (Q : α → Prop) : admissible fun x : Result α => Post x Q :=
  DWLP.admissible anyWP _ ()

theorem post_iff {α : Type} {x : Result α} {Q : α → Prop} :
    Post x Q ↔ ∀ a, x = .ok a → Q a := by
  refine ⟨fun h a e => h.out e, fun h => ?_⟩
  cases x using ITree.cases with
  | ret a => exact DWLP.ret_iff.mpr (h a rfl)
  | div => exact DWLP.div
  | vis e k =>
    obtain ⟨_⟩ := e
    exact DWLP.vis trivial

theorem post_true {α : Type} (x : Result α) : Post x fun _ => True :=
  post_iff.mpr fun _ _ => trivial

theorem post_and {α : Type} {x : Result α} {P Q : α → Prop} (h₁ : Post x P) (h₂ : Post x Q) :
    Post x fun a => P a ∧ Q a :=
  post_iff.mpr fun _ e => ⟨h₁.out e, h₂.out e⟩

theorem post_spec {α : Type} {x : Result α} {Q : α → Prop} (h : WP.spec x Q) : Post x Q :=
  post_iff.mpr fun a e => by subst e; exact WP.spec_ok a |>.mp h

/-- A loop whose body keeps `I` and ends in `Q`. -/
theorem post_loop {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} (I : α → Prop)
    {Q : β → Prop} (h0 : I x)
    (hb : ∀ x, I x → Post (body x) fun r =>
      match r with
      | .cont y => I y
      | .done y => Q y) :
    Post (loop body x) Q := by
  suffices h : ∀ x, I x → Post (loop body x) Q from h x h0
  refine loop.fixpoint_induct body (fun f => ∀ x, I x → Post (f x) Q) ?_ ?_
  · refine admissible_pi_apply (fun x (y : Result β) => I x → Post y Q) fun x => ?_
    exact admissible_pi (fun y _ => Post y Q) fun _ => post_admissible Q
  · intro f hf x hx
    refine post_bind (hb x hx) ?_
    rintro (y | y) hy
    · exact hf y hy
    · exact post_ok.mpr hy

end Lemma.Proofs
