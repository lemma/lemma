module
public import Proofs.TypeSound.Spec

/-! Infrastructure lemma `typedWF`: a typed expression in a scope whose binders are well formed has
a well-formed type. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The declared type of a member of a definition of a well-typed program is well formed. -/
theorem WellTyped.member_wf {P : Program} {A : Annotations} (typed : WellTyped P A) {d l : Nat}
    {T : Ty} (h : P.memberTy d l = some T) : T.WF P d := by
  unfold Program.memberTy at h
  obtain ⟨m, hm, hty⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨D, hD, hm'⟩ := Option.bind_eq_some_iff.mp hm
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm'
  have hok := typed.2.2 d D hD
  rw [← hty]
  exact (hok.2.1 m hmem).1

theorem memberTy_wf {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {d l : Nat}
    {T : Ty} (h : c.prog.memberTy d l = some T) : T.WF c.prog d :=
  hS.planned.haccepted.htyped.member_wf h

theorem RangeOf.elem_wf (P : Program) (D : Nat) (r : RangeOf) :
    Elem.WF P D r.elem ↔ r.WF P := by
  cases r <;> simp [RangeOf.elem, Elem.WF, RangeOf.WF]

theorem WellTyped.expression_wf {P : Program} {A : Annotations} (typed : WellTyped P A)
    {Γ : Scope} {e : Expr} {T : Ty} (hb : ∀ T' ∈ Γ.binders, T'.WF P Γ.definition)
    (h : Typed P Γ e T) : T.WF P Γ.definition := by
  induction h with
  | sub _ _ hw _ => exact hw
  | boolean => trivial
  | number => trivial
  | text => trivial
  | given hT => exact typed.member_wf hT
  | name h => exact typed.member_wf h
  | binder h => exact hb _ (List.mem_of_getElem? h)
  | self hw => exact hw
  | project _ _ hw => exact hw
  | apply _ _ hw => exact hw
  | unit _ _ _ _ _ _ _ hw => exact hw
  | prim _ _ _ hw => exact hw
  | @range _ _ _ r _ _ ihlo _ => exact (RangeOf.elem_wf _ _ r).mp (ihlo hb)
  | @lower _ _ r _ ih => exact (RangeOf.elem_wf _ _ r).mpr (ih hb)
  | @upper _ _ r _ ih => exact (RangeOf.elem_wf _ _ r).mpr (ih hb)
  | member => trivial
  | and => trivial
  | or => trivial
  | choose _ _ _ hw => exact hw
  | violate _ _ _ hw => exact hw
  | list _ hw => exact hw
  | append _ _ hw => exact hw
  | map hl _ ihl ihb => exact ihb (by
      intro T' hT'
      rcases List.mem_cons.mp hT' with rfl | hT'
      · exact ihl hb
      · exact hb T' hT')
  | filter hl _ ihl _ => exact ihl hb
  | sort hl _ _ ihl _ => exact ihl hb
  | find hl _ ihl _ => exact ihl hb
  | any => trivial
  | all => trivial
  | sum _ _ _ hw => exact hw
  | product _ _ hT => rcases hT with rfl | rfl <;> trivial
  | top hl _ ihl _ => exact ihl hb
  | first hl ih => exact ih hb
  | last hl ih => exact ih hb
  | unique => trivial
  | index _ _ _ hw => exact hw
  | lookup _ _ _ hw => exact hw

theorem typedWF : TypedWF :=
  fun _ _ _ _ _ _ hS hb h => hS.planned.haccepted.htyped.expression_wf hb h

end Lemma.Ir
