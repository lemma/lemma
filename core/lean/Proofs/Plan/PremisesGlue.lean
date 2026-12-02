module
public import Proofs.Plan.PremisesRequest

/-! The facts of the Rust as the facts of the Lean (`Program.OpenTo`, `Program.RequestRows`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem PremSetRep_single {v : alloc.vec.Vec Usize} {s : Finset Nat} (h : SetRep v s) {dd : Nat} :
    s = {dd} ↔ v.val.length = 1 ∧ ∃ u, v.val[0]? = some u ∧ u.val = dd := by
  obtain ⟨hp, hlt, rfl⟩ := h
  have hnd : (ids v).Nodup := hp.nodup
  constructor
  · intro h
    have hc : (ids v).toFinset.card = 1 := by rw [h]; simp
    rw [List.toFinset_card_of_nodup hnd] at hc
    have hl : v.val.length = 1 := by simpa [ids] using hc
    obtain ⟨u, hu⟩ : ∃ u, v.val = [u] := by
      match hv : v.val, hl with
      | [u], _ => exact ⟨u, rfl⟩
    refine ⟨hl, u, by rw [hu]; rfl, ?_⟩
    simp [ids, hu] at h
    exact h
  · rintro ⟨hl, u, hu, hud⟩
    obtain ⟨u', hu'⟩ : ∃ u', v.val = [u'] := by
      match hv : v.val, hl with
      | [u'], _ => exact ⟨u', rfl⟩
    rw [hu'] at hu
    have : u' = u := Option.some.inj (by simpa using hu)
    subst this
    simp [ids, hu', hud]

/-- `rows_of` against the types of the Lean. -/
theorem PremRowsOf_rep {t : ir.syntax.Ty} {T : Ty} (h : TyRep t T) (dd : Nat) :
    (∃ u, PremRowsOf t = some u ∧ u.val = dd) ↔
      (T = .list (.inst {dd}) ∨ T = .list (.row dd)) := by
  cases t with
  | Elem e => cases T <;> simp [PremRowsOf, TyRep] at h ⊢
  | Keyed a b => cases T <;> simp [PremRowsOf, TyRep] at h ⊢
  | List e =>
    cases T with
    | list f =>
      cases e with
      | Boolean => cases f <;> simp [PremRowsOf, TyRep, ElemRep] at h ⊢
      | Number => cases f <;> simp [PremRowsOf, TyRep, ElemRep] at h ⊢
      | Text => cases f <;> simp [PremRowsOf, TyRep, ElemRep] at h ⊢
      | Measure m => cases f <;> simp [PremRowsOf, TyRep, ElemRep] at h ⊢
      | Range r => cases f <;> simp [PremRowsOf, TyRep, ElemRep] at h ⊢
      | Inst v =>
        cases f with
        | inst s =>
          simp only [TyRep, ElemRep] at h
          have := PremSetRep_single h (dd := dd)
          simp only [PremRowsOf]
          constructor
          · rintro ⟨u, hu, hud⟩
            left
            by_cases hl : v.val.length = 1
            · simp only [hl, ↓reduceIte] at hu
              simp only [Ty.list.injEq, Elem.inst.injEq]
              exact this.mpr ⟨hl, u, hu, hud⟩
            · simp [hl] at hu
          · rintro (hh | hh)
            · simp only [Ty.list.injEq, Elem.inst.injEq] at hh
              obtain ⟨hl, u, hu, hud⟩ := this.mp hh
              exact ⟨u, by simp only [hl, ↓reduceIte]; exact hu, hud⟩
            · simp at hh
        | _ => simp [TyRep, ElemRep] at h
      | Row r =>
        cases f with
        | row r' =>
          simp only [TyRep, ElemRep, NatRep] at h
          obtain ⟨h1, _⟩ := h
          subst h1
          simp [PremRowsOf]
        | _ => simp [TyRep, ElemRep] at h
    | _ => simp [TyRep] at h

theorem PremForall₂_mem {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {a : α} (ha : a ∈ l) : ∃ b ∈ m, R a b := by
  induction h with
  | nil => simp at ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hrb⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

theorem PremForall₂_mem' {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {b : β} (hb : b ∈ m) : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hra⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hra⟩

theorem PremWf_of_rep {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) : PremWf rp := by
  intro rd hrd rm hrm
  obtain ⟨D, _, hD⟩ := PremForall₂_mem h.1 hrd
  obtain ⟨m, _, hm⟩ := PremForall₂_mem hD.1 hrm
  exact PremNode_of_rep hm.2.2.2

theorem PremLength_of_rep {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) :
    rp.definitions.val.length = P.definitions.length := h.1.length_eq

/-- The member `i` of the definition `d`, in the Rust and in the Lean. -/
theorem PremMemberAt_of_rep {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    {d i : Nat} {D : Definition} {m : MemberDecl} (hD : P.definitions[d]? = some D)
    (hm : D.members[i]? = some m) :
    ∃ rd rm, rp.definitions.val[d]? = some rd ∧ rd.members.val[i]? = some rm ∧
      MemberRep rp.exprs.nodes.val rm m := by
  obtain ⟨rd, h1, h2⟩ := PremForall₂_getElem? h.1 d D hD
  obtain ⟨rm, h3, h4⟩ := PremForall₂_getElem? h2.1 i m hm
  exact ⟨rd, rm, h1, h3, h4⟩

theorem PremGv_iff {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) {d i : Nat}
    {D : Definition} {m : MemberDecl} (hD : P.definitions[d]? = some D)
    (hm : D.members[i]? = some m) : PremGv rp d i ↔ m.expr.IsGiven := by
  obtain ⟨rd, rm, h1, h2, h3⟩ := PremMemberAt_of_rep h hD hm
  rw [← PremGiven_of_rep h3.2.2.2]
  constructor
  · rintro ⟨rd', rm', u, f, a1, a2, a3⟩
    rw [h1] at a1; have := Option.some.inj a1; subst this
    rw [h2] at a2; have := Option.some.inj a2; subst this
    exact ⟨u, f, a3⟩
  · rintro ⟨u, f, a3⟩
    exact ⟨rd, rm, u, f, h1, h2, a3⟩

theorem PremArgsRep_labels {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) :
    ars.map Prod.fst = args.map (fun a => a.label.val) := by
  induction args generalizing ars with
  | nil => cases h; rfl
  | cons a rest ih =>
    cases h with
    | cons hl he hr => simp [hl.1.symm, ih hr]

theorem PremApp_node {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {a : plan.occurrences.Application} {x : Nat × Nat × List (Nat × Expr) × Bool × Ann}
    (h : ApplicationRep rp ra a x) :
    ∃ (f n : Usize) (args : alloc.vec.Vec ir.program.Argument),
      rp.exprs.nodes.val[a.expr.val]? = some (ir.program.Node.Apply f n args) ∧
      ArgsRep rp.exprs.nodes.val args.val x.2.2.1 ∧ NatRep f x.2.1 := by
  obtain ⟨_, _, ⟨n, hn⟩, _⟩ := h
  cases hn with
  | apply h hd hn' ha => exact ⟨_, _, _, h, ha, hd⟩

theorem PremAppsOk_of_rep {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {apps : alloc.vec.Vec plan.occurrences.Application}
    (h : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A)) :
    PremAppsOk rp apps.val := by
  intro k a ha
  obtain ⟨x, hx, hr⟩ := PremForall₂_getElem?' h k a ha
  obtain ⟨f, n, args, hn, _⟩ := PremApp_node hr
  exact ⟨f, n, args, hn⟩

end Lemma.Link
