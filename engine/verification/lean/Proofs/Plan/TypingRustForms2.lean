module
public import Proofs.Plan.TypingRustForms1
public import Proofs.Plan.TypesWf1
public import Proofs.Plan.MeasuresDimLoops
public import Proofs.PlanRoom

/-! The leaves and the forms with a table lookup of `Typer::combine`: `given`, `name`, `self`,
`binder`, `project`, `apply`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

/-- `declared_type`: the declared type of the member, when it is well formed. -/
theorem typ_declared_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {label : Usize}
    {l D : Nat} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) (hD : NatRep self.definition D) (hl : NatRep label l) :
    ∃ o, plan.typing.forms.Typer.declared_type self index rp label = .ok o ∧
      OptRep TyRep o (match P.memberTy D l with
        | some T => if Ty.WF P D T then some T else none
        | none => none) := by
  unfold plan.typing.forms.Typer.declared_type
  obtain ⟨r, hr, hrr⟩ := typ_indexed_member_ty hI.1 hxidx hD hl
  rw [hr]
  simp only [bind_ok]
  cases hm : P.memberTy D l with
  | none =>
    rw [hm] at hrr
    have := typ_optRep_none_r hrr
    subst this
    exact ⟨none, by simp, trivial⟩
  | some T =>
    rw [hm] at hrr
    obtain ⟨t, rfl, htr⟩ := typ_optRep_some' hrr
    simp only
    obtain ⟨b, hb, hbi⟩ := typ_wf N self t hI hD htr
    rw [hb]
    simp only [bind_ok]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      simp only [hbi.mp hbt, ↓reduceIte]
      exact ⟨some t, rfl, htr⟩
    · have : ¬ T.WF P D := fun h => hbt (hbi.mpr h)
      simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      exact ⟨none, rfl, by simp [this, OptRep]⟩

theorem typ_check (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {h w : ir.syntax.Ty}
    {H W : Ty} {D : Nat} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (hH : TyRep h H) (hW : TyRep w W) :
    Decides (plan.typing.Typer.check self rp h w) (Typing.check P D H W) :=
  check_proof N rp ra P A self h w H W D hI hD hH hW

/-- `given_type`. -/
theorem typ_given_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {label : Usize}
    {l D : Nat} {bs : List Ty} {fb : Option Expr} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index)
    (hD : NatRep self.definition D) (hl : NatRep label l) {kids : Slice ir.syntax.Ty}
    {ks : List Ty} (hk : List.Forall₂ TyRep kids.val ks) (hlen : ks.length = fb.toList.length) :
    ∃ o, plan.typing.forms.Typer.given_type self index rp label fb.isSome kids = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.given l fb) ks) := by
  unfold plan.typing.forms.Typer.given_type
  obtain ⟨o, ho, hor⟩ := typ_declared_type N self hI hxidx hD hl
  rw [ho]
  simp only [bind_ok]
  cases hm : P.memberTy D l with
  | none =>
    rw [hm] at hor
    have := typ_optRep_none_r hor
    subst this
    exact ⟨none, by simp, by simp [Typing.comb, hm, OptRep]⟩
  | some T =>
    rw [hm] at hor
    by_cases hw : T.WF P D
    · simp only [hw, ↓reduceIte] at hor
      obtain ⟨t, rfl, htr⟩ := typ_optRep_some' hor
      cases fb with
      | none =>
        exact ⟨some t, by simp, by simp [Typing.comb, hm, hw, OptRep, htr]⟩
      | some e =>
        obtain ⟨k, hks⟩ : ∃ k, ks = [k] := by
          match ks, hlen with
          | [k], _ => exact ⟨k, rfl⟩
        subst hks
        obtain ⟨t1, K, ht1, hK, hkr⟩ := typ_kid hk 0#usize (by simp)
        simp only [Option.isSome_some, ↓reduceIte, ht1, bind_ok]
        obtain ⟨b, hb, hbi⟩ := typ_check N self hI hD hkr htr
        simp at hK; subst hK
        rw [hb]
        simp only [bind_ok]
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte]
          exact ⟨some t, by simp, by simp [Typing.comb, hm, hw, hbi.mp hbt, OptRep, htr]⟩
        · have : ¬ Typing.check P D k T := fun h => hbt (hbi.mpr h)
          simp only [hbt, Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, by simp, by simp [Typing.comb, hm, hw, this, OptRep]⟩
    · simp only [hw, ↓reduceIte] at hor
      have := typ_optRep_none_r hor
      subst this
      cases fb <;> exact ⟨none, by simp, by simp [Typing.comb, hm, hw, OptRep]⟩

theorem typ_setrep_forall {v : alloc.vec.Vec Usize} {s : Finset Nat} (hs : SetRep v s)
    (Pr : Nat → Prop) :
    (∀ j, j < v.val.length → ∃ x, v.val[j]? = some x ∧ Pr x.val) ↔ ∀ d ∈ s, Pr d := by
  obtain ⟨_, _, rfl⟩ := hs
  constructor
  · intro h d hd
    simp only [List.mem_toFinset, ids, List.mem_map] at hd
    obtain ⟨x, hx, rfl⟩ := hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨y, hy, hp⟩ := h j hj
    rw [List.getElem?_eq_getElem hj] at hy
    cases hy; exact hp
  · intro h j hj
    exact ⟨v.val[j], by simp, h _ (by simp [ids]; exact ⟨_, List.getElem_mem hj, rfl⟩)⟩

theorem typ_member_below (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {d label : Usize}
    {dl l : Nat} {t : ir.syntax.Ty} {T : Ty} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index)
    (hd : NatRep d dl) (hl : NatRep label l) (ht : TyRep t T) :
    Decides (plan.typing.forms.Typer.member_below self index rp d label t)
      (∃ T', P.memberTy dl l = some T' ∧ Ty.Sub T'.callee T) := by
  unfold plan.typing.forms.Typer.member_below
  obtain ⟨r, hr, hrr⟩ := typ_indexed_member_ty hI.1 hxidx hd hl
  rw [hr]
  simp only [bind_ok]
  cases hm : P.memberTy dl l with
  | none =>
    rw [hm] at hrr
    have := typ_optRep_none_r hrr
    subst this
    exact ⟨false, rfl, by simp⟩
  | some M =>
    rw [hm] at hrr
    obtain ⟨m, rfl, hmr⟩ := typ_optRep_some' hrr
    simp only
    obtain ⟨b, hb, hbi⟩ := N.calleeSub _ _ _ _ hmr ht
    exact ⟨b, hb, by simpa using hbi⟩

theorem typ_project_loop (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {label : Usize}
    {l : Nat} {t : ir.syntax.Ty} {T : Ty} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) (hl : NatRep label l)
    (ht : TyRep t T) {sv : alloc.vec.Vec Usize} {sl : Finset Nat} (hs : SetRep sv sl)
    (ok1 : Bool) :
    plan.typing.forms.Typer.project_type_loop self index rp ok1 label (alloc.vec.Vec.deref sv) t 0#usize ⦃
      r => r = true ↔ (ok1 = true ∧ ∀ d ∈ sl, ∃ T', P.memberTy d l = some T' ∧ Ty.Sub T'.callee T) ⦄ := by
  unfold plan.typing.forms.Typer.project_type_loop
  have hn : (Slice.len (alloc.vec.Vec.deref sv)).val = sv.val.length := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have := typ_loop_all (n := sv.val.length) (ok1 := ok1) (Slice.len (alloc.vec.Vec.deref sv)) hn
    (fun i => do
      let i2 ← Slice.index_usize (alloc.vec.Vec.deref sv) i
      plan.typing.forms.Typer.member_below self index rp i2 label t)
    (fun j => ∃ x, sv.val[j]? = some x ∧ ∃ T', P.memberTy x.val l = some T' ∧ Ty.Sub T'.callee T) ?_
    (fun ok1 i => plan.typing.forms.Typer.project_type_loop.body self index rp label
      (alloc.vec.Vec.deref sv) t ok1 i) ?_ 0#usize (by simp)
  · refine spec_mono this ?_
    intro r hr
    rw [hr]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← typ_setrep_forall hs]
      exact fun j hj => h2 j (Nat.zero_le _) hj
    · rintro ⟨h1, h2⟩
      rw [← typ_setrep_forall hs] at h2
      exact ⟨h1, fun j _ hj => h2 j hj⟩
  · intro _ i hi
    have hg : (alloc.vec.Vec.deref sv).val[i.val]? = some sv.val[i.val] := by
      simp [alloc.vec.Vec.deref, hi]
    rw [typ_slice_index _ i _ hg]
    simp only [bind_ok]
    have hx : NatRep sv.val[i.val] sv.val[i.val].val :=
      ⟨rfl, (hs.2.1 _ (by simp [ids]; exact ⟨_, List.getElem_mem hi, rfl⟩)).trans_le nodeLimit_room.2⟩
    refine spec_mono (PremSpec_of_decides (typ_member_below N self hI hxidx hx hl ht)) ?_
    intro b hb
    rw [hb]
    refine ⟨fun h => ⟨_, by simp, h⟩, ?_⟩
    rintro ⟨y, hy, h⟩
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hy
    subst hy; exact h
  · intro ok1 i
    unfold plan.typing.forms.Typer.project_type_loop.body
    dsimp only
    split_ifs
    · rw [Std.bind_assoc]
    · rfl
    · rfl

/-- `project_type`. -/
theorem typ_project_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {label : Usize}
    {l D : Nat} {bs : List Ty} {x : Expr} {e t : ir.syntax.Ty} {K T : Ty}
    (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) (hD : NatRep self.definition D) (hl : NatRep label l)
    (he : TyRep e K) (ht : TyRep t T) {sv : alloc.vec.Vec Usize} {sl : Finset Nat}
    (hs : SetRep sv sl) :
    ∃ b, plan.typing.Typer.check self rp e (.Elem (.Inst sv)) = ok b ∧
      ∃ o, plan.typing.forms.Typer.project_type self index rp b label (alloc.vec.Vec.deref sv) t = .ok o ∧
        OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.project x l sl T) [K]) := by
  obtain ⟨b1, hb1, hb1i⟩ := typ_check N self hI hD he (W := .elem (.inst sl))
    (w := .Elem (.Inst sv)) hs
  refine ⟨b1,hb1,?_⟩
  unfold plan.typing.forms.Typer.project_type
  obtain ⟨b2, hb2, hb2i⟩ := Lemma.Proofs.spec_imp_exists (typ_project_loop N self hI hxidx hl ht hs b1)
  rw [hb2]
  simp only [bind_ok]
  obtain ⟨b3, hb3, hb3i⟩ := typ_wf N self t hI hD ht
  have hall : (b2 = true ↔ Typing.check P D K (.elem (.inst sl)) ∧
      ∀ d ∈ sl, ∃ T', P.memberTy d l = some T' ∧ Ty.Sub T'.callee T) := by
    rw [hb2i, hb1i]
  by_cases hb2t : b2 = true
  · simp only [hb2t, ↓reduceIte]
    rw [hb3]
    simp only [bind_ok]
    by_cases hb3t : b3 = true
    · simp only [hb3t, ↓reduceIte]
      refine ⟨some t, rfl, ?_⟩
      have := hall.mp hb2t
      simp only [Typing.comb]
      split_ifs with hh
      · exact ht
      · exact absurd ⟨this.1, this.2, hb3i.mp hb3t⟩ hh
    · have : ¬ T.WF P D := fun h => hb3t (hb3i.mpr h)
      simp only [hb3t, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      simp [Typing.comb, this, OptRep]
  · simp only [hb2t, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    have : ¬ (Typing.check P D K (.elem (.inst sl)) ∧
      ∀ d ∈ sl, ∃ T', P.memberTy d l = some T' ∧ Ty.Sub T'.callee T) := fun h => hb2t (hall.mpr h)
    simp only [Typing.comb]
    split_ifs with hh
    · exact absurd ⟨hh.1, hh.2.1⟩ this
    · trivial

/-- `is_given`: the first member with the label has a `given` as its expression. -/
theorem typ_is_given {rp ra P A} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) {f label : Usize} {fl l : Nat}
    (hf : NatRep f fl) (hl : NatRep label l) :
    Decides (plan.typing.forms.is_given index rp f label)
      ((((P.definitions[fl]?).bind (·.member l)).any (·.expr.IsGiven)) = true) := by
  unfold plan.typing.forms.is_given
  obtain ⟨hD1, hD2⟩ := typ_def_of hI.1 hf
  cases hD : P.definitions[fl]? with
  | none =>
    have hn := hD2 hD
    have : ¬ f < alloc.vec.Vec.len rp.definitions := by
      intro hlt
      have : f.val < rp.definitions.val.length := hlt
      have := List.getElem?_eq_none_iff.mp hn
      omega
    simp only [this, ↓reduceIte]
    exact ⟨false, rfl, by simp⟩
  | some D =>
    obtain ⟨rd, hrd, hdef⟩ := hD1 D hD
    have hlt : f < alloc.vec.Vec.len rp.definitions := by
      have : f.val < rp.definitions.val.length := by
        by_contra hc; rw [List.getElem?_eq_none_iff.mpr (by omega)] at hrd; simp at hrd
      exact this
    simp only [hlt, ↓reduceIte, typ_declaration hxidx hrd, Lemma.Machine.scan_vec_index_ok _ _ _ hrd, bind_ok]
    obtain ⟨o, ho, hq⟩ := Lemma.Proofs.spec_imp_exists (typ_find_member rd label)
    rw [ho]
    simp only [bind_ok]
    have hrel := typ_find_rel hdef.1 (fun m => decide (m.label = label))
      (fun m => decide (m.label = l)) (fun a b hr => by
        simp only [decide_eq_decide]; exact (typ_natrep_eq hr.1 hl))
    cases o with
    | none =>
      rw [hq] at hrel
      have := typ_optRep_none hrel
      exact ⟨false, rfl, by simp [Definition.member, this]⟩
    | some i =>
      obtain ⟨m, hm, hf'⟩ := hq
      rw [hf'] at hrel
      obtain ⟨M, hM, hmr⟩ := typ_optRep_some hrel
      simp only [Lemma.Machine.scan_vec_index_ok _ _ _ hm, bind_ok]
      have hex := hmr.2.2.2.1
      obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hex
      rw [Lemma.Machine.scan_vec_index_ok _ _ _ (by exact hn)]
      simp only [bind_ok]
      have hg := PremGiven_of_rep hex
      simp only [Definition.member, hM, Option.bind_some, Option.any_some]
      rw [hn] at hg
      cases n <;> first | exact ⟨true, rfl, by simp [← hg]⟩ | exact ⟨false, rfl, by simp [← hg]⟩

theorem typ_zip_forall {α β : Type} (a : List α) (b : List β) (hl : a.length = b.length)
    (R : α → β → Prop) :
    (∀ p ∈ a.zip b, R p.1 p.2) ↔
      ∀ j, j < a.length → ∃ x y, a[j]? = some x ∧ b[j]? = some y ∧ R x y := by
  constructor
  · intro h j hj
    refine ⟨a[j], b[j]'(by omega), by simp, by simp, h (a[j], b[j]'(by omega)) ?_⟩
    exact List.mem_iff_getElem?.mpr ⟨j, by simp [hj, hl ▸ hj]⟩
  · intro h p hp
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
    rw [List.getElem?_zip_eq_some] at hj
    obtain ⟨x, y, hx, hy, hr⟩ := h j (by have := (List.getElem?_eq_some_iff.mp hj.1).1; omega)
    have h1 : x = p.1 := Option.some.inj (hx.symm.trans hj.1)
    have h2 : y = p.2 := Option.some.inj (hy.symm.trans hj.2)
    rw [← h1, ← h2]; exact hr

theorem typ_args_nth {nodes : List ir.program.Node} (rargs : List ir.program.Argument)
    {ars : List (Nat × Expr)} (h : ArgsRep nodes rargs ars) :
    rargs.length = ars.length ∧ ∀ j, j < rargs.length → ∃ a l e, rargs[j]? = some a ∧
      ars[j]? = some (l, e) ∧ NatRep a.label l ∧ ExprRep nodes a.expr.val e := by
  induction rargs generalizing ars with
  | nil => cases h; simp
  | cons a xs ih =>
    cases h with
    | cons hl he hr =>
      obtain ⟨ih1, ih2⟩ := ih hr
      refine ⟨by simp [ih1], fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨_, _, _, by simp, by simp, hl, he⟩
      | succ j =>
        obtain ⟨a', l', e', h1, h2, h3, h4⟩ := ih2 j (by simpa using hj)
        exact ⟨a', l', e', by simpa using h1, by simpa using h2, h3, h4⟩

theorem typ_argument_ok (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {f label : Usize}
    {fl l D : Nat} {kid : ir.syntax.Ty} {K : Ty} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index)
    (hD : NatRep self.definition D) (hf : NatRep f fl) (hl : NatRep label l) (hk : TyRep kid K) :
    Decides (plan.typing.forms.Typer.argument_ok self index rp f label kid)
      (∃ T, P.memberTy fl l = some T ∧
        ((((P.definitions[fl]?).bind (·.member l)).any (·.expr.IsGiven)) = true) ∧
        Typing.check P D K T) := by
  unfold plan.typing.forms.Typer.argument_ok
  obtain ⟨r, hr, hrr⟩ := typ_indexed_member_ty hI.1 hxidx hf hl
  rw [hr]
  simp only [bind_ok]
  cases hm : P.memberTy fl l with
  | none =>
    rw [hm] at hrr
    have := typ_optRep_none_r hrr
    subst this
    exact ⟨false, rfl, by simp⟩
  | some T =>
    rw [hm] at hrr
    obtain ⟨t, rfl, htr⟩ := typ_optRep_some' hrr
    simp only
    obtain ⟨b, hb, hbi⟩ := typ_check N self hI hD hk htr
    rw [hb]
    simp only [bind_ok]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      obtain ⟨c, hc, hci⟩ := typ_is_given hI hxidx hf hl
      refine ⟨c, hc, ?_⟩
      rw [hci]
      constructor
      · intro h; exact ⟨T, rfl, h, hbi.mp hbt⟩
      · rintro ⟨T', hT', h, _⟩; exact h
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_exists]
      rintro T' ⟨hT', _, hc⟩
      rw [← Option.some.inj hT'] at hc
      exact hbt (hbi.mpr hc)

/-- The loop of `apply_type`. -/
theorem typ_apply_loop (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {f : Usize}
    {fl D : Nat} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) (hD : NatRep self.definition D) (hf : NatRep f fl)
    {rargs : alloc.vec.Vec ir.program.Argument} {ars : List (Nat × Expr)}
    (hargs : ArgsRep rp.exprs.nodes.val rargs.val ars) {kids : Slice ir.syntax.Ty} {ks : List Ty}
    (hk : List.Forall₂ TyRep kids.val ks) (hlen : ks.length = rargs.val.length) :
    plan.typing.forms.Typer.apply_type_loop self index rp f (alloc.vec.Vec.deref rargs) kids true
      0#usize ⦃ r => r = true ↔ ∀ p ∈ ars.zip ks, ∃ T, P.memberTy fl p.1.1 = some T ∧
        ((((P.definitions[fl]?).bind (·.member p.1.1)).any (·.expr.IsGiven)) = true) ∧
        Typing.check P D p.2 T ⦄ := by
  unfold plan.typing.forms.Typer.apply_type_loop
  obtain ⟨hlen2, hnth⟩ := typ_args_nth _ hargs
  have hn : (Slice.len (alloc.vec.Vec.deref rargs)).val = rargs.val.length := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have := typ_loop_all (n := rargs.val.length) (ok1 := true) (Slice.len (alloc.vec.Vec.deref rargs)) hn
    (fun i => do
      let a ← Slice.index_usize (alloc.vec.Vec.deref rargs) i
      let t ← Slice.index_usize kids i
      plan.typing.forms.Typer.argument_ok self index rp f a.label t)
    (fun j => ∃ a l K, rargs.val[j]? = some a ∧ NatRep a.label l ∧ ks[j]? = some K ∧
      ∃ T, P.memberTy fl l = some T ∧
        ((((P.definitions[fl]?).bind (·.member l)).any (·.expr.IsGiven)) = true) ∧
        Typing.check P D K T) ?_
    (fun ok1 i => plan.typing.forms.Typer.apply_type_loop.body self index rp f
      (alloc.vec.Vec.deref rargs) kids ok1 i) (by typ_body plan.typing.forms.Typer.apply_type_loop.body)
    0#usize (by simp)
  · refine spec_mono this ?_
    intro r hr
    rw [hr]
    have hz := typ_zip_forall ars ks (by omega) (fun (x : Nat × Expr) (K : Ty) => ∃ T,
      P.memberTy fl x.1 = some T ∧
        ((((P.definitions[fl]?).bind (·.member x.1)).any (·.expr.IsGiven)) = true) ∧
        Typing.check P D K T)
    refine Iff.trans ?_ hz.symm
    constructor
    · rintro ⟨-, h⟩ j hj
      obtain ⟨a, l, e, h1, h2, h3, h4⟩ := hnth j (by omega)
      obtain ⟨a', l', K, h1', h3', h4', hq⟩ := h j (Nat.zero_le _) (by omega)
      rw [h1] at h1'; cases h1'
      have : l' = l := by rw [← h3'.1, h3.1]
      subst this
      exact ⟨(l', e), K, by simpa using h2, h4', hq⟩
    · intro h
      refine ⟨rfl, fun j _ hj => ?_⟩
      obtain ⟨a, l, e, h1, h2, h3, h4⟩ := hnth j (by omega)
      obtain ⟨x, K, hx, hK, hq⟩ := h j (by omega)
      rw [h2] at hx; cases hx
      exact ⟨a, l, K, h1, h3, hK, hq⟩
  · intro _ i hi
    have hg : (alloc.vec.Vec.deref rargs).val[i.val]? = some rargs.val[i.val] := by
      simp [alloc.vec.Vec.deref, hi]
    rw [typ_slice_index _ i _ hg]
    simp only [bind_ok]
    obtain ⟨a, l, e, h1, h2, h3, h4⟩ := hnth i.val hi
    obtain ⟨t, K, ht, hK', hkr⟩ := typ_kid hk i (by omega)
    rw [ht]
    simp only [bind_ok]
    have hrg : rargs.val[i.val] = a := by
      rw [List.getElem?_eq_getElem hi] at h1; exact Option.some.inj h1
    refine spec_mono (PremSpec_of_decides (typ_argument_ok N self hI hxidx hD hf
      (by rw [hrg]; exact h3) hkr)) ?_
    intro b hb
    rw [hb]
    constructor
    · intro h; exact ⟨a, l, K, h1, h3, hK', h⟩
    · rintro ⟨a', l', K', h1', h3', hK'', hq⟩
      rw [h1] at h1'; cases h1'
      rw [hK'] at hK''; cases hK''
      have : l' = l := by rw [← h3'.1, h3.1]
      subst this
      exact hq

/-- A raw definition number may be out of range. Only a singleton accepted by the
well-formedness check is used as a set in the inferred type. -/
theorem typ_single_wf {rp ra P A} (self : plan.typing.Typer) {f : Usize} {fl D : Nat}
    (hI : PlanInputs rp ra P A) (hf : NatRep f fl) :
    ∃ v, plan.types.single f = ok v ∧
      (Ty.WF P D (.elem (.inst {fl})) → SetRep v {fl}) ∧
      Decides (plan.typing.Typer.wf self rp (.Elem (.Inst v))) (Ty.WF P D (.elem (.inst {fl}))) := by
  obtain ⟨v, hv, hval⟩ := spec_imp_exists (Meas.single_spec f)
  refine ⟨v, hv, ?_, ?_⟩
  · intro valid
    have inRange : fl < P.definitions.length := valid.2 fl (by simp)
    have room := hI.2.2.2.2.1.items
    have bound := lt_nodeLimit hf.2 (by omega)
    simp [SetRep, ids, hval, hf.1, bound]
  · have hcheck : plan.types.elem_wf rp self.definition (.Inst v) ⦃ r =>
        r = true ↔ Ty.WF P D (.elem (.inst {fl})) ⦄ := by
      unfold plan.types.elem_wf
      step as ⟨b, hb⟩
      have empty : b = false := by simpa [hval] using hb
      simp only [empty, Bool.false_eq_true, ↓reduceIte]
      refine spec_mono (Tt_all_defined rp (alloc.vec.Vec.deref v)) ?_
      intro r hr
      rw [hr]
      simp [deref_val, hval, hf.1, hI.1.1.length_eq, Ty.WF, Elem.WF]
    exact spec_imp_exists hcheck

theorem typ_apply_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {f : Usize}
    {fl D : Nat} {bs : List Ty} {nm : Nat} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index)
    (hD : NatRep self.definition D) (hf : NatRep f fl)
    {rargs : alloc.vec.Vec ir.program.Argument} {ars : List (Nat × Expr)}
    (hargs : ArgsRep rp.exprs.nodes.val rargs.val ars) {kids : Slice ir.syntax.Ty} {ks : List Ty}
    (hk : List.Forall₂ TyRep kids.val ks) (hlen : ks.length = ars.length) :
    ∃ v, plan.types.single f = ok v ∧
      ∃ o, plan.typing.forms.Typer.apply_type self index rp f (alloc.vec.Vec.deref rargs) kids
        (.Elem (.Inst v)) = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.apply fl nm ars) ks) := by
  obtain ⟨v, hv, hvr, b2, hb2, hb2i⟩ := typ_single_wf (D := D) self hI hf
  refine ⟨v,hv,?_⟩
  unfold plan.typing.forms.Typer.apply_type
  have hlen' : ks.length = rargs.val.length := by rw [hlen, (typ_args_nth _ hargs).1]
  obtain ⟨b1, hb1, hb1i⟩ := Lemma.Proofs.spec_imp_exists (typ_apply_loop N self hI hxidx hD hf hargs hk hlen')
  rw [hb1]
  simp only [bind_ok]
  have hcond : (b1 = true ∧ b2 = true) ↔ (ars.length = ks.length ∧
      (∀ p ∈ ars.zip ks, ∃ T, P.memberTy fl p.1.1 = some T ∧
        ((((P.definitions[fl]?).bind (·.member p.1.1)).any (·.expr.IsGiven)) = true) ∧
        Typing.check P D p.2 T) ∧ Ty.WF P D (.elem (.inst {fl}))) := by
    rw [hb1i, hb2i]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hlen.symm, h1, h2⟩
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  by_cases h1 : b1 = true
  · simp only [h1, ↓reduceIte]
    rw [hb2]
    simp only [bind_ok]
    by_cases h2 : b2 = true
    · simp only [h2, ↓reduceIte]
      refine ⟨some (.Elem (.Inst v)), rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · exact hvr (hb2i.mp h2)
      · exact absurd (hcond.mp ⟨h1, h2⟩) hh
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · exact absurd (hcond.mpr hh).2 h2
      · trivial
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    simp only [Typing.comb]
    split_ifs with hh
    · exact absurd (hcond.mpr hh).1 h1
    · trivial

end Lemma.Link
