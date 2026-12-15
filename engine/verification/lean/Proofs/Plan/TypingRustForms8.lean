module
public import Proofs.Plan.TypingRustForms7
public import Proofs.Plan.PremisesBasic

/-! `prim` of `Typer::combine`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

/-- What a node says about the literal that its expression is. -/
theorem typ_lit_rep {nodes : List ir.program.Node} {j : Nat} {e : Expr}
    (h : ExprRep nodes j e) :
    ∃ n, nodes[j]? = some n ∧
      (∀ r, n = .Number r → Rational.Wf r ∧ e.lit? = some (Rational.toQ r)) ∧
      ((∀ r, n ≠ .Number r) → e.lit? = none) := by
  obtain ⟨n, hn⟩ := PremNode_of_rep h
  refine ⟨n, hn, fun r hr => ?_, fun hne => ?_⟩
  · subst hr
    cases h <;> simp_all [Expr.lit?]
  · cases h <;> first | (simp_all [Expr.lit?]; done) | (exfalso; simp_all; done) | (exfalso; exact hne _ (Option.some.inj (hn.symm.trans ‹nodes[j]? = some (ir.program.Node.Number _)›)))

theorem typ_literal_at (N : TypesNeeds) (rp : ir.program.Program) {j : Usize} {e : Expr}
    (h : ExprRep rp.exprs.nodes.val j.val e) :
    ∃ l, plan.typing.forms.literal_at rp j = .ok l ∧ LitRep l e.lit? := by
  unfold plan.typing.forms.literal_at
  obtain ⟨n, hn, hnum, hnot⟩ := typ_lit_rep h
  rw [typ_vec_index _ _ _ hn]
  simp only [bind_ok]
  cases n with
  | Number q =>
    obtain ⟨hv, hl⟩ := hnum q rfl
    obtain ⟨l, hl', hlr⟩ := N.literalOf q hv
    refine ⟨l, hl', ?_⟩
    rw [hl]; exact hlr
  | _ =>
    have := hnot (fun r h => by cases h)
    exact ⟨_, rfl, by rw [this]; trivial⟩

theorem typ_take_map_succ {α β : Type} (f : α → β) (l : List α) (i : Nat) (hi : i < l.length) :
    (l.take (i + 1)).map f = (l.take i).map f ++ [f l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append]
  rfl

/-- The invariant of the loop of `prim_type`. -/
def PrimInv (ks : List Ty) (ees : List Expr) (n : Nat)
    (q : alloc.vec.Vec ir.syntax.Elem × alloc.vec.Vec plan.types.Literal × Bool × Usize) : Prop :=
  q.2.2.2.val ≤ n ∧ q.1.val.length ≤ q.2.2.2.val ∧ q.2.1.val.length ≤ q.2.2.2.val ∧
    (q.2.2.1 = true → ∃ ts, (ks.take q.2.2.2.val).mapM Typing.elemOf = some ts ∧
      List.Forall₂ ElemRep q.1.val ts ∧
      List.Forall₂ LitRep q.2.1.val ((ees.take q.2.2.2.val).map Expr.lit?)) ∧
    (q.2.2.1 = false → (ks.take q.2.2.2.val).mapM Typing.elemOf = none)

theorem typ_prim_loop (N : TypesNeeds) {rp : ir.program.Program} {es : alloc.vec.Vec Usize}
    {ees : List Expr} (hes : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids es) ees)
    {kids : Slice ir.syntax.Ty} {ks : List Ty} (hk : List.Forall₂ TyRep kids.val ks)
    (hlen : ks.length = ees.length) :
    plan.typing.forms.Typer.prim_type_loop rp (alloc.vec.Vec.deref es) kids
      (alloc.vec.Vec.new ir.syntax.Elem) (alloc.vec.Vec.new plan.types.Literal) true 0#usize ⦃ r =>
      (r.2.2 = true → ∃ ts, ks.mapM Typing.elemOf = some ts ∧ List.Forall₂ ElemRep r.1.val ts ∧
        List.Forall₂ LitRep r.2.1.val (ees.map Expr.lit?)) ∧
      (r.2.2 = false → ks.mapM Typing.elemOf = none) ⦄ := by
  unfold plan.typing.forms.Typer.prim_type_loop plan.typing.forms.Typer.prim_type_loop.body
  have hkl : kids.val.length = ks.length := hk.length_eq
  have hesl : es.val.length = ees.length := by simpa [ids] using hes.length_eq
  have hpost : ∀ q, PrimInv ks ees ks.length q →
      (q.2.2.1 = false ∨ q.2.2.2.val = ks.length) →
      (q.2.2.1 = true → ∃ ts, ks.mapM Typing.elemOf = some ts ∧ List.Forall₂ ElemRep q.1.val ts ∧
        List.Forall₂ LitRep q.2.1.val (ees.map Expr.lit?)) ∧
      (q.2.2.1 = false → ks.mapM Typing.elemOf = none) := by
    rintro ⟨elems, lits, ok1, i⟩ ⟨hi, he, hl, h1, h2⟩ hdone
    simp only at hi he hl h1 h2 hdone ⊢
    constructor
    · intro hok
      have hiend : i.val = ks.length := by
        rcases hdone with h | h
        · rw [hok] at h; simp at h
        · exact h
      obtain ⟨ts, hts, h3, h4⟩ := h1 hok
      rw [hiend, List.take_length] at hts
      refine ⟨ts, hts, h3, ?_⟩
      rw [hiend, hlen, List.take_length] at h4; exact h4
    · intro hok
      exact typ_mapM_none_of_take _ ks i.val (h2 hok)
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec ir.syntax.Elem × alloc.vec.Vec plan.types.Literal × Bool × Usize) =>
      ks.length - q.2.2.2.val)
    (inv := PrimInv ks ees ks.length)
  · rintro ⟨elems, lits, ok1, i⟩ hinv
    have hinv' := hinv
    obtain ⟨hi, he, hl, h1, h2⟩ := hinv
    simp only at hi he hl h1 h2 ⊢
    by_cases hok : ok1 = true
    · subst hok
      simp only [↓reduceIte]
      split_ifs with hlt
      · have hs : i.val < ks.length := by
          have : i.val < (Slice.len kids).val := hlt
          simpa [hkl] using this
        obtain ⟨t, K, ht, hK, hkr⟩ := typ_kid hk i hs
        rw [ht]
        simp only [bind_ok]
        obtain ⟨ts, hts, hrel1, hrel2⟩ := h1 rfl
        have hsucc := typ_mapM_take_succ Typing.elemOf ks i.val hs
        have hKi : ks[i.val] = K := by
          rw [List.getElem?_eq_getElem hs] at hK; exact Option.some.inj hK
        rw [hKi] at hsucc
        rcases typ_elem_of_cases N hkr with ⟨E, e, rfl, he', her⟩ | ⟨hn', he'⟩
        · rw [he']
          simp only [bind_ok]
          have hmax : ks.length ≤ Usize.max := by
            have h1 : kids.val.length ≤ Usize.max := kids.property
            omega
          have hpl1 : elems.val.length < Usize.max := by omega
          have hpl2 : lits.val.length < Usize.max := by omega
          step as ⟨elems2, hpe⟩
          obtain ⟨a, b, ha, hb, hr⟩ := typ_forall₂_nth hes i.val (by simp [ids]; omega)
          have hesi : i.val < es.val.length := by omega
          have hg : (alloc.vec.Vec.deref es).val[i.val]? = some es.val[i.val] := by
            simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
          rw [typ_slice_index _ i _ hg]
          simp only [bind_ok]
          have hab : a = es.val[i.val].val := by
            simp only [ids, List.getElem?_map, List.getElem?_eq_getElem hesi, Option.map_some,
              Option.some.injEq] at ha
            exact ha.symm
          obtain ⟨l, hl, hlr⟩ := typ_literal_at N rp (j := es.val[i.val]) (e := b)
            (by rw [← hab]; exact hr)
          rw [hl]
          simp only [bind_ok]
          step as ⟨lits2, hpl⟩
          step as ⟨i3, hi3⟩
          have hbi : ees[i.val] = b := by
            rw [List.getElem?_eq_getElem (by omega)] at hb; exact Option.some.inj hb
          refine ⟨⟨by dsimp only; omega, by dsimp only; simp [hpe]; omega,
            by dsimp only; simp [hpl]; omega, fun _ => ⟨ts ++ [E], ?_, ?_, ?_⟩,
            fun h => by simp at h⟩, by omega⟩
          · dsimp only
            rw [hi3, hsucc, hts]; simp [Typing.elemOf]
          · dsimp only
            rw [hpe]
            exact List.rel_append hrel1 (List.Forall₂.cons her List.Forall₂.nil)
          · dsimp only
            rw [hpl, hi3, typ_take_map_succ _ _ _ (by omega), hbi]
            exact List.rel_append hrel2 (List.Forall₂.cons hlr List.Forall₂.nil)
        · rw [he']
          simp only [bind_ok]
          step as ⟨i3, hi3⟩
          have hfail : (ks.take (i.val + 1)).mapM Typing.elemOf = none := by
            rw [hsucc, hts]
            cases K <;> simp_all [Typing.elemOf]
          refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            fun h => by simp at h, fun _ => by dsimp only; rw [hi3]; exact hfail⟩, by omega⟩
      · have : i.val = ks.length := by
          have : ¬ i.val < (Slice.len kids).val := hlt
          simp [hkl] at this; omega
        refine (spec_ok _).mpr ?_
        exact ⟨fun h => (hpost _ hinv' (Or.inr this)).1 h, fun h => (hpost _ hinv' (Or.inr this)).2 h⟩
    · have hf : ok1 = false := by simpa using hok
      subst hf
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (spec_ok _).mpr ?_
      exact ⟨fun h => (hpost _ hinv' (Or.inl rfl)).1 h, fun h => (hpost _ hinv' (Or.inl rfl)).2 h⟩
  · have hn1 : (alloc.vec.Vec.new ir.syntax.Elem).val = [] := rfl
    have hn2 : (alloc.vec.Vec.new plan.types.Literal).val = [] := rfl
    refine ⟨by simp, by simp [hn1], by simp [hn2], fun _ => ⟨[], by simp, ?_, ?_⟩,
      fun h => by simp at h⟩
    · rw [hn1]; exact List.Forall₂.nil
    · rw [hn2]; simp

theorem typ_wf_fits64 {P : Program} {d : Dimension} (h : Meas.WF P (.dimension d)) :
    Dimension.Fits64 d := by
  obtain ⟨-, h2⟩ := h
  intro m
  by_cases hm : m ∈ d.support
  · obtain ⟨-, h3, h4⟩ := h2 m hm
    constructor <;> omega
  · have : d m = 0 := by simpa using hm
    rw [this]; constructor <;> norm_num

theorem typ_mapM_length {α β : Type} (f : α → Option β) (l : List α) (r : List β)
    (h : l.mapM f = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => simp at h; subst h; rfl
  | cons a t ih =>
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hr : t.mapM f with
      | none => simp [hfa, hr] at h
      | some rs =>
        simp [hfa, hr] at h
        subst h
        simp [ih rs hr]

theorem typ_prim_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {D : Nat}
    {bs : List Ty} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (op : ir.syntax.Op) {es : alloc.vec.Vec Usize} {ees : List Expr}
    (hes : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids es) ees)
    {kids : Slice ir.syntax.Ty} {ks : List Ty} (hk : List.Forall₂ TyRep kids.val ks)
    (hlen : ks.length = ees.length) :
    ∃ o, plan.typing.forms.Typer.prim_type self rp op (alloc.vec.Vec.deref es) kids = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.prim (opIr op) ees) ks) := by
  unfold plan.typing.forms.Typer.prim_type
  obtain ⟨⟨elems, lits, ok1⟩, hx, hpost⟩ := typ_spec_ok (typ_prim_loop N hes hk hlen)
  rw [hx]
  simp only [bind_ok]
  by_cases hok : ok1 = true
  · obtain ⟨ts, hts, hrel1, hrel2⟩ := hpost.1 hok
    subst hok
    show ∃ o, (do
        let o ← plan.types.op_type op (alloc.vec.Vec.deref elems) (alloc.vec.Vec.deref lits)
        match o with
        | none => ok none
        | some e => do
          let b ← plan.typing.Typer.wf_elem self rp e
          if b = true then ok (some (ir.syntax.Ty.Elem e)) else ok none) = .ok o ∧
        OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.prim (opIr op) ees) ks)
    have hr1 : List.Forall₂ ElemRep (alloc.vec.Vec.deref elems).val ts := by
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hrel1
    have hr2 : List.Forall₂ LitRep (alloc.vec.Vec.deref lits).val (ees.map Expr.lit?) := by
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hrel2
    have htl : ts.length = (ees.map Expr.lit?).length := by
      have h1 := hrel1.length_eq
      have h2 := hrel2.length_eq
      have h3 : ts.length = ks.length := by
        have := typ_mapM_length Typing.elemOf ks ts hts
        exact this
      simp at h2 ⊢; omega
    obtain ⟨o, ho, hom⟩ := N.opType hI.2.2.2.2.1.1 op (alloc.vec.Vec.deref elems) (alloc.vec.Vec.deref lits) ts
      (ees.map Expr.lit?) hr1 hr2 htl
    rw [ho]
    simp only [bind_tc_ok]
    have hlen2 : ees.length = ks.length := hlen.symm
    cases o with
    | none =>
      refine ⟨none, by simp, ?_⟩
      simp only [Typing.comb, hts]
      rcases hom with h | h
      · rw [h]; trivial
      · cases hh : Lemma.Ir.opType (opIr op) (ts.zip (ees.map Expr.lit?)) with
        | none => trivial
        | some E =>
          obtain ⟨d, rfl, hnf⟩ := h E hh
          simp only []
          split_ifs with hw
          · exact absurd (typ_wf_fits64 hw.1) hnf
          · trivial
    | some e =>
      obtain ⟨E, her, hopt⟩ := hom
      obtain ⟨b, hb, hbi⟩ := typ_wf_elem N self e hI hD her
      dsimp only
      rw [hb]
      simp only [bind_tc_ok]
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        refine ⟨some (.Elem e), by simp, ?_⟩
        simp only [Typing.comb, hts, hopt]
        split_ifs with hh
        · exact her
        · exact absurd ⟨hbi.mp hbt, by simp [hlen2]⟩ hh
      · have : ¬ E.WF P D := fun h => hbt (hbi.mpr h)
        simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        refine ⟨none, by simp, ?_⟩
        simp only [Typing.comb, hts, hopt]
        split_ifs with hh
        · exact absurd hh.1 this
        · trivial
  · have hf : ok1 = false := by simpa using hok
    have hn := hpost.2 hf
    refine ⟨none, by simp [hf], ?_⟩
    simp [Typing.comb, hn, OptRep]

end Lemma.Link
