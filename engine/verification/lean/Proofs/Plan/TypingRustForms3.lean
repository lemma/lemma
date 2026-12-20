module
public import Proofs.Plan.TypingRustForms2

/-! `list`, `violate`, `choose` and `lookup` of `Typer::combine`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

theorem typ_branches_len {nodes : List ir.program.Node} (rb : List ir.program.Branch)
    {bl : List (Expr × Expr)} (h : BranchesRep nodes rb bl) : rb.length = bl.length := by
  induction rb generalizing bl with
  | nil => cases h; rfl
  | cons b xs ih =>
    cases h with
    | cons hc hv hr => simp [ih hr]

/-- `list_type`. -/
theorem typ_list_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {e : ir.syntax.Elem}
    {E : Elem} {D : Nat} {bs : List Ty} {es : List Expr} (hI : PlanInputs rp ra P A)
    (hD : NatRep self.definition D) (he : ElemRep e E) {kids : Slice ir.syntax.Ty} {ks : List Ty}
    (hk : List.Forall₂ TyRep kids.val ks) (hlen : ks.length = es.length) :
    ∃ o, plan.typing.forms.Typer.list_type self rp e kids = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.list es E) ks) := by
  unfold plan.typing.forms.Typer.list_type
  obtain ⟨e1, he1, her1⟩ := N.cloneElem _ _ he
  rw [he1]
  simp only [bind_ok]
  have hn : (Slice.len kids).val = ks.length := by simpa using hk.length_eq
  have hl := typ_loop_all (n := ks.length) (ok1 := true) (Slice.len kids) hn
    (fun i => do
      let t ← Slice.index_usize kids i
      plan.typing.Typer.check self rp t (ir.syntax.Ty.Elem e1))
    (fun j => ∃ K, ks[j]? = some K ∧ Typing.check P D K (.elem E)) ?_
    (fun ok1 i => plan.typing.forms.Typer.list_type_loop.body self rp kids e1 ok1 i)
    (by typ_body plan.typing.forms.Typer.list_type_loop.body) 0#usize (by simp)
  unfold plan.typing.forms.Typer.list_type_loop
  obtain ⟨b1, hb1, hb1i⟩ := Lemma.Proofs.spec_imp_exists hl
  rw [hb1]
  simp only [bind_ok]
  have hall : b1 = true ↔ ∀ k ∈ ks, Typing.check P D k (.elem E) := by
    rw [hb1i]
    simp only [true_and]
    constructor
    · intro h k hk'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk'
      obtain ⟨K, hK, hc⟩ := h j (Nat.zero_le _) hj
      rw [List.getElem?_eq_getElem hj] at hK; cases hK; exact hc
    · intro h j _ hj
      exact ⟨ks[j], by simp, h _ (List.getElem_mem hj)⟩
  obtain ⟨b2, hb2, hb2i⟩ := typ_wf N self (.List e1) (T := .list E) hI hD her1
  by_cases h1 : b1 = true
  · simp only [h1, ↓reduceIte]
    rw [hb2]
    simp only [bind_ok]
    by_cases h2 : b2 = true
    · simp only [h2, ↓reduceIte]
      refine ⟨some (.List e1), rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · exact her1
      · exact absurd ⟨hlen.symm, hall.mp h1, hb2i.mp h2⟩ hh
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · exact absurd (hb2i.mpr hh.2.2) h2
      · trivial
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    simp only [Typing.comb]
    split_ifs with hh
    · exact absurd (hall.mpr hh.2.1) h1
    · trivial
  · intro _ i hi
    obtain ⟨t, K, ht, hK, hkr⟩ := typ_kid hk i hi
    rw [ht]
    simp only [bind_ok]
    refine spec_mono (PremSpec_of_decides (typ_check N self hI hD hkr (W := .elem E)
      (w := .Elem e1) her1)) ?_
    intro b hb
    rw [hb]
    constructor
    · intro h; exact ⟨K, hK, h⟩
    · rintro ⟨K', hK', h⟩
      rw [hK] at hK'; cases hK'; exact h

/-- `violate_type`. -/
theorem typ_violate_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {t : ir.syntax.Ty}
    {T : Ty} {D g : Nat} {bs : List Ty} {es : List Expr} (hI : PlanInputs rp ra P A)
    (hD : NatRep self.definition D) (ht : TyRep t T) {kids : Slice ir.syntax.Ty} {ks : List Ty}
    (hk : List.Forall₂ TyRep kids.val ks) (hlen : ks.length = es.length) :
    ∃ o, plan.typing.forms.Typer.violate_type self rp t kids = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.violate g es T) ks) := by
  unfold plan.typing.forms.Typer.violate_type plan.typing.forms.Typer.violate_type_loop
  have hn : (Slice.len kids).val = ks.length := by simpa using hk.length_eq
  have hl := typ_loop_all (n := ks.length) (ok1 := true) (Slice.len kids) hn
    (fun i => do
      let t ← Slice.index_usize kids i
      let o ← plan.typing.forms.elem_of t
      match o with
      | none => ok false
      | some e => plan.types.is_argument e)
    (fun j => ∃ K, ks[j]? = some K ∧ ∃ E, K = .elem E ∧ E.IsArgument) ?_
    (fun ok1 i => plan.typing.forms.Typer.violate_type_loop.body kids ok1 i)
    (by typ_body plan.typing.forms.Typer.violate_type_loop.body) 0#usize (by simp)
  obtain ⟨b1, hb1, hb1i⟩ := Lemma.Proofs.spec_imp_exists hl
  rw [hb1]
  simp only [bind_ok]
  have hall : b1 = true ↔ ∀ k ∈ ks, ∃ E, k = .elem E ∧ E.IsArgument := by
    rw [hb1i]
    simp only [true_and]
    constructor
    · intro h k hk'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk'
      obtain ⟨K, hK, hc⟩ := h j (Nat.zero_le _) hj
      rw [List.getElem?_eq_getElem hj] at hK; cases hK; exact hc
    · intro h j _ hj
      exact ⟨ks[j], by simp, h _ (List.getElem_mem hj)⟩
  obtain ⟨b2, hb2, hb2i⟩ := typ_wf N self t hI hD ht
  by_cases h1 : b1 = true
  · simp only [h1, ↓reduceIte]
    rw [hb2]
    simp only [bind_ok]
    by_cases h2 : b2 = true
    · simp only [h2, ↓reduceIte]
      obtain ⟨c, hc, hcr⟩ := N.cloneTy _ _ ht
      rw [hc]
      simp only [bind_ok]
      refine ⟨some c, rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · exact hcr
      · exact absurd ⟨hlen.symm, hall.mp h1, hb2i.mp h2⟩ hh
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · exact absurd (hb2i.mpr hh.2.2) h2
      · trivial
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    simp only [Typing.comb]
    split_ifs with hh
    · exact absurd (hall.mpr hh.2.1) h1
    · trivial
  · intro _ i hi
    obtain ⟨t', K, ht', hK, hkr⟩ := typ_kid hk i hi
    rw [ht']
    simp only [bind_ok]
    rcases typ_elem_of_cases N hkr with ⟨E, e, rfl, he, her⟩ | ⟨hn', he⟩
    · rw [he]
      simp only [bind_ok]
      obtain ⟨b, hb, hbi⟩ := N.isArgument _ _ her
      rw [hb]
      simp only [spec_ok]
      constructor
      · intro h; exact ⟨_, hK, E, rfl, hbi.mp h⟩
      · rintro ⟨K', hK', E', hE', h⟩
        rw [hK] at hK'; cases hK'; cases hE'; exact hbi.mpr h
    · rw [he]
      simp only [bind_ok, spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨K', hK', E', hE', h⟩
        rw [hK] at hK'; cases hK'; exact absurd hE' (hn' E')

/-- `choose_type`. -/
theorem typ_choose_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {t : ir.syntax.Ty}
    {T : Ty} {D : Nat} {bs : List Ty} {x : Expr} {bl : List (Expr × Expr)}
    (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D) (ht : TyRep t T)
    {rb : alloc.vec.Vec ir.program.Branch}
    (hb : BranchesRep rp.exprs.nodes.val rb.val bl) {kids : Slice ir.syntax.Ty} {ks : List Ty}
    (hk : List.Forall₂ TyRep kids.val ks) (hlen : ks.length = 1 + 2 * bl.length) :
    ∃ o, plan.typing.forms.Typer.choose_type self rp (alloc.vec.Vec.deref rb) t kids = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.choose x bl T) ks) := by
  unfold plan.typing.forms.Typer.choose_type
  have hbl := typ_branches_len _ hb
  obtain ⟨K0, tl, rfl⟩ : ∃ k0 tl, ks = k0 :: tl := by
    cases ks with
    | nil => simp at hlen
    | cons a b => exact ⟨a, b, rfl⟩
  have htl : tl.length = 2 * bl.length := by simp at hlen; omega
  obtain ⟨t1, K0', ht1, hK0, hk0r⟩ := typ_kid hk 0#usize (by simp)
  have hKe : K0' = K0 := (by simpa using hK0 : K0 = K0').symm
  have hk0r' : TyRep t1 K0 := hKe ▸ hk0r
  rw [ht1]
  simp only [bind_ok]
  obtain ⟨b0, hb0, hb0i⟩ := typ_check N self hI hD hk0r' ht
  rw [hb0]
  simp only [bind_ok]
  have hmax : (K0 :: tl).length ≤ Usize.max := by
    have h1 : kids.val.length ≤ Usize.max := kids.property
    have h2 : kids.val.length = (K0 :: tl).length := hk.length_eq
    omega
  have hn : (Slice.len (alloc.vec.Vec.deref rb)).val = bl.length := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]; exact hbl
  have hl := typ_loop_all (n := bl.length) (ok1 := b0) (Slice.len (alloc.vec.Vec.deref rb)) hn
    (fun i => do
      let i2 ← 2#usize * i
      let i3 ← 1#usize + i2
      let t1 ← Slice.index_usize kids i3
      let b ← plan.typing.Typer.check self rp t1 (ir.syntax.Ty.Elem ir.syntax.Elem.Boolean)
      if b then
        (do
          let i4 ← 2#usize + i2
          let t2 ← Slice.index_usize kids i4
          plan.typing.Typer.check self rp t2 t)
      else ok false)
    (fun j => ∃ K1 K2, (K0 :: tl)[1 + 2 * j]? = some K1 ∧ (K0 :: tl)[2 + 2 * j]? = some K2 ∧
      Typing.check P D K1 (.elem .boolean) ∧ Typing.check P D K2 T) ?_
    (fun ok1 i => plan.typing.forms.Typer.choose_type_loop.body self rp (alloc.vec.Vec.deref rb)
      t kids ok1 i) (by typ_body plan.typing.forms.Typer.choose_type_loop.body) 0#usize (by simp)
  · unfold plan.typing.forms.Typer.choose_type_loop
    obtain ⟨b1, hb1, hb1i⟩ := Lemma.Proofs.spec_imp_exists hl
    rw [hb1]
    simp only [bind_ok]
    have hget : ∀ i, i < bl.length → (K0 :: tl)[1 + 2 * i]? = some (tl.getD (2 * i) T) ∧
        (K0 :: tl)[2 + 2 * i]? = some (tl.getD (2 * i + 1) T) := by
      intro i hi
      have e1 : 1 + 2 * i = 2 * i + 1 := by omega
      have e2 : 2 + 2 * i = (2 * i + 1) + 1 := by omega
      rw [e1, e2, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simp
    have hall : b1 = true ↔ Typing.check P D K0 T ∧ tl.length = 2 * bl.length ∧
        (∀ i, i < bl.length → Typing.check P D (tl.getD (2 * i) T) (.elem .boolean) ∧
          Typing.check P D (tl.getD (2 * i + 1) T) T) := by
      rw [hb1i, hb0i]
      constructor
      · rintro ⟨h0, h⟩
        refine ⟨h0, htl, fun i hi => ?_⟩
        obtain ⟨K1, K2, h1, h2, c1, c2⟩ := h i (Nat.zero_le _) hi
        rw [(hget i hi).1] at h1
        rw [(hget i hi).2] at h2
        cases h1; cases h2
        exact ⟨c1, c2⟩
      · rintro ⟨h0, -, h⟩
        refine ⟨h0, fun j _ hj => ?_⟩
        exact ⟨_, _, (hget j hj).1, (hget j hj).2, (h j hj).1, (h j hj).2⟩
    obtain ⟨b2, hb2, hb2i⟩ := typ_wf N self t hI hD ht
    by_cases h1 : b1 = true
    · simp only [h1, ↓reduceIte]
      rw [hb2]
      simp only [bind_ok]
      by_cases h2 : b2 = true
      · simp only [h2, ↓reduceIte]
        obtain ⟨c, hc, hcr⟩ := N.cloneTy _ _ ht
        rw [hc]
        simp only [bind_ok]
        refine ⟨some c, rfl, ?_⟩
        simp only [Typing.comb]
        split_ifs with hh
        · exact hcr
        · exact absurd ⟨(hall.mp h1).1, (hall.mp h1).2.1, (hall.mp h1).2.2, hb2i.mp h2⟩ hh
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨none, rfl, ?_⟩
        simp only [Typing.comb]
        split_ifs with hh
        · exact absurd (hb2i.mpr hh.2.2.2) h2
        · trivial
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      simp only [Typing.comb]
      split_ifs with hh
      · exact absurd (hall.mpr ⟨hh.1, hh.2.1, hh.2.2.1⟩) h1
      · trivial
  · intro _ i hi
    have hi2 : 2 * i.val + 2 ≤ Usize.max := by
      have := htl; simp at hmax; omega
    step as ⟨i2, hi2'⟩
    step as ⟨i3, hi3⟩
    obtain ⟨t1, K1, ht1', hK1, hk1r⟩ := typ_kid hk i3 (by simp; omega)
    rw [ht1']
    simp only [bind_ok]
    obtain ⟨b, hb', hbi⟩ := typ_check N self hI hD hk1r (W := .elem .boolean)
      (w := .Elem .Boolean) (by trivial)
    rw [hb']
    simp only [bind_ok]
    have hi3v : i3.val = 1 + 2 * i.val := by omega
    have hK1' : (K0 :: tl)[1 + 2 * i.val]? = some K1 := by rw [← hi3v]; exact hK1
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      step as ⟨i4, hi4⟩
      obtain ⟨t2, K2, ht2, hK2, hk2r⟩ := typ_kid hk i4 (by simp; omega)
      rw [ht2]
      simp only [bind_ok]
      have hi4v : i4.val = 2 + 2 * i.val := by omega
      have hK2' : (K0 :: tl)[2 + 2 * i.val]? = some K2 := by rw [← hi4v]; exact hK2
      refine spec_mono (PremSpec_of_decides (typ_check N self hI hD hk2r ht)) ?_
      intro c hc
      rw [hc]
      constructor
      · intro h
        exact ⟨K1, K2, hK1', hK2', hbi.mp hbt, h⟩
      · rintro ⟨K1', K2', h1, h2, c1, c2⟩
        rw [hK2'] at h2; cases h2
        exact c2
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨K1', K2', h1, h2, c1, c2⟩
        rw [hK1'] at h1; cases h1
        exact absurd (hbi.mpr c1) hbt

end Lemma.Link
