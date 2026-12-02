module
public import Proofs.Plan.TypesWf4
public import Proofs.Plan.MeasuresShapeParts

/-! Package PT-T: `Decide.tyWf`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- Two lists of key parts are equal when the parts they stand for are. -/
theorem Tt_key_parts_inj {a b : List ir.syntax.KeyPart} {A B : List KeyPart}
    (ha : List.Forall₂ KeyPartRep a A) (hb : List.Forall₂ KeyPartRep b B) : a = b ↔ A = B := by
  induction ha generalizing b B with
  | nil => cases hb <;> simp
  | cons hx _ ih =>
    cases hb with
    | nil => simp
    | cons hy hr => simp [Tt_key_part_inj hx hy, ih hr]

/-- `declares_key`: the definition declares a key whose parts are `P'`. -/
theorem Tt_declares_key {nodes : List ir.program.Node} {d : ir.program.Definition} {D : Definition}
    (hD : DefRep nodes d D) {ps : Slice ir.syntax.KeyPart} {P' : List KeyPart}
    (hps : List.Forall₂ KeyPartRep ps.val P') :
    plan.types.declares_key d ps ⦃ b => b = true ↔ (D.key ≠ [] ∧ D.keyParts = some P') ⦄ := by
  unfold plan.types.declares_key
  have hlen : d.key.val.length = D.key.length := hD.2.1.length_eq
  step with (Meas.key_parts_spec hD) as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine iff_of_false (by simp) fun h => ?_
    rw [ho] at h
    simp at h
  | some v =>
    obtain ⟨qs, hqs, hR⟩ := ho
    step as ⟨e, he⟩
    cases e with
    | true =>
      simp only [ite_true, spec_ok]
      refine iff_of_false (by simp) fun h => h.1 ?_
      have : d.key.val.length = 0 := by simpa using he.symm
      exact List.eq_nil_of_length_eq_zero (by omega)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hne : D.key ≠ [] := by
        intro hnil
        have : d.key.val.length = 0 := by rw [hlen, hnil]; rfl
        simp [this] at he
      refine spec_mono (Tt_same_key_parts_eq _ _) ?_
      intro r hr
      rw [hr, hqs]
      simp only [ne_eq, hne, not_false_eq_true, true_and, Option.some.injEq]
      exact Tt_key_parts_inj (by simpa using hR) hps

/-- What `all_keyed_by` asks of one definition of the set. -/
def Tt_keyedBy (P : Program) (P' : List KeyPart) (x : Nat) : Prop :=
  ∃ D, P.definitions[x]? = some D ∧ D.key ≠ [] ∧ D.keyParts = some P'

theorem Tt_keyed_one {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {ps : Slice ir.syntax.KeyPart} {P' : List KeyPart} (hps : List.Forall₂ KeyPartRep ps.val P')
    (y : Usize) :
    (if y < alloc.vec.Vec.len rp.definitions then
      (do
        let d ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Definition)
          rp.definitions y
        plan.types.declares_key d ps)
    else ok false) ⦃ b => b = true ↔ Tt_keyedBy P P' y.val ⦄ := by
  have hlen := Tt_defs_len hP
  by_cases hy : y < alloc.vec.Vec.len rp.definitions
  · simp only [hy, ite_true]
    have hy' : y.val < rp.definitions.val.length := by simpa [UScalar.lt_equiv] using hy
    step as ⟨d, hd⟩
    obtain ⟨D, hD, hrep⟩ := Tt_F2_get' hP.1 y.val d (by
      rw [List.getElem?_eq_getElem hy']; simp [hd])
    refine spec_mono (Tt_declares_key hrep hps) ?_
    intro r hr
    rw [hr]
    constructor
    · intro h; exact ⟨D, hD, h⟩
    · rintro ⟨D', hD', h⟩
      rw [hD] at hD'
      cases hD'
      exact h
  · simp only [hy, ite_false, spec_ok]
    refine iff_of_false (by simp) fun ⟨D, hD, _⟩ => hy ?_
    have := (List.getElem?_eq_some_iff.mp hD).1
    simpa [UScalar.lt_equiv, hlen] using this

theorem Tt_all_keyed_by {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    (s : Slice Usize) {ps : Slice ir.syntax.KeyPart} {P' : List KeyPart}
    (hps : List.Forall₂ KeyPartRep ps.val P') :
    plan.types.all_keyed_by rp s ps ⦃ r => r = true ↔ ∀ x ∈ s.val, Tt_keyedBy P P' x.val ⦄ := by
  unfold plan.types.all_keyed_by plan.types.all_keyed_by_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧
      (q.1 = true ↔ ∀ k (hk : k < q.2.val) (hk' : k < s.val.length),
        Tt_keyedBy P P' s.val[k].val))
  · rintro ⟨ok1, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    unfold plan.types.all_keyed_by_loop.body
    by_cases hok : ok1 = true
    · simp only [hok, ite_true]
      by_cases hl : i < Slice.len s
      · simp only [hl, ite_true]
        have hs : i.val < s.val.length := by have := Slice.len_val s; scalar_tac
        step as ⟨y, hy⟩
        refine spec_bind (Tt_keyed_one hP hps y) ?_
        intro ok2 hok2
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi', hok2]
        have hy' : s.val[i.val] = y := hy.symm
        constructor
        · intro h1 k hk hk'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact (h.mp hok) k hlt hk'
          · subst heq
            rw [hy']
            exact h1
        · intro h1
          have := h1 i.val (by omega) hs
          rw [hy'] at this
          exact this
      · simp only [hl, ite_false, spec_ok]
        have : i.val = s.val.length := by have := Slice.len_val s; scalar_tac
        rw [this] at h
        constructor
        · intro hx y hy
          obtain ⟨j, hj⟩ := List.getElem_of_mem hy
          rw [← hj.2]; exact (h.mp hok) j hj.1 hj.1
        · intro _
          trivial
    · have hf : ok1 = false := by simpa using hok
      subst hf
      simp only [Bool.false_eq_true, ite_false, spec_ok]
      constructor
      · intro hx; exact absurd hx (by simp)
      · intro hx
        exact absurd (h.mpr fun k _ hk' => hx _ (List.getElem_mem hk')) (by simp)
  · refine ⟨by simp, ?_⟩
    simp

/-- The set of definitions of a type with keys is not empty and each of its definitions declares a
key with the parts of the type. -/
theorem Tt_set_wf {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {s : alloc.vec.Vec Usize} {S : Finset Nat} (he : SetRep s S)
    {ps : alloc.vec.Vec ir.syntax.KeyPart} {P' : List KeyPart}
    (hps : List.Forall₂ KeyPartRep ps.val P') (b : Bool)
    (hb : (b = true) = (s.length = 0)) :
    (if b = true then ok false
      else plan.types.all_keyed_by rp (alloc.vec.Vec.deref s) (alloc.vec.Vec.deref ps)) ⦃ r =>
      r = true ↔ KeyParts P S P' ⦄ := by
  by_cases hbe : b = true
  · have : s.val.length = 0 := by rw [hbe] at hb; simpa using hb.symm
    simp only [hbe, ↓reduceIte, spec_ok]
    have hS : S = ∅ := by
      rw [he.2.2]; simp [ids, List.length_eq_zero_iff.mp this]
    simp [KeyParts, hS]
  · have hne : s.val.length ≠ 0 := by
      intro h0; apply hbe; rw [hb]; simpa using h0
    simp only [hbe]
    refine spec_mono (Tt_all_keyed_by hP (alloc.vec.Vec.deref s) (by simpa using hps)) ?_
    intro r hr
    rw [hr]
    have hne' : S.Nonempty := by
      rw [he.2.2]
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne)
      exact ⟨x.val, by simp only [ids, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩⟩
    simp only [KeyParts, hne', true_and]
    constructor
    · intro h x hx
      rw [he.2.2] at hx
      simp only [ids, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact h y (by simpa [alloc.vec.Vec.deref] using hy)
    · intro h x hx
      apply h x.val
      rw [he.2.2]
      simp only [ids, List.mem_toFinset, List.mem_map]
      exact ⟨x, by simpa [alloc.vec.Vec.deref] using hx, rfl⟩

theorem Tt_ty_wf {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {d : Usize} {dl : Nat} (hd : NatRep d dl) {t : ir.syntax.Ty} {T : Ty} (ht : TyRep t T) :
    plan.types.ty_wf rp d t ⦃ b => b = true ↔ T.WF P dl ⦄ := by
  cases t <;> cases T <;> simp only [TyRep] at ht
  · unfold plan.types.ty_wf
    exact Tt_elem_wf hP hd ht
  · unfold plan.types.ty_wf
    exact Tt_elem_wf hP hd ht
  · rename_i s ps S P'
    unfold plan.types.ty_wf
    step as ⟨b, hb⟩
    step with Tt_set_wf hP ht.1 ht.2 b hb as ⟨ok1, hok1⟩
    refine spec_mono (Tt_keyed_wf hP ht.2 ok1) ?_
    intro r hr
    rw [hr, Ty.WF, hok1]

theorem tyWf_proof : Decide.tyWf := by
  intro rp ra P A d t dl T hin hd ht
  exact Tt_decides (Tt_ty_wf hin.1 hd ht)

end Lemma.Link
