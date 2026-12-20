module
public import Proofs.Plan.PremisesFacts

/-! The fixed point of the passes (`Facts.new`), and the specification of `Facts.new`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical in
/-- The open positions of a matrix, among the positions that a shape allows. -/
noncomputable def PremPos (N : Nat) (o : List (alloc.vec.Vec Bool)) : Finset (Nat × Nat) :=
  (Finset.range N ×ˢ Finset.range (Usize.max + 1)).filter fun p => PremOn o p.1 p.2

theorem PremOn_bound {rp : ir.program.Program} {o : List (alloc.vec.Vec Bool)}
    (hS : PremShape rp o) {d i : Nat} (h : PremOn o d i) :
    d < rp.definitions.val.length ∧ i < Usize.max + 1 := by
  obtain ⟨v, hv, hi⟩ := h
  have h1 := (PremIndex_of_getElem? hv).1
  have h2 := (PremIndex_of_getElem? hi).1
  have h3 := v.property
  exact ⟨by rw [← hS.1]; exact h1, by omega⟩

theorem PremPos_lt {rp : ir.program.Program} {a b : List (alloc.vec.Vec Bool)}
    (hSb : PremShape rp b) (hmono : ∀ d i, PremOn a d i → PremOn b d i)
    (hw : ∃ d i, PremOn b d i ∧ ¬ PremOn a d i) :
    (PremPos rp.definitions.val.length a).card < (PremPos rp.definitions.val.length b).card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨d, i, hb, ha⟩ := hw
    have := PremOn_bound hSb hb
    refine ⟨(d, i), ?_, ?_⟩
    · simp only [PremPos, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨this.1, this.2⟩, hb⟩
    · simp only [PremPos, Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and]
      intro _; exact ha
  · intro p hp
    simp only [PremPos, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hmono _ _ hp.2⟩

theorem PremPos_le {rp : ir.program.Program} {o : List (alloc.vec.Vec Bool)} :
    (PremPos rp.definitions.val.length o).card ≤
      rp.definitions.val.length * (Usize.max + 1) := by
  classical
  calc (PremPos rp.definitions.val.length o).card
      ≤ (Finset.range rp.definitions.val.length ×ˢ Finset.range (Usize.max + 1)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := by simp

theorem PremClBelow_congr {rp : ir.program.Program} {o o' : List (alloc.vec.Vec Bool)} {n : Nat}
    (h : ∀ d i, PremOn o d i ↔ PremOn o' d i) (hc : PremClBelow rp o n) : PremClBelow rp o' n := by
  intro d hd rd hrd i hi hon target hrows t hg
  exact (h _ _).mp (hc d hd rd hrd i hi ((h _ _).mpr hon) target hrows t hg)

theorem PremNewLoop2_spec (rp : ir.program.Program) (hw : PremWf rp) (Inv : Nat → Nat → Prop)
    (hcl : ∀ d i target, Inv d i → PremRowsAt rp d i = some target → ∀ t, PremGv rp target t →
      Inv target t)
    (o : alloc.vec.Vec (alloc.vec.Vec Bool)) (hS : PremShape rp o.val)
    (hI : ∀ d i, PremOn o.val d i → Inv d i) :
    plan.premises.Facts.from_tables_loop rp o true ⦃ r =>
      PremShape rp r.val ∧ (∀ d i, PremOn o.val d i → PremOn r.val d i) ∧
      (∀ d i, PremOn r.val d i → Inv d i) ∧ PremClBelow rp r.val rp.definitions.val.length ⦄ := by
  unfold plan.premises.Facts.from_tables_loop plan.premises.Facts.from_tables_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Bool) × Bool) =>
      2 * (rp.definitions.val.length * (Usize.max + 1) -
        (PremPos rp.definitions.val.length q.1.val).card) + (if q.2 then 1 else 0))
    (inv := fun q => PremShape rp q.1.val ∧ (∀ d i, PremOn o.val d i → PremOn q.1.val d i) ∧
      (∀ d i, PremOn q.1.val d i → Inv d i) ∧
      (q.2 = false → PremClBelow rp q.1.val rp.definitions.val.length))
  · rintro ⟨cur, ch⟩ ⟨hSc, hmo, hIc, hcls⟩
    simp only at hSc hmo hIc hcls ⊢
    by_cases hch : ch = true
    · simp only [hch, ↓reduceIte]
      have hl : lift (alloc.vec.Vec.deref_mut cur) =
          ok (cur.slice, fun s => ({ slice := s } : alloc.vec.Vec (alloc.vec.Vec Bool))) := rfl
      rw [hl]
      have hP : PremPass rp Inv cur.slice.val cur.slice.val false := by
        refine ⟨hSc, fun _ _ h => h, hIc, ?_⟩
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro d i h1 h2; exact h2 h1
      step with PremOpenPass_spec rp hw Inv hcl cur.slice hP as ⟨b, s1, hpass, hcl2⟩
      obtain ⟨h1, h2, h3, h4⟩ := hpass
      have hv : (({ slice := s1 } : alloc.vec.Vec (alloc.vec.Vec Bool)).val) = s1.val := rfl
      have hc : cur.slice.val = cur.val := rfl
      simp only [hc] at h2 h4 hcl2
      rw [hv]
      have hle := @PremPos_le rp cur.val
      have hle2 := @PremPos_le rp s1.val
      have hmono : (PremPos rp.definitions.val.length cur.val).card ≤
          (PremPos rp.definitions.val.length s1.val).card := by
        classical
        apply Finset.card_le_card
        intro p hp
        simp only [PremPos, Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, h2 _ _ hp.2⟩
      refine ⟨h1, fun d i h => h2 d i (hmo d i h), h3, ?_, ?_⟩
      · intro hb
        refine PremClBelow_congr (fun d i => ⟨fun h => ?_, fun h => ?_⟩) (hcl2 hb)
        · exact h2 d i h
        · by_contra hn
          have := h4.mpr ⟨d, i, h, hn⟩
          rw [hb] at this; simp at this
      · cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]
          have hlt := PremPos_lt h1 h2 (h4.mp rfl)
          omega
    · have hchf : ch = false := Bool.eq_false_iff.mpr hch
      simp only [hchf, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨hSc, hmo, hIc, hcls hchf⟩
  · exact ⟨hS, fun _ _ h => h, hI, fun h => by simp at h⟩

/-- What `Facts.new` gives, for one `Inv` that holds of the members that are open without `row` and is
closed under `row`, and for one `Q` that `sealed` gives. -/
theorem PremFactsNew_core (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : PremWf rp) (apps : alloc.vec.Vec plan.occurrences.Application)
    (happs : plan.occurrences.applications rp ra = .ok apps) (hA : PremAppsOk rp apps.val)
    (Inv : Nat → Nat → Prop)
    (hbase : ∀ (labels : List (alloc.vec.Vec Usize)), labels.length = apps.val.length →
      (∀ k, PremLabelsAt rp apps.val labels k) → ∀ d i, PremGv rp d i →
      PremDirectMem rp apps.val labels d i → Inv d i)
    (hcl : ∀ d i target, Inv d i → PremRowsAt rp d i = some target → ∀ t, PremGv rp target t →
      Inv target t) (Q : List Bool → Bool → Prop)
    (hQ : plan.scope.sealed (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer _)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer _)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer _)
      plan.occurrences.Direct.Insts.Lemma_irPlanScopeEdgeBuffer rp (alloc.vec.Vec.deref apps) () ⦃ r =>
        ∃ out, r = (.Ok out,()) ∧ Q out.1.val out.2 ⦄) :
    plan.premises.Facts.new rp ra ⦃ F =>
      F.applications = apps ∧ F.labels.val.length = apps.val.length ∧
      (∀ k, PremLabelsAt rp apps.val F.labels.val k) ∧ PremShape rp F.open.val ∧
      (∀ d i, PremGv rp d i → PremDirectMem rp apps.val F.labels.val d i → PremOn F.open.val d i) ∧
      (∀ d i, PremOn F.open.val d i → Inv d i) ∧
      PremClBelow rp F.open.val rp.definitions.val.length ∧ Q F.sealed.val F.acyclic ⦄ := by
  unfold plan.premises.Facts.new
  rw [happs,bind_ok]
  obtain ⟨r,lr,labels,rfl,hl1,hl2⟩ := Lemma.Proofs.spec_imp_exists (PremNewLoop0_spec rp apps hA)
  obtain ⟨r,opCall,op,rfl,hbS⟩ := Lemma.Proofs.spec_imp_exists (PremNewLoop1_spec rp hw apps labels hl1)
  obtain ⟨r,sealing,⟨sealed,cycle⟩,rfl,hsealed⟩ := Lemma.Proofs.spec_imp_exists hQ
  unfold directTables at lr opCall
  simp only [plan.premises.Facts.from_applications,plan.premises.Facts.build,lr,opCall,sealing,
    bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc]
  unfold plan.premises.Facts.from_tables
  have hI : ∀ d i, PremOn op.val d i → Inv d i := fun d i h =>
    let h' := (hbS.2 d i).mp h
    hbase labels.val hl1 hl2 d i h'.1 h'.2
  step with PremNewLoop2_spec rp hw Inv hcl op hbS.1 hI as ⟨F, hF1, hF2, hF3, hF4⟩
  refine ⟨hl1, hl2, hF1, fun d i hg hd => hF2 d i ((hbS.2 d i).mpr ⟨hg, hd⟩), hF3, hF4, hsealed⟩

end Lemma.Link
