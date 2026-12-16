module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q16Walk

/-! `plan::room` (`query_room`), the walk of `walk_root`: the item of the next child pushed on the
stack is fresh (`FreshI`), and its pop gives the item of the occurrence after one more child
(`MidI`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
  (A : Annotations) (N : Nat) (reg : Bool) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat)
  (E0 : Env)

theorem env_shape_push {E E0 : Env} (h : E = { E0 with ops := E.ops }) (K : Cnt) :
    E.push K = { E0 with ops := (E.push K).ops } := by
  rw [h]; rfl

/-- The children of an occurrence: no more than `2^28`. -/
theorem kidOccs_length_le (hrep : Walkable P) (o : Occ) (h : P.HasExpr o.e) :
    (kidOccs P A N reg o).length ≤ 2 ^ 28 := by
  have h28 := hasExpr_parts_28 hrep h
  rw [kidOccs_length]
  split
  · omega
  · exact le_trans (min_le_left _ _) h28

theorem kidOccs_len_parts (o : Occ) :
    (kidOccs P A N reg o).length ≤ o.e.parts.length := by
  rw [kidOccs_length]
  split
  · rename_i h
    obtain ⟨l,b,al,ab,he,hp,ha⟩ := pushesL_body h
    rw [hp]
    simp
  · exact min_le_left _ _

/-- Before the pop, the item of an occurrence with an operand pushed has visited both parts. -/
theorem mid_plain (o : Occ) (j : Nat) (hj : j < (kidOccs P A N reg o).length) :
    (pushesL o.e o.a && decide (2 ≤ j)) = false := by
  rw [kidOccs_length] at hj
  cases hp : pushesL o.e o.a
  · rfl
  · simp only [hp, ↓reduceIte] at hj
    simp only [Bool.true_and, decide_eq_false_iff_not]
    omega

theorem child_ok [policy : ReadPolicy P] (hrep : Walkable P) (anc : List Expr) (o : Occ) (X : FoldsN) (s0 : WS)
    (pre : List plan.room.Visit) (V : plan.room.Visit) (j : Nat) (s : WS)
    (hM : MidI rp ra P A N reg n M e1 mm E0 anc o X s0 pre V j s) (hj : j < V.count.val)
    (c : Occ) (hc : (kidOccs P A N reg o)[j]? = some c)
    (child : plan.occurrences.Occurrence) (hchild : KRep rp ra child c)
    (grand : List plan.occurrences.Occurrence)
    (hgrand : List.Forall₂ (KRep rp ra) grand (kidOccs P A N reg c))
    (V2 : plan.room.Visit)
    (hV2 : V2.occ = V.occ ∧ V2.kids = V.kids ∧ V2.count = V.count ∧ V2.vals = V.vals ∧
      V2.prod = V.prod ∧ V2.next.val = j + 1 ∧
      V2.pushed = (pushesL o.e o.a && decide (2 ≤ j + 1)) ∧
      (V2.pushed = true → V2.saved.val = s0.saved.val.length))
    (g : plan.room.Visit)
    (hg : g.occ = child ∧ g.kids.val = s.kids.val.length ∧ g.count.val = grand.length ∧
      g.next.val = 0 ∧ g.vals.val = s.vals_w.val.length ∧ g.pushed = false ∧ g.prod = c.prod)
    (s1 : WS) (h1out : s1.out = s.out) (h1kids : s1.kids.val = s.kids.val ++ grand)
    (h1vw : s1.vals_w = s.vals_w) (h1vc : s1.vals_c = s.vals_c)
    (h1top : s1.top.val = s.top.val + 1)
    (h1st : s1.stack.val.take s1.top.val = pre ++ [V2] ++ [g])
    (h1stl : s1.stack.val.length = max s.stack.val.length (s.top.val + 1))
    (hpush : pushesL o.e o.a = true → j = 1 → ∃ cw cc, s1.ops_w.val = s0.ops_w.val ++ [cw] ∧
      s1.ops_c.val = s0.ops_c.val ++ [cc] ∧ CntRep cw (kidCnt P A N false o.W o.e o.a 0) ∧
      CntRep cc (kidCnt P A N true o.C o.e o.a 0) ∧ s1.saved.val = s0.saved.val ++ s0.abs.val ∧
      AbsRep s1.abs.val c.abs ∧ s1.abs.val.length = s0.abs.val.length + 1)
    (hplain : ¬ (pushesL o.e o.a = true ∧ j = 1) →
      s1.ops_w = s.ops_w ∧ s1.ops_c = s.ops_c ∧ s1.abs = s.abs ∧ s1.saved = s.saved) :
    FreshI rp ra P A N reg n E0 (anc ++ [o.e]) c
        (stepL P A N reg n M e1 mm X (((kidOccs P A N reg o).take j).flatMap (occO P A N reg)))
        s1 (pre ++ [V2]) g ∧
      ∀ t, PopI P A N reg n M e1 mm c
        (stepL P A N reg n M e1 mm X (((kidOccs P A N reg o).take j).flatMap (occO P A N reg)))
        s1 (pre ++ [V2]) g t → MidI rp ra P A N reg n M e1 mm E0 anc o X s0 pre V (j + 1) t := by
  have hF := hM.fresh
  have hjk : j < (kidOccs P A N reg o).length := by rw [← hF.count]; exact hj
  have hcj : (kidOccs P A N reg o)[j] = c := by
    rw [List.getElem?_eq_getElem hjk] at hc; exact Option.some.inj hc
  have hKF := kidOccs_facts P A N reg o j hjk
  rw [hcj] at hKF
  have hmem : c.e ∈ o.e.parts := List.mem_of_getElem? hKF.e
  have hhas : P.HasExpr c.e := hasExpr_partQ hF.has hmem
  have hch : (anc ++ [o.e] ++ [c.e]).IsChain (fun a b => b ∈ a.parts) := by
    refine List.IsChain.append hF.chain (List.isChain_singleton _) ?_
    intro x hx y hy
    simp at hx hy
    subst hx; subst hy; exact hmem
  have hhasA : ∀ e ∈ anc ++ [o.e] ++ [c.e], P.HasExpr e := by
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | rfl) | rfl
    · exact hF.hasA e he
    · exact hF.has
    · exact hhas
  have hlen := chain_length_le hrep _ hch hhasA
  simp only [List.length_append, List.length_singleton] at hlen
  have hun := mid_plain P A N reg o j hjk
  obtain ⟨hpw, hpc, hpa, hps⟩ := hM.plain hun
  have hdep := hF.depth
  have htop : s.top = s0.top := hM.top
  have htopv : s.top.val = anc.length + 1 := by rw [htop]; exact hdep
  have hgl : grand.length ≤ c.e.parts.length := by
    rw [hgrand.length_eq]; exact kidOccs_len_parts P A N reg c
  have hcnt : V.count.val ≤ o.e.parts.length := by
    rw [hF.count]; exact kidOccs_len_parts P A N reg o
  have hkidsl : s.kids.val.length ≤ pathSlots anc + o.e.parts.length := by
    rw [hM.kids]; exact hF.kidsl
  obtain ⟨hgo, hgk, hgc, hgn, hgv, hgp, hgpr⟩ := hg
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hhas, ?_, hgn, hgp, hgpr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, hch, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [h1st]
  · rw [h1stl, h1top]; omega
  · rw [h1stl]; have := hM.stl; omega
  · simp only [List.length_append, List.length_singleton]; omega
  · rw [hgo]; exact hchild
  · rw [hgc, hgrand.length_eq]
  · rw [hgv, h1vw]
  · rw [h1vc, h1vw, hM.valcl, hM.valsl]
  · rw [hgk, hgc, h1kids, List.length_append]
  · rw [hgk, h1kids, List.drop_left]; exact hgrand
  · by_cases hb : pushesL o.e o.a = true ∧ j = 1
    · rw [(hKF.body hb.1 hb.2).1]; exact env_shape_push hF.W _
    · rw [(hKF.same hb).1]; exact hF.W
  · by_cases hb : pushesL o.e o.a = true ∧ j = 1
    · rw [(hKF.body hb.1 hb.2).2.1]; exact env_shape_push hF.C _
    · rw [(hKF.same hb).2.1]; exact hF.C
  · by_cases hb : pushesL o.e o.a = true ∧ j = 1
    · obtain ⟨cw, cc, hw, -, hcw, -⟩ := hpush hb.1 hb.2
      rw [hw, (hKF.body hb.1 hb.2).1]
      exact opsRep_push _ _ _ _ hF.opw hcw
    · rw [(hKF.same hb).1, (hplain hb).1, hpw]; exact hF.opw
  · by_cases hb : pushesL o.e o.a = true ∧ j = 1
    · obtain ⟨cw, cc, -, hc', -, hcc, -⟩ := hpush hb.1 hb.2
      rw [hc', (hKF.body hb.1 hb.2).2.1]
      exact opsRep_push _ _ _ _ hF.opc hcc
    · rw [(hKF.same hb).2.1, (hplain hb).2.1, hpc]; exact hF.opc
  · by_cases hb : pushesL o.e o.a = true ∧ j = 1
    · exact (hpush hb.1 hb.2).choose_spec.choose_spec.2.2.2.2.2.1
    · rw [(hKF.same hb).2.2.2, (hplain hb).2.2.1, hpa]; exact hF.abs
  · simp only [List.length_append, List.length_singleton]
    by_cases hb : pushesL o.e o.a = true ∧ j = 1
    · obtain ⟨cw, cc, hw, -⟩ := hpush hb.1 hb.2
      rw [hw, List.length_append]; have := hF.opwl; simp; omega
    · rw [(hplain hb).1, hpw]; have := hF.opwl; omega
  · simp only [List.length_append, List.length_singleton]
    by_cases hb : pushesL o.e o.a = true ∧ j = 1
    · obtain ⟨cw, cc, -, hc', -⟩ := hpush hb.1 hb.2
      rw [hc', List.length_append]; have := hF.opcl; simp; omega
    · rw [(hplain hb).2.1, hpc]; have := hF.opcl; omega
  · simp only [List.length_append, List.length_singleton]
    by_cases hb : pushesL o.e o.a = true ∧ j = 1
    · rw [(hpush hb.1 hb.2).choose_spec.choose_spec.2.2.2.2.2.2]; have := hF.absl; omega
    · rw [(hplain hb).2.2.1, hpa]; have := hF.absl; omega
  · by_cases hb : pushesL o.e o.a = true ∧ j = 1
    · obtain ⟨cw, cc, hw, hc, hrw, hrc, hs, ha, hl⟩ := hpush hb.1 hb.2
      rw [hs, List.length_append, hl, Nat.add_mul, Nat.mul_add]
      have := hF.savedl
      omega
    · rw [(hplain hb).2.2.2, hps, (hplain hb).2.2.1, hpa]
      exact hF.savedl
  · rw [h1kids, List.length_append, pathSlots_append]
    have : pathSlots [o.e] = o.e.parts.length := by simp [pathSlots]
    omega
  · rw [h1vw, hM.valsl, pathSlots_append]
    have : pathSlots [o.e] = o.e.parts.length := by simp [pathSlots]
    have := hF.valsl
    omega
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hF.hasA e he
    · exact hF.has
  · rw [h1out]; exact hM.folds
  · by_cases hb : pushesL o.e o.a = true ∧ j = 1
    · obtain ⟨cw, cc, hw, hc', -⟩ := hpush hb.1 hb.2
      rw [hw, hc', List.length_append, List.length_append, hF.opsl]; rfl
    · rw [(hplain hb).1, (hplain hb).2.1, hpw, hpc]; exact hF.opsl
  · rcases hF.scope with h64 | hs
    · exact Or.inl h64
    right
    cases hs with
    | node depth part body =>
      by_cases hb : pushesL o.e o.a = true ∧ j = 1
      · obtain ⟨cw, cc, hw, hc', hrw, hrc, hs, ha, hl⟩ := hpush hb.1 hb.2
        obtain ⟨l,b,al,ab,he,hp,ha'⟩ := pushesL_body hb.1
        have hce := hKF.e
        rw [hp, hb.2] at hce
        have hbe : b = c.e := Option.some.inj hce
        rw [hl, ← hbe]
        exact body l b he
      · rw [(hplain hb).2.2.1, hpa]
        exact part c.e hmem
  · -- the pop of the child
    intro t hT
    have httop : t.top.val = s.top.val := by have := hT.top; omega
    have htne : t.top.val ≠ 0 := by omega
    obtain ⟨vw, vc, htw, htc, hvw, hvc, hroot⟩ := hT.vals htne
    have hs0v : s0.vals_w.val.length + j = s.vals_w.val.length := hM.valsl.symm
    refine ⟨hF, by omega, ?_, ?_, hT.topl, hT.stl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [UScalar.eq_equiv, httop, htop]
    · refine ⟨V2, ?_, hV2.1, hV2.2.1, hV2.2.2.1, hV2.2.2.2.1, hV2.2.2.2.2.1, hV2.2.2.2.2.2.1,
        hV2.2.2.2.2.2.2.1, hV2.2.2.2.2.2.2.2⟩
      rw [hT.st]
    · rw [hT.kids, h1kids, hgk, List.take_left, hM.kids]
    · rw [htw, h1vw, List.length_append, hM.valsl]; simp; omega
    · rw [htc, h1vc, List.length_append, hM.valcl]; simp; omega
    · rw [htw, h1vw, List.take_append_of_le_length (by omega), hM.valsp]
    · rw [htc, h1vc, List.take_append_of_le_length (by rw [hM.valcl]; omega), hM.valcp]
    · intro i hi c' hc'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨h1, h2, hr1, hr2⟩ := hM.ent i hi c' hc'
        refine ⟨by rw [htw, h1vw, List.length_append]; omega,
          by rw [htc, h1vc, List.length_append]; omega, ?_, ?_⟩
        · simp only [htw, h1vw]
          rw [List.getElem_append_left h1]; exact hr1
        · simp only [htc, h1vc]
          rw [List.getElem_append_left h2]; exact hr2
      · rw [hc] at hc'
        cases hc'
        have hl1 : s0.vals_w.val.length + i = s.vals_w.val.length := hs0v
        have hl2 : s0.vals_w.val.length + i = s.vals_c.val.length := by rw [hM.valcl]
        refine ⟨by rw [htw, h1vw, List.length_append]; simp; omega,
          by rw [htc, h1vc, List.length_append]; simp; omega, ?_, ?_⟩
        · simp only [htw, h1vw]
          rw [List.getElem_append_right (by omega)]
          simpa [hl1] using hvw
        · simp only [htc, h1vc]
          rw [List.getElem_append_right (by omega)]
          simpa [hl2] using hvc
    · intro hp
      have hb : ¬ (pushesL o.e o.a = true ∧ j = 1) := by
        rintro ⟨h1, rfl⟩; simp [h1] at hp
      obtain ⟨e1', e2', e3', e4'⟩ := hplain hb
      rw [hT.opw, hT.opc, hT.abs, hT.saved, e1', e2', e3', e4']
      exact ⟨hpw, hpc, hpa, hps⟩
    · intro hp
      have hb : pushesL o.e o.a = true ∧ j = 1 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        have := mid_plain P A N reg o j hjk
        rw [hp.1] at this
        simp only [Bool.true_and, decide_eq_false_iff_not] at this
        exact ⟨hp.1, by omega⟩
      obtain ⟨cw, cc, hw, hc', hcw, hcc, hsv, -, hal⟩ := hpush hb.1 hb.2
      rw [hT.opw, hT.opc, hT.abs, hT.saved]
      exact ⟨cw, cc, hw, hc', hcw, hcc, hsv, hal⟩
    · have hf := hT.folds
      rw [← stepL_append] at hf
      rwa [List.take_add_one, List.getElem?_eq_getElem hjk, hcj, Option.toList_some,
        List.flatMap_append, List.flatMap_singleton]
    · rw [hroot, h1out, hM.root]

end Lemma.Link.RoomQ
