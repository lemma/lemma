module
public import Proofs.Steps.KeyedOut
public import Proofs.Steps.KeyedRaiseAllR
public import Proofs.Steps.StepKeyedElement

/-! Package K2: `keyed_rows` and `keyed_out` with the cells that they add counted by the distinct
sources that they raise: one for the subject and one for each source (a requirement that is raised
twice makes one source). The weaker count by requirements (`KdRowsGrowth`) does not give the growth
of the rule of a place (`StepAt`), which counts the distinct places read. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

open Classical in
/-- The distinct sources that the requirements of `keyedOut` make. -/
noncomputable def Kd2Srcs (c : Ctx) (Φ : Frame) (index : Bool)
    (rl : List (Instance × List Value)) : Nat :=
  (Sources.dedup ((KdReqs index rl).map fun r => (⟨c.subject Φ, r⟩ : Source))).length

/-- The number of new cells that `keyed_rows` makes at most: the subject, the sources and the
violation. -/
noncomputable def Kd2Growth (c : Ctx) (Φ : Frame) (index : Bool)
    (rl : List (Instance × List Value)) : Nat :=
  2 + Kd2Srcs c Φ index rl

theorem kd2_keyed_rows_spec (hraise : KdRaiseAllR) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (index : Bool) (rows : alloc.vec.Vec eval.heap.Row)
    (vs : Slice Usize) (rl : List (Instance × List Value)) (hpe : PureEnvR ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hrows : RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val)) rows.val rl)
    (hlay : KeyedLayout heap 0 rows.val (vs.val.map (·.val)))
    (hsq : rows.val.length * rows.val.length ≤ Usize.max)
    (hl30 : rows.val.length ≤ 2 ^ 30) (hvl : vs.val.length ≤ 2 ^ 51)
    (hparts : (rl.flatMap (·.2)).length ≤ Usize.max) (hp51 : (rl.flatMap (·.2)).length ≤ 2 ^ 51)
    (hroom : heap.cells.val.length + Kd2Growth c Φ index rl + 1 < Usize.max)
    (hreqcap : (KdReqs index rl).length < Usize.max)
    (hlast : ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2) :
    eval.keyed.keyed_rows ctx heap frame index rows vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (Kd2Growth c Φ index rl) ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (KdRows c Φ index rl) ⦄ := by
  unfold eval.keyed.keyed_rows
  have hd1 : (alloc.vec.Vec.deref rows).val = rows.val := s1_deref_val _
  have hrows' : RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val))
      (alloc.vec.Vec.deref rows).val rl := by
    rw [hd1]; exact hrows
  step with kd_empty_parts_spec heap (alloc.vec.Vec.deref rows) vs rl hrows' (by simpa using hparts)
    as ⟨empties, hE⟩
  step with kd_conflict_rows_spec heap (alloc.vec.Vec.deref rows) vs rl hrows'
    (by simpa [hd1] using hsq) hlast as ⟨conflicting, hconf⟩
  have hkeys : conflictKeys rl = (conflicting.val.map (·.val)).map (kdKeyOf rl) := by
    rw [hconf, kd_conflictKeys_eq]
  have hclt : ∀ i ∈ conflicting.val, i.val < rows.val.length := by
    intro i hi
    have := List.mem_map_of_mem (f := (·.val)) hi
    rw [hconf, kdConflicting, List.mem_filter, List.mem_range] at this
    rw [kd_rowsRep_length hrows]; exact this.1
  step as ⟨distinct, hdist⟩
  step as ⟨b, hb⟩
  have hwf : WfHeap ctx.program.exprs.nodes.val heap := hpe.2.2.1
  have hlE : empties.val.length = (emptyParts rl).length := by simpa [ids] using hE.length_eq
  have hbt : b = true ↔ emptyParts rl = [] := by
    rw [hb]; simp [hlE]
  have hdt : distinct = true ↔ Distinct rl := by
    rw [hdist, kd_distinct_iff, hkeys]; simp
  have hgrow : 1 ≤ Kd2Growth c Φ index rl := by unfold Kd2Growth; omega
  have hlen : heap.cells.val.length + 2 ≤ Usize.max := by omega
  -- the leaves
  have leafBool : ∀ x : Bool, eval.cells.value_bool heap x ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (Kd2Growth c Φ index rl) ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 (some (eval.outcome.Outcome.Val r.1))
          (some (.val (.bool x))) ⦄ := by
    intro x
    apply spec_mono (value_bool_spec heap x hwf hlen)
    intro r ⟨hg, hv⟩
    exact ⟨hg.mono hgrow, .val hv⟩
  have leafRaise : ∀ reqs : alloc.vec.Vec eval.heap.Requirement,
      List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap) reqs.val
        (KdReqs index rl) →
      (emptyParts rl ≠ [] ∨ (index = true ∧ ¬ Distinct rl)) →
      eval.outcomes.raise_all ctx heap frame (alloc.vec.Vec.deref reqs) ⦃ r =>
        Grew ctx.program.exprs.nodes.val heap r.2 (Kd2Growth c Φ index rl) ∧
          OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (KdRows c Φ index rl) ⦄ := by
    intro reqs hreqs hcond
    have hd : (alloc.vec.Vec.deref reqs).val = reqs.val := s1_deref_val _
    have hreqs' : List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap)
        (alloc.vec.Vec.deref reqs).val (KdReqs index rl) := by rw [hd]; exact hreqs
    have hlr : reqs.val.length = (KdReqs index rl).length := hreqs.length_eq
    obtain ⟨o, heap', hr, hg, ho⟩ := hraise ctx heap c frame Φ (alloc.vec.Vec.deref reqs) _
      hpe hΦ hreqs' (kd_reqs_small hp51) (by unfold Kd2Growth Kd2Srcs at hroom; omega)
    rw [hr]
    simp only [spec_ok]
    refine ⟨hg.mono (by unfold Kd2Growth Kd2Srcs; omega), ?_⟩
    rw [kd_rows_raise c Φ index rl hcond]
    exact ho
  cases index with
  | false =>
    cases hbc : b with
    | true =>
      have hE0 : emptyParts rl = [] := hbt.mp hbc
      cases hdc : distinct with
      | true =>
        have hD : Distinct rl := hdt.mp hdc
        simp only [↓reduceIte, Bool.false_eq_true]
        step with leafBool true as ⟨i, heap1, hg, hv⟩
        rw [kd_rows_true c Φ rl hE0 hD]
        exact ⟨hg, hv⟩
      | false =>
        have hD : ¬ Distinct rl := fun h => by simpa using hdt.mpr h |>.symm.trans hdc
        simp only [↓reduceIte, Bool.false_eq_true]
        step with leafBool false as ⟨i, heap1, hg, hv⟩
        rw [kd_rows_false c Φ rl hE0 hD]
        exact ⟨hg, hv⟩
    | false =>
      have hE1 : emptyParts rl ≠ [] := fun h => by simpa [hbc] using hbt.mpr h
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [show eval.keyed.keyed_rows_loop2 = eval.keyed.keyed_rows_loop0 from rfl]
      step with kd_req_empties_spec empties (emptyParts rl) hE (alloc.vec.Vec.new eval.heap.Requirement) []
        .nil 0#usize (by simp) (by simp [alloc.vec.Vec.new]) as ⟨reqs, hreqs⟩
      exact leafRaise reqs (by simpa [KdReqs] using hreqs) (Or.inl hE1)
  | true =>
    have hKR : (KdReqs true rl).length = (emptyParts rl).length + (conflictKeys rl).length := by
      simp [KdReqs]
    have hKb : (KdReqs true rl).length < Usize.max := hreqcap
    have leafPairs : ∀ reqs : alloc.vec.Vec eval.heap.Requirement,
        List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap) reqs.val
          ((emptyParts rl).map .keyContainsValue) →
        (emptyParts rl ≠ [] ∨ (true = true ∧ ¬ Distinct rl)) →
        (do
          let reqs1 ← eval.keyed.keyed_rows_loop1 rows vs conflicting reqs 0#usize
          eval.outcomes.raise_all ctx heap frame reqs1.deref) ⦃ r =>
            Grew ctx.program.exprs.nodes.val heap r.2 (Kd2Growth c Φ true rl) ∧
              OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (KdRows c Φ true rl) ⦄ := by
      intro reqs hreqs hcond
      have hlr : reqs.val.length = (emptyParts rl).length := by simpa using hreqs.length_eq
      have hlP : conflicting.val.length = (conflictKeys rl).length := by simp [hkeys]
      step with kd_req_keys_spec rows vs rl hrows conflicting hclt reqs
        ((emptyParts rl).map .keyContainsValue) hreqs 0#usize (by simp)
        (by simp; omega) as ⟨reqs1, hreqs1⟩
      have hk : (conflicting.val.drop 0).map
          (fun i => Requirement.keysDistinct (kdKeyOf rl i.val)) =
          (conflictKeys rl).map .keysDistinct := by
        simp [hkeys, Function.comp_def]
      rw [hk] at hreqs1
      exact leafRaise reqs1 (by simpa [KdReqs] using hreqs1) hcond
    cases hbc : b with
    | true =>
      have hE0 : emptyParts rl = [] := hbt.mp hbc
      cases hdc : distinct with
      | true =>
        have hD : Distinct rl := hdt.mp hdc
        simp only [↓reduceIte]
        rw [kd_rows_keyed c Φ rl hE0 hD]
        apply spec_mono (kd_keyed_cell_spec heap rows vs rl hwf hlen hl30 hvl hlay hrows hlast)
        rintro r ⟨hg, table, h1, hv, -⟩
        rw [h1]
        exact ⟨hg.mono hgrow, .val hv⟩
      | false =>
        have hD : ¬ Distinct rl := fun h => by simpa using hdt.mpr h |>.symm.trans hdc
        simp only [↓reduceIte, Bool.false_eq_true]
        step with kd_req_empties_spec empties (emptyParts rl) hE (alloc.vec.Vec.new eval.heap.Requirement) []
          .nil 0#usize (by simp) (by simp [alloc.vec.Vec.new, hlE]; omega) as ⟨reqs, hreqs⟩
        exact leafPairs reqs (by simpa using hreqs) (Or.inr ⟨rfl, hD⟩)
    | false =>
      have hE1 : emptyParts rl ≠ [] := fun h => by simpa [hbc] using hbt.mpr h
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [show eval.keyed.keyed_rows_loop2 = eval.keyed.keyed_rows_loop0 from rfl,
        show eval.keyed.keyed_rows_loop3 = eval.keyed.keyed_rows_loop1 from rfl]
      step with kd_req_empties_spec empties (emptyParts rl) hE (alloc.vec.Vec.new eval.heap.Requirement) []
        .nil 0#usize (by simp) (by simp [alloc.vec.Vec.new, hlE]; omega) as ⟨reqs, hreqs⟩
      exact leafPairs reqs (by simpa using hreqs) (Or.inl hE1)



/-- The number of new cells that `keyed_out` makes at most. -/
noncomputable def Kd2OutGrowth (c : Ctx) (Φ : Frame) (index : Bool) (xs : List Value) : Nat :=
  match c.prog.parseRows xs.length xs with
  | some rl => Kd2Growth c Φ index rl
  | none => 0

theorem kd2_keyed_out_spec (hraise : KdRaiseAllR) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (index : Bool) (vs : Slice Usize) (xs : List Value)
    (hpe : PureEnvR ctx heap c) (hbig : 2 ^ 60 ≤ Usize.max)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) (hx51 : xs.length ≤ 2 ^ 51)
    (hrl : ∀ rl, c.prog.parseRows xs.length xs = some rl → rl.length ≤ 2 ^ 30)
    (hcap : ∀ rl, c.prog.parseRows xs.length xs = some rl → (KdReqs index rl).length < Usize.max)
    (hroom : heap.cells.val.length + Kd2OutGrowth c Φ index xs + 1 < Usize.max)
    (hlast : ∀ rl, c.prog.parseRows xs.length xs = some rl → ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2) :
    eval.keyed.keyed_out ctx heap frame index vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (Kd2OutGrowth c Φ index xs) ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (keyedOut c Φ index xs) ⦄ := by
  unfold eval.keyed.keyed_out
  have hlen : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  have hmax := Slice.length_ineq vs
  refine spec_bind (kd_parse_rows_spec ctx heap c.prog hpe.1 vs xs hvs) ?_
  intro o ho
  rw [kd_keyedOut_eq]
  cases hpr : c.prog.parseRows xs.length xs with
  | none =>
    rw [hpr] at ho
    cases o with
    | none =>
      simp only [spec_ok]
      exact ⟨Grew.refl hpe.2.2.1 |>.mono (by omega), trivial⟩
    | some rows => exact ho.elim
  | some rl =>
    rw [hpr] at ho
    cases o with
    | none => exact ho.elim
    | some rows =>
      simp only [Option.bind_some]
      have hpl := kd_pr_length c.prog xs.length xs rl le_rfl hpr
      have hrlen : rows.val.length = rl.length := kd_rowsRep_length ho.1
      have hrl30 : rl.length ≤ 2 ^ 30 := hrl rl hpr
      have hfl : (rl.flatMap (·.2)).length ≤ xs.length := by
        rw [← hpl]; exact kd_flat_le_sum rl
      have hroom' : heap.cells.val.length + Kd2Growth c Φ index rl + 1 < Usize.max := by
        unfold Kd2OutGrowth at hroom; rw [hpr] at hroom; exact hroom
      have := kd2_keyed_rows_spec hraise ctx heap c frame Φ index rows vs rl hpe hΦ ho.1 ho.2
        (by
          rw [hrlen]
          have h1 : rl.length * rl.length ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul hrl30 hrl30
          have h2 : (2 : ℕ) ^ 30 * 2 ^ 30 = 2 ^ 60 := by norm_num
          omega)
        (by rw [hrlen]; exact hrl30) (by omega) (by omega) (le_trans hfl hx51) hroom' (hcap rl hpr)
        (hlast rl hpr)
      refine spec_mono this ?_
      intro r hr
      unfold Kd2OutGrowth
      rw [hpr]
      exact hr

end Lemma.Proofs
