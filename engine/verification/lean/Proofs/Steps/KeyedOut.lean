module
public import Proofs.Steps.KeyedReqs
public import Proofs.Steps.KeyedRaiseAll

/-! `keyed_rows` and `keyed_out` of `engine/src/core/eval/keyed.rs` against `keyedOut`. The raising of
violations (`raise_all`) is `kdRaiseAll_proof` (`KeyedRaiseAll`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

open Classical in
/-- What `keyedOut` does with the rows of a table. -/
noncomputable def KdRows (c : Ctx) (Φ : Frame) (index : Bool)
    (rows : List (Instance × List Value)) : Option Outcome :=
  if emptyParts rows ≠ [] ∨ (index ∧ ¬ Distinct rows) then
    c.raiseAll Φ ((emptyParts rows).map .keyContainsValue ++
      (if index then (conflictKeys rows).map .keysDistinct else []))
  else if Distinct rows then some (if index then .val (.keyed rows) else .val (.bool true))
  else some (.val (.bool false))

theorem kd_keyedOut_eq (c : Ctx) (Φ : Frame) (index : Bool) (vs : List Value) :
    keyedOut c Φ index vs = (c.prog.parseRows vs.length vs).bind (KdRows c Φ index) := rfl

open Classical in
/-- The requirements that `keyedOut` raises. -/
noncomputable def KdReqs (index : Bool) (rows : List (Instance × List Value)) : List Requirement :=
  (emptyParts rows).map .keyContainsValue ++
    (if index then (conflictKeys rows).map .keysDistinct else [])

theorem kd_rows_true (c : Ctx) (Φ : Frame) (rl : List (Instance × List Value))
    (hE : emptyParts rl = []) (hD : Distinct rl) :
    KdRows c Φ false rl = some (.val (.bool true)) := by
  unfold KdRows
  simp [hE, hD]

theorem kd_rows_false (c : Ctx) (Φ : Frame) (rl : List (Instance × List Value))
    (hE : emptyParts rl = []) (hD : ¬ Distinct rl) :
    KdRows c Φ false rl = some (.val (.bool false)) := by
  unfold KdRows
  simp [hE, hD]

theorem kd_rows_keyed (c : Ctx) (Φ : Frame) (rl : List (Instance × List Value))
    (hE : emptyParts rl = []) (hD : Distinct rl) :
    KdRows c Φ true rl = some (.val (.keyed rl)) := by
  unfold KdRows
  simp [hE, hD]

theorem kd_rows_raise (c : Ctx) (Φ : Frame) (index : Bool) (rl : List (Instance × List Value))
    (h : emptyParts rl ≠ [] ∨ (index = true ∧ ¬ Distinct rl)) :
    KdRows c Φ index rl = c.raiseAll Φ (KdReqs index rl) := by
  unfold KdRows KdReqs
  rw [ite_eq_left h]

/-- The number of new cells that `keyed_rows` makes at most. -/
noncomputable def KdRowsGrowth (index : Bool) (rl : List (Instance × List Value)) : Nat :=
  2 * (KdReqs index rl).length + 1

theorem kd_key_le_flat {rl : List (Instance × List Value)} {r : Instance × List Value}
    (h : r ∈ rl) : r.2.length ≤ (rl.flatMap (·.2)).length := by
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => a.2.length) h)

/-- The requirements of the rows hold at most `2 ^ 51` values when the parts of the rows are. -/
theorem kd_reqs_small {index : Bool} {rl : List (Instance × List Value)}
    (h : (rl.flatMap (·.2)).length ≤ 2 ^ 51) : ∀ q ∈ KdReqs index rl, HeapSpec.ReqSmall q := by
  intro q hq
  simp only [KdReqs, List.mem_append, List.mem_map] at hq
  rcases hq with ⟨v, -, rfl⟩ | hq
  · simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens]
  · split at hq
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      simp only [conflictKeys, List.mem_filterMap] at hk
      obtain ⟨a, ha, hak⟩ := hk
      split at hak
      · cases hak
        have hm : a.1 ∈ rl := List.fst_mem_of_mem_zipIdx ha
        simpa [HeapSpec.ReqSmall, HeapSpec.reqValueLens] using le_trans (kd_key_le_flat hm) h
      · cases hak
    · cases hq

theorem kd_keyed_rows_spec (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (index : Bool) (rows : alloc.vec.Vec eval.heap.Row)
    (vs : Slice Usize) (rl : List (Instance × List Value)) (hpe : PureEnv ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hrows : RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val)) rows.val rl)
    (hlay : KeyedLayout heap 0 rows.val (vs.val.map (·.val)))
    (hsq : rows.val.length * rows.val.length ≤ Usize.max)
    (hl30 : rows.val.length ≤ 2 ^ 30) (hvl : vs.val.length ≤ 2 ^ 51)
    (hparts : (rl.flatMap (·.2)).length ≤ Usize.max) (hp51 : (rl.flatMap (·.2)).length ≤ 2 ^ 51)
    (hroom : heap.cells.val.length + KdRowsGrowth index rl < Usize.max)
    (hlast : ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2) :
    eval.keyed.keyed_rows ctx heap frame index rows vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (KdRowsGrowth index rl) ∧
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
  have hgrow : 1 ≤ KdRowsGrowth index rl := by unfold KdRowsGrowth; omega
  have hlen : heap.cells.val.length + 2 ≤ Usize.max := by unfold KdRowsGrowth at hroom; omega
  -- the leaves
  have leafBool : ∀ x : Bool, eval.cells.value_bool heap x ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (KdRowsGrowth index rl) ∧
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
        Grew ctx.program.exprs.nodes.val heap r.2 (KdRowsGrowth index rl) ∧
          OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (KdRows c Φ index rl) ⦄ := by
    intro reqs hreqs hcond
    have hd : (alloc.vec.Vec.deref reqs).val = reqs.val := s1_deref_val _
    have hreqs' : List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap)
        (alloc.vec.Vec.deref reqs).val (KdReqs index rl) := by rw [hd]; exact hreqs
    have hlr : reqs.val.length = (KdReqs index rl).length := hreqs.length_eq
    have hK : 1 ≤ (KdReqs index rl).length := by
      rcases hcond with h | ⟨hi, hD⟩
      · have : 0 < (emptyParts rl).length := List.length_pos_iff.mpr h
        simp only [KdReqs, List.length_append, List.length_map]
        omega
      · subst hi
        have : 0 < (conflictKeys rl).length :=
          List.length_pos_iff.mpr (fun h0 => hD ((kd_distinct_iff rl).mpr h0))
        simp only [KdReqs, ↓reduceIte, List.length_append, List.length_map]
        omega
    obtain ⟨o, heap', hr, hg, ho⟩ := kdRaiseAll_proof ctx heap c frame Φ (alloc.vec.Vec.deref reqs) _
      hpe hΦ hreqs' (kd_reqs_small hp51) (by rw [hd, hlr]; unfold KdRowsGrowth at hroom; omega)
    rw [hr]
    simp only [spec_ok]
    refine ⟨hg.mono (by rw [hd, hlr]; unfold KdRowsGrowth; omega), ?_⟩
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
    have hKb : (KdReqs true rl).length < Usize.max := by
      unfold KdRowsGrowth at hroom; omega
    have leafPairs : ∀ reqs : alloc.vec.Vec eval.heap.Requirement,
        List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap) reqs.val
          ((emptyParts rl).map .keyContainsValue) →
        (emptyParts rl ≠ [] ∨ (true = true ∧ ¬ Distinct rl)) →
        (do
          let reqs1 ← eval.keyed.keyed_rows_loop1 rows vs conflicting reqs 0#usize
          eval.outcomes.raise_all ctx heap frame reqs1.deref) ⦃ r =>
            Grew ctx.program.exprs.nodes.val heap r.2 (KdRowsGrowth true rl) ∧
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


theorem kd_len_le_sum (rl : List (Instance × List Value)) :
    rl.length ≤ (rl.map fun r => r.2.length + 1).sum := by
  induction rl with
  | nil => simp
  | cons r rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem kd_flat_le_sum (rl : List (Instance × List Value)) :
    (rl.flatMap (·.2)).length ≤ (rl.map fun r => r.2.length + 1).sum := by
  induction rl with
  | nil => simp
  | cons r rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]; omega

theorem kd_usize_max_big {heap : eval.heap.Heap} (h : HeapRoom heap) : 2 ^ 60 ≤ Usize.max := by
  unfold HeapRoom at h
  have h45 : 2 ^ 45 ≤ Usize.max := by omega
  have hb : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp [Usize.max, UScalarTy.numBits, Usize.numBits]
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [hb, h32] at h45; norm_num at h45
  · rw [hb, h64]; norm_num

/-- The number of new cells that `keyed_out` makes at most. -/
noncomputable def KdOutGrowth (P : Program) (index : Bool) (xs : List Value) : Nat :=
  match P.parseRows xs.length xs with
  | some rl => KdRowsGrowth index rl
  | none => 0

theorem kd_keyed_out_spec (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (index : Bool) (vs : Slice Usize) (xs : List Value)
    (hpe : PureEnv ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hvl : vs.val.length ≤ 2 ^ 30)
    (hgr : KdOutGrowth c.prog index xs < 2 ^ 45)
    (hlast : ∀ rl, c.prog.parseRows xs.length xs = some rl → ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2) :
    eval.keyed.keyed_out ctx heap frame index vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (KdOutGrowth c.prog index xs) ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (keyedOut c Φ index xs) ⦄ := by
  unfold eval.keyed.keyed_out
  have hlen : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  have hmax := Slice.length_ineq vs
  have hroomH : HeapRoom heap := hpe.2.2.2.2.1
  have hbig := kd_usize_max_big hroomH
  have hsq : vs.val.length * vs.val.length ≤ Usize.max :=
    le_trans (Nat.mul_le_mul hvl hvl) (by calc 2 ^ 30 * 2 ^ 30 = 2 ^ 60 := by norm_num
                                              _ ≤ Usize.max := hbig)
  have hroom : heap.cells.val.length + KdOutGrowth c.prog index xs < Usize.max := by
    unfold HeapRoom at hroomH; omega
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
      have hrl : rows.val.length = rl.length := kd_rowsRep_length ho.1
      have hrl' : rl.length ≤ xs.length := by
        rw [← hpl]; exact kd_len_le_sum rl
      have hfl : (rl.flatMap (·.2)).length ≤ xs.length := by
        rw [← hpl]; exact kd_flat_le_sum rl
      have hroom' : heap.cells.val.length + KdRowsGrowth index rl < Usize.max := by
        unfold KdOutGrowth at hroom; rw [hpr] at hroom; exact hroom
      have hsq' : rows.val.length * rows.val.length ≤ Usize.max := by
        rw [hrl]; calc rl.length * rl.length ≤ vs.val.length * vs.val.length :=
              Nat.mul_le_mul (by omega) (by omega)
          _ ≤ Usize.max := hsq
      have hl := hlast rl hpr
      have := kd_keyed_rows_spec ctx heap c frame Φ index rows vs rl hpe hΦ ho.1 ho.2 hsq'
        (by rw [hrl]; omega) (le_trans hvl (by norm_num)) (by omega)
        (le_trans hfl (by rw [hlen]; exact le_trans hvl (by norm_num))) hroom' hl
      refine spec_mono this ?_
      intro r hr
      unfold KdOutGrowth
      rw [hpr]
      exact hr

end Lemma.Proofs
