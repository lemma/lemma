module
public import Proofs.Machine.PlaceRoom
public import Proofs.Machine.CostReads
public import Proofs.Steps.StepKeyedFinal
public import Proofs.Steps.ListsOperand
public import Proofs.ListKeys

/-! What `place_room` has checked is the room that the rule of a place needs, before the rule runs:
the distinct places that it reads are places of the memo, and a list or a table that it gives is a
list of expressions of the program, two lists of the memo joined, or the rows of a list of the
memo (`StepSide.cost`, and the rows of a keyed list). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Classical

/-- A value that a place of the memo has is a value of the heap. -/
theorem memo_value_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {m : eval.outcome.Memo} {es : List Entry} (hm : MemoEntriesRep nodes heap m es) {x : Place}
    {w : Value} (h : Memo.ofEntries es x = some (.val w)) : ∃ v, ValueRep nodes heap v w := by
  obtain ⟨e, he, -, ho⟩ := Lemma.Link.Lists.kd_ofEntries_exists h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨y, -, hy⟩ := (entriesRep_get hm).2 i e hi
  have hout := hy.2
  rw [ho] at hout
  generalize y.2 = yo at hout
  cases hout with
  | val hv => exact ⟨_, hv⟩

/-- A list or a table that a place of the memo has is small: it is a cell of the heap. -/
theorem memo_list_small {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {m : eval.outcome.Memo} {es : List Entry} (hm : MemoEntriesRep nodes heap m es)
    (hs : CellsSmall heap) {x : Place} {w : Value} {ts : List Thunk}
    (h : Memo.ofEntries es x = some (.val w)) (hts : w.asList? = some ts) :
    ts.length ≤ stepRoom := by
  obtain ⟨v, hv⟩ := memo_value_rep hm h
  exact asList_len_of_small hs hv hts

theorem operandLen_of {es : List Entry} {x : Place} {w : Value} {ts : List Thunk}
    (h : Memo.ofEntries es x = some (.val w)) (hts : w.asList? = some ts) :
    operandLen es x = ts.length := by
  simp [operandLen, h, hts]

/-- The room of the rule of a place, from what `rule_room` has checked, over any memo of entries. -/
theorem cost_of_rule_room {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hm : MemoEntriesRep nodes heap memo es)
    (hcs : CellsSmall heap) (henc : c.Representable) {π : Place} (hroom : RuleRoomOk es π heap)
    (hhas : c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) :
    ∀ rs o, Step c (Memo.ofEntries es) π rs o →
      rs.dedup.length ≤ stepRoom ∧ (π.expr.GivesRows → o.listLen ≤ stepRoom) := by
  intro rs o hst
  have hmax := Lemma.Link.Meas.dim_usize_max henc.1.1
  refine ⟨?_, ?_⟩
  · have hsub : rs.dedup ⊆ es.map (·.place) := by
      intro r hr
      obtain ⟨x, hx⟩ := hst.defd r (List.mem_dedup.mp hr)
      obtain ⟨e', he', hp, -⟩ := Lemma.Link.Lists.kd_ofEntries_exists hx
      exact List.mem_map.mpr ⟨e', he', hp⟩
    have := ((List.nodup_dedup rs).subperm hsub).length_le
    have h2 := hroom.2.1
    simp only [List.length_map] at this
    omega
  · intro hg
    obtain ⟨Φ, e⟩ := π
    cases e <;> simp only [Expr.GivesRows] at hg
    case list xs ty =>
      cases hst
      simp only [Outcome.listLen, List.length_map]
      rcases hhas with h | ⟨m, u, h⟩
      · have := (henc.1.2.2.1.2.2.2.2.2.2.1 _ h).1
        simp only [Expr.parts, nameLimit] at this
        omega
      · cases h
    case append a b =>
      cases hst with
      | append h ho =>
        rcases FSeek.strict_cases ho with ⟨S, hS, rfl⟩ | ⟨vs, hvs, hf⟩
        · simp [Outcome.listLen]
        · cases h with
          | cons ha hr =>
            cases hr with
            | cons hb hr2 =>
              cases hr2
              rename_i oa ob
              cases oa with
              | violation => simp [Outcome.value?] at hvs
              | val va =>
                cases ob with
                | violation => simp [Outcome.value?] at hvs
                | val vb =>
                  simp only [List.mapM_cons, List.mapM_nil, Outcome.value?] at hvs
                  have hvs' : vs = [va, vb] := by simpa using hvs.symm
                  subst hvs'
                  simp only [appendOut] at hf
                  cases hxa : va.asList? with
                  | none => simp [hxa] at hf
                  | some ta =>
                    cases hxb : vb.asList? with
                    | none => simp [hxa, hxb] at hf
                    | some tb =>
                      simp only [hxa, hxb, Option.bind_some, Option.map_some,
                        Option.some.injEq] at hf
                      subst hf
                      have := hroom.2.2 a b rfl
                      rw [operandLen_of ha hxa, operandLen_of hb hxb] at this
                      simp only [Outcome.listLen, List.length_append]
                      exact this
    case unique l =>
      rcases keyed_step_shape (index := false) hst with
        ⟨v, ts, rs0, os, hl, hts, hk, ho, -⟩ | ⟨o1, hl, hn⟩
      · have hsmall := memo_list_small hm hcs hl hts
        rcases FSeek.strict_cases ho with ⟨S, hS, rfl⟩ | ⟨vs, hvs, hf⟩
        · simp [Outcome.listLen]
        · unfold keyedOut at hf
          obtain ⟨rows, hrows, hf⟩ := Option.bind_eq_some_iff.mp hf
          have := (ListKeysProof.keys_rows hk vs vs.length rows hvs le_rfl hrows).1
          split_ifs at hf <;> first
            | contradiction
            | (cases hf; simp [Outcome.listLen])
            | (unfold Ctx.raiseAll violationOf at hf
               split at hf <;> cases hf
               simp [Outcome.listLen])
      · cases hst with
        | unique hl' hv' =>
          rw [hl] at hl'
          cases hl'
          exact absurd rfl (hn _)
        | uniqueNone hl' hn' =>
          cases o with
          | val w => exact absurd rfl (hn' w)
          | violation => simp [Outcome.listLen]
    case index l =>
      rcases keyed_step_shape (index := true) hst with
        ⟨v, ts, rs0, os, hl, hts, hk, ho, -⟩ | ⟨o1, hl, hn⟩
      · have hsmall := memo_list_small hm hcs hl hts
        rcases FSeek.strict_cases ho with ⟨S, hS, rfl⟩ | ⟨vs, hvs, hf⟩
        · simp [Outcome.listLen]
        · unfold keyedOut at hf
          obtain ⟨rows, hrows, hf⟩ := Option.bind_eq_some_iff.mp hf
          have := (ListKeysProof.keys_rows hk vs vs.length rows hvs le_rfl hrows).1
          split_ifs at hf <;> first
            | contradiction
            | (cases hf; simp only [Outcome.listLen]; omega)
            | (unfold Ctx.raiseAll violationOf at hf
               split at hf <;> cases hf
               simp [Outcome.listLen])
      · cases hst with
        | index hl' hv' =>
          rw [hl] at hl'
          cases hl'
          exact absurd rfl (hn _)
        | indexNone hl' hn' =>
          cases o with
          | val w => exact absurd rfl (hn' w)
          | violation => simp [Outcome.listLen]

/-- The room of the rule of a place, from what `place_room` has checked. -/
theorem cost_of_room {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (henv : AnswerEnv ctx heap c memo es)
    {π : Place} (hroom : PlaceRoomOk c es π heap)
    (hhas : c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) :
    ∀ rs o, Step c (Memo.ofEntries es) π rs o →
      rs.dedup.length ≤ stepRoom ∧ (π.expr.GivesRows → o.listLen ≤ stepRoom) :=
  have hm := henv.2.2.2.2.2.1
  cost_of_rule_room ⟨hm.1, hm.2.2⟩ henv.2.2.2.2.2.2.2.1 henv.2.2.1
    ⟨hroom.1, hroom.2.1, hroom.2.2.2⟩ hhas

/-- The outcomes that a `unique` or an `index` reads have room, from what `place_room` has checked. -/
theorem raw_of_room {c : Ctx} {es : List Entry} {π : Place} {heap : eval.heap.Heap}
    (hroom : PlaceRoomOk c es π heap) :
    ∀ le, (π.expr = .unique le ∨ π.expr = .index le) → ∀ v ts rs os,
      Memo.ofEntries es ⟨π.frame, le⟩ = some (.val v) → v.asList? = some ts →
      Keys c (Memo.ofEntries es) ts rs os → os.length ≤ heapRoom := by
  intro le hle v ts rs os hv hts hk
  have h := hroom.2.2.1 le hle
  rw [operandLen_of hv hts] at h
  have h1 := (Nat.le_div_iff_mul_le (by omega)).mp h
  have h2 := (Lemma.Link.Lists.keys_scan_lengths
    (fun hd => Lemma.Link.QueryLists.key_le_kappa hd) hk).2
  rw [Nat.add_comm] at h1
  exact h2.trans h1

end Lemma.Machine
