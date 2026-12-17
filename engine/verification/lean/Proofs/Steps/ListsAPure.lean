module
public import Proofs.Steps.ListsFound
public import Proofs.Steps.PureProofs

/-! The pure functions of ranges (`engine/src/core/eval/lists.rs`): `range_out`,
`end_out`, `member_out`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem slice_len_eq (vs : Slice Usize) (k : Usize) :
    (Slice.len vs = k) ↔ vs.val.length = k.val := by
  constructor
  · intro h
    have := congrArg (fun u : Usize => u.val) h
    simpa [Slice.len_val] using this
  · intro h
    apply UScalar.eq_of_val_eq
    simpa [Slice.len_val] using h

theorem valuesRep_two {nodes : List ir.program.Node} {cs : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (h : ValuesRep nodes cs vs xs) (h2 : vs.val.length = 2) :
    ∃ a b x y, vs.val = [a, b] ∧ xs = [x, y] ∧ ValueRep nodes cs a.val x ∧
      ValueRep nodes cs b.val y := by
  unfold ValuesRep at h
  have hl := h.length_eq
  simp only [List.length_map] at hl
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp h2
  rw [hab] at h
  simp only [List.map_cons, List.map_nil] at h
  cases h with
  | cons h1 h' =>
    cases h' with
    | cons h2' h'' =>
      cases h''
      rename_i x y
      exact ⟨a, b, x, y, hab, rfl, h1, h2'⟩

theorem valuesRep_one {nodes : List ir.program.Node} {cs : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (h : ValuesRep nodes cs vs xs) (h1 : vs.val.length = 1) :
    ∃ a x, vs.val = [a] ∧ xs = [x] ∧ ValueRep nodes cs a.val x := by
  unfold ValuesRep at h
  obtain ⟨a, hab⟩ := List.length_eq_one_iff.mp h1
  rw [hab] at h
  simp only [List.map_cons, List.map_nil] at h
  cases h with
  | cons h1 h' =>
    cases h'
    rename_i x
    exact ⟨a, x, hab, rfl, h1⟩

theorem valuesRep_length {nodes : List ir.program.Node} {cs : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (h : ValuesRep nodes cs vs xs) : vs.val.length = xs.length := by
  have := h.length_eq
  simpa using this

theorem pure_rangeOut : Pure.rangeOut := by
  intro ctx heap c vs xs henv hvs
  unfold eval.lists.range_out
  have hlen := valuesRep_length hvs
  by_cases h2 : vs.val.length = 2
  · obtain ⟨a, b, x, y, hvab, rfl, hx, hy⟩ := valuesRep_two hvs h2
    have hc : (Slice.len vs = 2#usize) := (slice_len_eq vs 2#usize).mpr (by simpa using h2)
    simp only [hc, ↓reduceIte]
    rw [slice_index_ok vs 0#usize a (by simp [hvab]), slice_index_ok vs 1#usize b (by simp [hvab])]
    simp only [Std.bind_ok]
    obtain ⟨r, heap', hr, hext, hw, hrep⟩ := Pure.orderedRange_proof ctx heap c a b x y henv hx hy
    rw [hr]
    simp only [Std.bind_ok]
    exact ⟨_, _, rfl, hext, hw, .val hrep⟩
  · have hc : ¬ (Slice.len vs = 2#usize) := fun h => h2 (by simpa using (slice_len_eq vs 2#usize).mp h)
    simp only [hc, ↓reduceIte]
    refine ⟨none, heap, rfl, HeapSpec.heapExtends_refl _, henv.2.2.1, ?_⟩
    have : xs.length ≠ 2 := by omega
    match xs, this with
    | [], _ => simp [OptOutcomeRep, Ir.rangeOut]
    | [_], _ => simp [OptOutcomeRep, Ir.rangeOut]
    | [_, _], h => exact absurd rfl h
    | _ :: _ :: _ :: _, _ => simp [OptOutcomeRep, Ir.rangeOut]

theorem pure_endOut : Pure.endOut := by
  intro ctx heap c u vs xs henv hvs
  unfold eval.lists.end_out
  have hlen := valuesRep_length hvs
  by_cases h1 : vs.val.length = 1
  · obtain ⟨a, x, hva, rfl, hx⟩ := valuesRep_one hvs h1
    have hc : (Slice.len vs = 1#usize) := (slice_len_eq vs 1#usize).mpr (by simpa using h1)
    simp only [hc, ↓reduceIte]
    rw [slice_index_ok vs 0#usize a (by simp [hva])]
    simp only [Std.bind_ok]
    cases hx with
    | radical h | pair h | bool h => rw [given_index_cell heap a _ h]; simp [OptOutcomeRep, Ir.endOut]
    | num h hv hq => rw [given_index_cell heap a _ h]; simp [OptOutcomeRep, Ir.endOut]
    | amt h hv hq hm => rw [given_index_cell heap a _ h]; simp [OptOutcomeRep, Ir.endOut]
    | text h _ hp => rw [given_index_cell heap a _ h]; simp [OptOutcomeRep, Ir.endOut]
    | inst h hj => rw [given_index_cell heap a _ h]; simp [OptOutcomeRep, Ir.endOut]
    | list h _ ht => rw [given_index_cell heap a _ h]; simp [OptOutcomeRep, Ir.endOut]
    | keyed h _ _ hr => rw [given_index_cell heap a _ h]; simp [OptOutcomeRep, Ir.endOut]
    | range h hl hh =>
      rw [given_index_cell heap a _ h]
      cases u
      · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
        exact ⟨_, rfl, by simp only [Ir.endOut, OptOutcomeRep]; exact OutcomeRep.val hl⟩
      · simp only [↓reduceIte, Std.bind_ok]
        exact ⟨_, rfl, by simp only [Ir.endOut, OptOutcomeRep]; exact OutcomeRep.val hh⟩
  · have hc : ¬ (Slice.len vs = 1#usize) := fun h => h1 (by simpa using (slice_len_eq vs 1#usize).mp h)
    simp only [hc, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    have : xs.length ≠ 1 := by omega
    match xs, this with
    | [], _ => simp [OptOutcomeRep, Ir.endOut]
    | [_], h => exact absurd rfl h
    | _ :: _ :: _, _ => simp [OptOutcomeRep, Ir.endOut]

theorem gives_value_bool {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : PureEnv ctx heap c) (b : Bool) :
    GivesOutcome ctx heap (do
        let (i3, heap1) ← eval.cells.value_bool heap b
        ok (some (eval.outcome.Outcome.Val i3), heap1)) (some (.val (.bool b))) := by
  obtain ⟨hP, hWP, hwf, hδ, hroom, hsm, hT⟩ := henv
  have hlen1 : heap.cells.val.length + 2 ≤ Usize.max := by have := hroom.slack; omega
  have hbool := value_bool_spec heap b hwf hlen1
  obtain ⟨⟨v, heap1⟩, hr, hg, hv⟩ := spec_imp_exists hbool
  simp only [hr, Std.bind_ok]
  exact ⟨_, _, rfl, hg.1, hg.2.1, OutcomeRep.val hv⟩

theorem gives_bind2 {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {α : Type}
    {A B : Result α} {K : α → α → Result (Option eval.outcome.Outcome × eval.heap.Heap)}
    {r1 r2 : α} {l : Option Outcome} (h1 : A = .ok r1) (h2 : B = .ok r2)
    (h : GivesOutcome ctx heap (K r1 r2) l) :
    GivesOutcome ctx heap (do let o ← A; let o1 ← B; K o o1) l := by
  rw [h1, h2]
  simpa using h

theorem pure_memberOut : Pure.memberOut := by
  intro ctx heap c vs xs henv hvs
  obtain ⟨hP, hWP, hwf, hδ, hroom, hsm, hT⟩ := henv
  have henv : PureEnv ctx heap c := ⟨hP, hWP, hwf, hδ, hroom, hsm, hT⟩
  unfold eval.lists.member_out
  have hlen := valuesRep_length hvs
  by_cases h2 : vs.val.length = 2
  · obtain ⟨a, b, x, y, hvab, rfl, hx, hy⟩ := valuesRep_two hvs h2
    have hc : (Slice.len vs = 2#usize) := (slice_len_eq vs 2#usize).mpr (by simpa using h2)
    have hb : (Slice.len vs != 2#usize) = false := by simp [hc]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [slice_index_ok vs 1#usize b (by simp [hvab])]
    simp only [Std.bind_ok]
    cases hy with
    | radical h | pair h | bool h =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok]
      exact ⟨none, heap, rfl, HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.memberOut]⟩
    | num h hv hq =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok]
      exact ⟨none, heap, rfl, HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.memberOut]⟩
    | amt h hv hq hm =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok]
      exact ⟨none, heap, rfl, HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.memberOut]⟩
    | text h hp =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok]
      exact ⟨none, heap, rfl, HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.memberOut]⟩
    | inst h hj =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok]
      exact ⟨none, heap, rfl, HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.memberOut]⟩
    | list h ht =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok]
      exact ⟨none, heap, rfl, HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.memberOut]⟩
    | keyed h hr =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok]
      exact ⟨none, heap, rfl, HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.memberOut]⟩
    | @range _ lo hi xl xh h hl hh =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok]
      rw [slice_index_ok vs 0#usize a (by simp [hvab])]
      simp only [Std.bind_ok]
      obtain ⟨r1, hr1, hm1⟩ := Pure.opCmp_proof ctx heap c lo a xl x henv hl hx
      obtain ⟨r2, hr2, hm2⟩ := Pure.opCmp_proof ctx heap c a hi x xh henv hx hh
      refine gives_bind2 hr1 hr2 ?_
      cases r1 with
      | none =>
        cases hc1 : opCmp xl x with
        | none => exact ⟨none, heap, rfl, HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.memberOut, hc1]⟩
        | some _ => rw [hc1] at hm1; exact hm1.elim
      | some o1 =>
        cases r2 with
        | none =>
          cases hc2 : opCmp x xh with
          | none =>
            exact ⟨none, heap, rfl, HeapSpec.heapExtends_refl _, hwf, by
              simp only [OptOutcomeRep, Ir.memberOut]
              cases opCmp xl x <;> simp [hc2]⟩
          | some _ => rw [hc2] at hm2; exact hm2.elim
        | some o2 =>
          cases hc1 : opCmp xl x with
          | none => rw [hc1] at hm1; exact hm1.elim
          | some p1 =>
            cases hc2 : opCmp x xh with
            | none => rw [hc2] at hm2; exact hm2.elim
            | some p2 =>
              rw [hc1] at hm1
              rw [hc2] at hm2
              cases o1 <;> cases p1 <;> simp only [OrderingRep] at hm1 <;>
              cases o2 <;> cases p2 <;> simp only [OrderingRep] at hm2 <;>
              simp [Ir.memberOut, hc1, hc2] <;>
              first | exact gives_value_bool henv true | exact gives_value_bool henv false
  · have hc : ¬ (Slice.len vs = 2#usize) := fun h => h2 (by simpa using (slice_len_eq vs 2#usize).mp h)
    have hb : (Slice.len vs != 2#usize) = true := by simpa using hc
    simp only [hb, ↓reduceIte]
    refine ⟨none, heap, rfl, HeapSpec.heapExtends_refl _, hwf, ?_⟩
    have : xs.length ≠ 2 := by omega
    match xs, this with
    | [], _ => simp [OptOutcomeRep, Ir.memberOut]
    | [_], _ => simp [OptOutcomeRep, Ir.memberOut]
    | [_, _], h => exact absurd rfl h
    | _ :: _ :: _ :: _, _ => simp [OptOutcomeRep, Ir.memberOut]

end Lemma.Link.Lists
