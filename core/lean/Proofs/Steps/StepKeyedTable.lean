module
public import Proofs.Steps.StepKeyedElement

/-! Package K2: the instances of the rows of a table that `unique` and `index` read are few: a row
whose key has a part has the place of its first part among the places that the rule reads, and the
places of different instances are different; a table has at most one row whose key has no part (two
such rows conflict). So the cells that make the values of the instances of the rows (`item_outcomes`)
are at most one more than the distinct places that the rule reads. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir Classical

theorem rowsRep_mem {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    (rows : List eval.heap.Row) :
    ∀ rl, RowsRep nodes cs rows rl →
      ∀ r ∈ rows, ∃ p ∈ rl, InstanceRep nodes cs r.instance.val p.1 := by
  induction rows with
  | nil => intro rl h r hr; simp at hr
  | cons r0 xs ih =>
    intro rl h r hr
    cases h with
    | cons hi hk hr' =>
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_cons_self, hi⟩
      · obtain ⟨p, hp, hip⟩ := ih _ hr' r hr
        exact ⟨p, List.mem_cons_of_mem _ hp, hip⟩

/-- The instance that reads a ready thunk of an instance has its key places among the places read. -/
theorem keys_ready_places {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) :
    ∀ t ∈ ts, ∀ I, t = .ready (.inst I) →
      ∃ ps, keyPlaces c.prog I = some ps ∧ ∀ q ∈ ps, q ∈ rs := by
  induction h with
  | nil => intro t ht; simp at ht
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro t' ht' I hI
    rcases List.mem_cons.mp ht' with rfl | ht'
    · subst hI
      cases hf
      exact ⟨ps, hp, fun q hq => by simp [hq]⟩
    · obtain ⟨ps', hp', hq'⟩ := ih t' ht' I hI
      exact ⟨ps', hp', fun q hq => by simp [hq' q hq]⟩
  | @none t rest o rt rr os hf hn hr ih =>
    intro t' ht' I hI
    rcases List.mem_cons.mp ht' with rfl | ht'
    · subst hI
      cases hf
      exact absurd rfl (hn _)
    · obtain ⟨ps', hp', hq'⟩ := ih t' ht' I hI
      exact ⟨ps', hp', fun q hq => by simp [hq' q hq]⟩

theorem keyPlaces_frame {P : Program} {I : Instance} {ps : List Place}
    (h : keyPlaces P I = some ps) :
    (∀ q ∈ ps, q.frame.instance = I) ∧
      ∃ D, P.definitions[I.definition]? = some D ∧ ps.length = D.key.length := by
  obtain ⟨D, hD, hm⟩ := (keyPlaces_iff P I ps).mp h
  refine ⟨?_, D, hD, ListKeysProof.mapM_length_some hm⟩
  intro q hq
  obtain ⟨l, -, hl⟩ := FRFoldKeyed.mapM_mem hm q hq
  unfold Lemma.Proofs.KdKeyPlace at hl
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  rfl

theorem conflict_symm {a b : List Value} (h : Conflict a b) : Conflict b a := by
  obtain ⟨vs, h1, h2⟩ := h
  exact ⟨vs, h2, h1⟩

theorem valueRep_keyed_cell {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {v : Nat}
    {x : Value} (hx : ValueRep nodes cells v x) {rows : alloc.vec.Vec eval.heap.Row}
    (hc : cells[v]? = some (eval.heap.Cell.Keyed rows)) :
    ∃ rl, x = .keyed rl ∧ RowsRep nodes cells rows.val rl := by
  cases hx with
  | keyed h hr =>
    rename_i rows' rl
    have : rows' = rows := by
      rw [h] at hc; exact eval.heap.Cell.Keyed.inj (Option.some.inj hc)
    subst this
    exact ⟨rl, rfl, hr⟩
  | _ => simp_all

/-- The instances of the rows of a table, as cells of the heap, are at most one more than the
distinct places that the keys of the elements read. -/
theorem row_ids_card_le {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hwf : WfHeap nodes cells) {c : Ctx} {M : Memo} {v : Nat} {x : Value} {ts : List Thunk}
    {pp : List Place} {os : List Outcome}
    (hx : ValueRep nodes cells v x) (hts : x.asList? = some ts) (hk : Keys c M ts pp os)
    (hTab : ∀ rl, x = .keyed rl → Distinct rl ∧
      ∀ r ∈ rl, c.prog.keyLen r.1.definition = some r.2.length)
    (S : Finset Usize)
    (hS : ∀ i ∈ S, ∃ rows : alloc.vec.Vec eval.heap.Row,
      cells[v]? = some (eval.heap.Cell.Keyed rows) ∧ ∃ r ∈ rows.val, r.instance = i) :
    S.card ≤ 1 + pp.toFinset.card := by
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i0, hi0⟩
  · simp
  obtain ⟨rows0, hcell0, -⟩ := hS i0 hi0
  obtain ⟨rl, rfl, hr⟩ := valueRep_keyed_cell hx hcell0
  obtain ⟨hD, hL⟩ := hTab rl rfl
  have hts' : ts = rl.map fun r => Thunk.ready (.inst r.1) := by
    simp only [Value.asList?, Option.some.injEq] at hts; exact hts.symm
  -- the instance of an element
  have hrowInst : ∀ i ∈ S, ∃ p ∈ rl, InstanceRep nodes cells i.val p.1 := by
    intro i hi
    obtain ⟨rows1, hc1, r, hr1, rfl⟩ := hS i hi
    have : rows1 = rows0 := by
      rw [hcell0] at hc1; exact (eval.heap.Cell.Keyed.inj (Option.some.inj hc1)).symm
    subst this
    exact rowsRep_mem rows1.val rl hr r hr1
  -- the keyless instances
  let Z : Finset Instance := ((rl.filter fun p => p.2 = []).map (·.1)).toFinset
  have hZ : Z.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Z, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha hb
    obtain ⟨p, ⟨hp, hp2⟩, rfl⟩ := ha
    obtain ⟨p', ⟨hp', hp2'⟩, rfl⟩ := hb
    by_contra hne
    have hpp : p ≠ p' := fun h => hne (by rw [h])
    have : Std.Symm (fun r s : Instance × List Value => ¬ Conflict r.2 s.2) :=
      ⟨fun a b h hc => h (conflict_symm hc)⟩
    have := hD.forall hp hp' hpp
    exact this ⟨[], by rw [hp2]; exact .nil, by rw [hp2']; exact .nil⟩
  let Rimg : Finset Instance := pp.toFinset.image (fun q => q.frame.instance)
  have hB : (Rimg ∪ Z).card ≤ pp.toFinset.card + 1 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le hZ)
  let f : Usize → Instance := fun i =>
    if h : ∃ p ∈ rl, InstanceRep nodes cells i.val p.1 then (Classical.choose h).1
    else Instance.mk 0 [] []
  have hf : ∀ i ∈ S, ∃ p ∈ rl, f i = p.1 ∧ InstanceRep nodes cells i.val p.1 := by
    intro i hi
    have h := hrowInst i hi
    refine ⟨Classical.choose h, (Classical.choose_spec h).1, ?_, (Classical.choose_spec h).2⟩
    simp only [f, h, ↓reduceDIte]
  have hmemB : ∀ i ∈ S, f i ∈ Rimg ∪ Z := by
    intro i hi
    obtain ⟨p, hp, hfi, -⟩ := hf i hi
    rw [hfi]
    by_cases hp2 : p.2 = []
    · refine Finset.mem_union_right _ ?_
      simp only [Z, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨p, ⟨hp, hp2⟩, rfl⟩
    · refine Finset.mem_union_left _ ?_
      have hlen := hL p hp
      obtain ⟨ps, hps, hsub⟩ := keys_ready_places hk _
        (by rw [hts']; exact List.mem_map.mpr ⟨p, hp, rfl⟩) p.1 rfl
      obtain ⟨hfr, D, hD', hlen'⟩ := keyPlaces_frame hps
      have hkl : c.prog.keyLen p.1.definition = some D.key.length := by
        unfold Program.keyLen; rw [hD']; rfl
      have hlen2 : D.key.length = p.2.length := by
        rw [hkl] at hlen; exact (Option.some.inj hlen)
      have hne : ps ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hlen'
        exact hp2 (List.length_eq_zero_iff.mp (by omega))
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil ps hne
      exact Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr (hsub q hq), hfr q hq⟩
  have hcard : S.card ≤ (Rimg ∪ Z).card := by
    apply Finset.card_le_card_of_injOn f hmemB
    · intro i hi i' hi' hff
      obtain ⟨p, hp, hfi, hI⟩ := hf i hi
      obtain ⟨p', hp', hfi', hI'⟩ := hf i' hi'
      have hh : p.1 = p'.1 := by rw [← hfi, ← hfi']; exact hff
      rw [← hh] at hI'
      exact UScalar.eq_of_val_eq (hwf.2.2.2.2.2.1 _ _ _ hI hI')
  omega

end Lemma.Link.Lists
