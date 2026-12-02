module
public import Proofs.Machine.Run
public import Proofs.ListKeys
public import Proofs.PassedList
public import Proofs.Bound

/-! Package K3 (the pairs of an `index`), the rule of one place: the pairs that an `index` place makes
are at most half the square of the length of its operand's list (`index_pairs_le`). The sources of a
rule that its read places do not already have are those of the pairs of conflicting rows of the
operand (`conflictPairs`), each pair once. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.ListKeysProof Lemma.Ir.BoundProof

open Classical

/-- The sources of a place that a rule reads that the outcome has: the rule passes them on. -/
def PassedOn (M : Memo) (rs : List Place) (o : Outcome) : Prop :=
  ∀ s ∈ o.sources, ∃ r ∈ rs, ∃ x, M r = some x ∧ s ∈ x.sources

theorem pairsMade_index_zero {M : Memo} {rs : List Place} {Φ : Frame} {l : Expr} {o : Outcome}
    (h : PassedOn M rs o) : pairsMade M rs ⟨Φ, .index l⟩ o = 0 := by
  unfold pairsMade
  simp only
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro s hs hp
  obtain ⟨r, hr, x, hx, hsx⟩ := h s hs
  have := (of_decide_eq_true hp).2 r hr
  rw [hx] at this
  exact this s (by simpa using hsx) rfl

theorem passedOn_mono {M : Memo} {rs rs' : List Place} {o : Outcome} (h : PassedOn M rs o)
    (hs : ∀ r ∈ rs, r ∈ rs') : PassedOn M rs' o := by
  intro s hs'
  obtain ⟨r, hr, x, hx, hsx⟩ := h s hs'
  exact ⟨r, hs r hr, x, hx, hsx⟩

theorem forces_passed {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) : PassedOn M rt o := by
  intro s hs
  cases h with
  | ready => simp [Outcome.sources] at hs
  | pending hm => exact ⟨_, by simp, o, hm, hs⟩

theorem keys_passed {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) : ∀ o ∈ os, PassedOn M rs o := by
  induction h with
  | nil => simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · intro s hs
      simp [Outcome.sources] at hs
    · rcases List.mem_append.mp ho with ho | ho
      · have hg : ∀ (ps' : List Place) (oks' : List Outcome), Gets M ps' oks' → ∀ o ∈ oks',
            ∃ r ∈ ps', M r = some o := by
          intro ps' oks' hg
          induction hg with
          | nil => simp
          | cons hm _ ih' =>
            intro o ho
            rcases List.mem_cons.mp ho with rfl | ho
            · exact ⟨_, by simp, hm⟩
            · obtain ⟨r, hr, hm'⟩ := ih' o ho
              exact ⟨r, List.mem_cons_of_mem _ hr, hm'⟩
        obtain ⟨r, hr, hm⟩ := hg ps oks hk o ho
        intro s hs
        exact ⟨r, by simp [hr], o, hm, hs⟩
      · exact passedOn_mono (ih o ho) (by intro r hr; simp [hr])
  | @none t rest o' rt rr os hf hn hr ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact passedOn_mono (forces_passed hf) (by intro r hr; simp [hr])
    · exact passedOn_mono (ih o ho) (by intro r hr; simp [hr])

theorem needed_sources {os : List Outcome} {o : Outcome} (h : Outcome.needed os = some o) :
    ∀ s ∈ o.sources, ∃ o' ∈ os, s ∈ o'.sources := by
  intro s hs
  unfold Outcome.needed violationOf at h
  split_ifs at h with h0
  cases h
  simp only [Outcome.sources] at hs
  unfold Sources.needed at hs
  have hs' : s ∈ Sources.dedup (os.flatMap Outcome.sources) := by
    split_ifs at hs
    · exact (List.mem_filter.mp hs).1
    · exact hs
  have := Sources.mem_dedup.mp hs'
  obtain ⟨o', ho', hso⟩ := List.mem_flatMap.mp this
  exact ⟨o', ho', hso⟩

theorem conflictPairs_length : ∀ rows : List (Instance × List Value),
    2 * (conflictPairs rows).length + rows.length ≤ rows.length * rows.length
  | [] => by simp [conflictPairs]
  | r :: rest => by
    have ih := conflictPairs_length rest
    have h1 : (conflictPairs (r :: rest)).length ≤ rest.length + (conflictPairs rest).length := by
      rw [conflictPairs, List.length_append, List.length_map]
      have := List.length_filter_le (fun s => decide (Conflict r.2 s.2)) rest
      omega
    simp only [List.length_cons]
    nlinarith

/-- The `keysDistinct` sources that are made from a list of requirements are at most the pairs. -/
theorem keysDistinct_count {c : Ctx} {Φ : Frame} {rows : List (Instance × List Value)}
    {o : Outcome}
    (h : c.raiseAll Φ ((emptyParts rows).map .keyContainsValue ++
      (conflictPairs rows).map fun p => .keysDistinct p.1 p.2) = some o) (p : Source → Bool)
    (hp : ∀ s, p s = true → ∃ a b, s.requirement = .keysDistinct a b) :
    (o.sources.filter p).length ≤ (conflictPairs rows).length := by
  unfold Ctx.raiseAll at h
  unfold violationOf at h
  split_ifs at h with h0
  cases h
  simp only [Outcome.sources]
  set X := List.map (fun r => (⟨c.subject Φ, r⟩ : Source))
    ((emptyParts rows).map .keyContainsValue ++ (conflictPairs rows).map fun p => .keysDistinct p.1 p.2)
    with hX
  have hsub : List.Subperm ((Sources.dedup X).filter p) (X.filter p) := by
    refine List.Nodup.subperm ((Sources.nodup_dedup X).filter p) ?_
    intro s hs
    obtain ⟨hs1, hs2⟩ := List.mem_filter.mp hs
    exact List.mem_filter.mpr ⟨Sources.mem_dedup.mp hs1, hs2⟩
  refine hsub.length_le.trans ?_
  rw [hX, List.map_append, List.filter_append, List.length_append]
  have h1 : (List.filter p (List.map (fun r => (⟨c.subject Φ, r⟩ : Source))
      (List.map Requirement.keyContainsValue (emptyParts rows)))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs hps
    obtain ⟨a, b, hab⟩ := hp s hps
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    simp at hab
  rw [h1]
  simp only [List.length_nil, zero_add]
  exact (List.length_filter_le _ _).trans (by simp)

theorem passedOn_val {M : Memo} {rs : List Place} {x : Value} : PassedOn M rs (.val x) := by
  intro s hs
  simp [Outcome.sources] at hs

theorem keyedOut_pairs {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    {rows : List (Instance × List Value)} (h : keyedOut c Φ true vs = some o)
    (hp : c.prog.parseRows vs.length vs = some rows) {M : Memo} {rs : List Place} {l : Expr} :
    pairsMade M rs ⟨Φ, .index l⟩ o ≤ (conflictPairs rows).length := by
  unfold keyedOut at h
  rw [hp] at h
  simp only [Option.bind_some] at h
  by_cases h1 : emptyParts rows ≠ [] ∨ ¬ Distinct rows
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using h1))] at h
    simp only [↓reduceIte] at h
    unfold pairsMade
    simp only
    refine le_trans (List.Sublist.length_le (List.monotone_filter_right _ ?_)) (keysDistinct_count h
      (fun s => decide ((match s.requirement with | .keysDistinct _ _ => true | _ => false) = true)) ?_)
    · intro s hs
      simp only [decide_eq_true_eq] at hs ⊢
      exact hs.1
    · intro s hs
      simp only [decide_eq_true_eq] at hs
      cases hr : s.requirement <;> simp_all
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h1))] at h
    have hd : Distinct rows := not_not.mp (not_or.mp h1).2
    rw [ite_eq_left_of_eq_true _ _ (eq_true hd)] at h
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    rw [pairsMade_index_zero passedOn_val]
    exact Nat.zero_le _

/-- The pairs that an `index` place makes are at most half the square of the length of its
operand's list: twice the pairs is at most the square. -/
theorem index_pairs_le {c : Ctx} {M : Memo} {Φ : Frame} {l : Expr} {rs : List Place} {o : Outcome}
    (h : Step c M ⟨Φ, .index l⟩ rs o) :
    2 * pairsMade M rs ⟨Φ, .index l⟩ o ≤ lenOf (M ⟨Φ, l⟩) * lenOf (M ⟨Φ, l⟩) := by
  cases h with
  | indexNone hl hn =>
    rw [pairsMade_index_zero (rs := [⟨Φ, l⟩]) (fun s hs => ⟨⟨Φ, l⟩, by simp, o, hl, hs⟩)]
    exact Nat.zero_le _
  | @index _ _ ts rs0 os _ v hl hva hk ho =>
    have hlen : lenOf (M ⟨Φ, l⟩) = ts.length := by simp [lenOf, hl, hva]
    rw [hlen]
    unfold strict at ho
    by_cases hv : os.all Outcome.IsVal = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at ho
      obtain ⟨vs, hm, hf⟩ : ∃ vs, os.mapM Outcome.value? = some vs ∧ keyedOut c Φ true vs = some o := by
        cases hm : os.mapM Outcome.value? with
        | none => simp [hm] at ho
        | some vs => rw [hm] at ho; exact ⟨vs, rfl, by simpa using ho⟩
      have hrows : ∃ rows, c.prog.parseRows vs.length vs = some rows := by
        unfold keyedOut at hf
        cases hp : c.prog.parseRows vs.length vs with
        | none => rw [hp] at hf; simp at hf
        | some rows => exact ⟨rows, rfl⟩
      obtain ⟨rows, hp⟩ := hrows
      obtain ⟨hrl, -⟩ := keys_rows hk vs vs.length rows hm le_rfl hp
      have h1 := keyedOut_pairs (M := M) (rs := ⟨Φ, l⟩ :: rs0) (l := l) hf hp
      have h2 := conflictPairs_length rows
      rw [← hrl] at h2
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at ho
      have hpo : PassedOn M (⟨Φ, l⟩ :: rs0) o := by
        intro s hs
        obtain ⟨o', ho', hs'⟩ := needed_sources ho s hs
        obtain ⟨r, hr, x, hx, hsx⟩ := keys_passed hk o' ho' s hs'
        exact ⟨r, List.mem_cons_of_mem _ hr, x, hx, hsx⟩
      rw [pairsMade_index_zero hpo]
      exact Nat.zero_le _

end Lemma.Machine
