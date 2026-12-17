module
public import Proofs.Steps.KeyedSweep

/-! `group_marks` of `engine/src/core/eval/keyed.rs`: the members of a group whose keys conflict with the
key of another member are marked. With no range place every two members conflict, and all are
marked when there are two or more (`kd_mark_all_spec`); with one range place `p` the members are
swept kind by kind (`kd_group_kinds_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir

/-! ## Every member -/

/-- The loop that marks every member. -/
theorem kd_mark_all_spec (members : Slice Usize) (marked : Slice Bool)
    (hml : ∀ m ∈ members.val, m.val < marked.val.length) :
    eval.keyed.group_marks_loop0 members marked 0#usize ⦃ r =>
      KdSet marked.val r.val (fun x => x ∈ members.val.map (·.val)) ⦄ := by
  unfold eval.keyed.group_marks_loop0
  have hmax := members.property
  apply loop.spec_decr_nat
    (measure := fun (s : Slice Bool × Usize) => members.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ members.val.length ∧
      KdSet marked.val s.1.val (fun x => ∃ j < s.2.val, ∃ (hj : j < members.val.length),
        members.val[j].val = x))
  · rintro ⟨mk, i⟩ ⟨hi, hset⟩
    unfold eval.keyed.group_marks_loop0.body
    simp only at hi hset ⊢
    by_cases hlt : i < Slice.len members
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < members.val.length := by scalar_tac
      step as ⟨m, hm⟩
      have hmm : m.val < mk.val.length := by
        rw [hset.1, hm]; exact hml _ (List.getElem_mem hlt')
      step with Slice.update_spec mk m true hmm as ⟨mk1, hmk1⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hmk1, Slice.set_val_eq]
      refine kd_set_congr (kd_set_trans hset (kd_set_mark hmm)) (fun x => ?_)
      rw [hi3]
      constructor
      · rintro (⟨j, hj, hj', rfl⟩ | rfl)
        · exact ⟨j, by omega, hj', rfl⟩
        · exact ⟨i.val, by omega, hlt', by rw [hm]⟩
      · rintro ⟨j, hj, hj', rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact Or.inl ⟨j, hj, hj', rfl⟩
        · exact Or.inr (by rw [hm])
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : i.val = members.val.length := by scalar_tac
      refine kd_set_congr hset (fun x => ?_)
      constructor
      · rintro ⟨j, -, hj', rfl⟩
        exact List.mem_map_of_mem (List.getElem_mem hj')
      · intro hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
        exact ⟨j, by omega, hj, rfl⟩
  · exact ⟨by simp, kd_set_refl _ (fun x ⟨j, hj, _⟩ => by simp at hj)⟩

/-- In a list of at most one element, no two elements are distinct. -/
theorem kd_le_one_eq {l : List Nat} (h : l.length ≤ 1) {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) :
    a = b := by
  match l, h with
  | [], _ => simp at ha
  | [c], _ =>
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb]

/-- In a list of distinct elements, two or more, every element has another. -/
theorem kd_other_mem {l : List Nat} (hnd : l.Nodup) (h : 1 < l.length) {a : Nat} (ha : a ∈ l) :
    ∃ b ∈ l, b ≠ a := by
  match l, h with
  | c :: d :: rest, _ =>
    have hcd : c ≠ d := fun he => by
      subst he
      simp at hnd
    by_cases hc : c = a
    · subst hc
      exact ⟨d, by simp, fun he => hcd he.symm⟩
    · exact ⟨c, by simp, hc⟩

/-! ## The members kind by kind -/

theorem kd_scKind_lt (s : Sc) : scKind s < 4 := by cases s <;> simp [scKind]

/-- Parts that conflict start at scalars of one kind. -/
theorem kd_conflict_kind {x y : Value} {a b : Sc} (hx : kdStart (kdShapeOf x) = some a)
    (hy : kdStart (kdShapeOf y) = some b) (h : PartsConflict x y) : scKind a = scKind b := by
  obtain ⟨s, h1, h2⟩ := h
  have hk : ∀ {v : Value} {c : Sc}, kdStart (kdShapeOf v) = some c → Ir.partMatches v s →
      scKind c = scKind s := by
    intro v c hv hm
    rw [kd_partMatches_shape] at hm
    cases hs : kdShapeOf v with
    | never => rw [hs] at hv; cases hv
    | point t =>
      rw [hs] at hv hm
      simp only [kdStart, Option.some.injEq] at hv
      subst hv
      exact kd_scLE_kind (.inr hm)
    | span l h =>
      rw [hs] at hv hm
      simp only [kdStart, Option.some.injEq] at hv
      subst hv
      exact kd_scLE_kind hm.1
  rw [hk hx h1, hk hy h2]

theorem kd_of_kind_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : Slice Usize)
    (p kind : Usize) (hms : ∀ m ∈ members.val, KdRowAt rows rl p.val m.val) :
    eval.keyed.group_marks_loop1_loop0 heap rows vs members p kind (alloc.vec.Vec.new Usize)
      0#usize ⦃ r =>
        r.val = members.val.filter (fun m => scKind (kdSt rl p.val m.val) == kind.val) ⦄ := by
  unfold eval.keyed.group_marks_loop1_loop0
  have hmax := members.property
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec Usize × Usize) => members.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ members.val.length ∧
      s.1.val = (members.val.take s.2.val).filter
        (fun m => scKind (kdSt rl p.val m.val) == kind.val))
  · rintro ⟨ok, i⟩ ⟨hi, hok⟩
    unfold eval.keyed.group_marks_loop1_loop0.body
    simp only at hi hok ⊢
    by_cases hlt : i < Slice.len members
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < members.val.length := by scalar_tac
      obtain ⟨hm1, hm2, hm3⟩ := hms _ (List.getElem_mem hlt')
      have hsucc := kd_filter_take_succ (fun m => scKind (kdSt rl p.val m.val) == kind.val)
        members.val i.val hlt'
      step as ⟨m, hm⟩
      rw [hm]
      step as ⟨row, hrow⟩
      rw [hrow]
      step with kd_key_of_rep rows vs rl hrows members.val[i.val].val hm1 as ⟨s, hs⟩
      step with kd_part_rep hs p hm2 as ⟨c, hc⟩
      step with kd_kind_and_start_spec heap c _ nodes hc hm3 as ⟨kk, i4, wv, sc, hw, hsc, hst, hkk⟩
      rw [kd_start_st hm3, Option.some.injEq] at hst
      subst hst
      have hlen : ok.val.length ≤ i.val := by
        rw [hok]
        exact (List.length_filter_le _ _).trans (by simp)
      by_cases hke : kk = kind
      · simp only [hke, ↓reduceIte]
        have hb : (scKind (kdSt rl p.val members.val[i.val].val) == kind.val) = true := by
          rw [← hkk, hke]; simp
        step as ⟨ok1, hok1⟩
        step as ⟨i5, hi5⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hok1, hi5, hsucc, hb, hok]; simp
      · simp only [hke, ↓reduceIte]
        have hb : (scKind (kdSt rl p.val members.val[i.val].val) == kind.val) = false := by
          rw [← hkk]; simp only [beq_eq_false_iff_ne, ne_eq]
          exact fun h => hke (UScalar.eq_of_val_eq h)
        step as ⟨i5, hi5⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi5, hsucc, hb, hok]; simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = members.val.length := by scalar_tac
      rw [hok, this, List.take_length]
  · simp [alloc.vec.Vec.new]


/-- The members of kinds below `k` whose part conflicts with that of another member. -/
def kdBelow (rl : List (Instance × List Value)) (p : Nat) (ms : List Nat) (C : Nat → Nat → Prop)
    (k : Nat) (x : Nat) : Prop :=
  x ∈ ms ∧ scKind (kdSt rl p x) < k ∧ ∃ j ∈ ms, j ≠ x ∧ C x j

/-- The loop over the kinds of parts at the range place `p`. -/
theorem kd_group_kinds_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : Slice Usize)
    (p : Usize) (C : Nat → Nat → Prop)
    (hms : ∀ m ∈ members.val, KdRowAt rows rl p.val m.val)
    (hnd : (members.val.map (·.val)).Nodup)
    (hconf : ∀ m ∈ members.val.map (·.val), ∀ m' ∈ members.val.map (·.val), m ≠ m' →
      (C m m' ↔ PartsConflict (kdPart rl p.val m) (kdPart rl p.val m')))
    (marked : Slice Bool) (hml : marked.val.length = rows.val.length) :
    eval.keyed.group_marks_loop1 heap rows vs members marked p 0#usize ⦃ r =>
      KdSet marked.val r.val (fun x => x ∈ members.val.map (·.val) ∧
        ∃ j ∈ members.val.map (·.val), j ≠ x ∧ C x j) ⦄ := by
  set ms := members.val.map (·.val) with hmsd
  have hmsRow : ∀ m ∈ ms, ∃ u ∈ members.val, u.val = m := fun m hm => List.mem_map.mp hm
  have hshape : ∀ m ∈ ms, kdShapeOf (kdPart rl p.val m) ≠ .never := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := hmsRow m hm
    exact (hms u hu).2.2
  unfold eval.keyed.group_marks_loop1
  apply loop.spec_decr_nat
    (measure := fun (s : Slice Bool × Usize) => 4 - s.2.val)
    (inv := fun s => s.2.val ≤ 4 ∧ KdSet marked.val s.1.val (kdBelow rl p.val ms C s.2.val))
  · rintro ⟨mk, kind⟩ ⟨hk, hI⟩
    unfold eval.keyed.group_marks_loop1.body
    simp only at hk hI ⊢
    by_cases hlt : kind < 4#usize
    · simp only [hlt, ↓reduceIte]
      have hlt' : kind.val < 4 := by scalar_tac
      step with kd_of_kind_spec heap rows vs rl hrows members p kind hms as ⟨ok, hok⟩
      have hd : (alloc.vec.Vec.deref ok).val = ok.val := by simp [alloc.vec.Vec.deref]
      have hokm : ∀ m ∈ (alloc.vec.Vec.deref ok).val, m ∈ members.val ∧
          scKind (kdSt rl p.val m.val) = kind.val := by
        intro m hm
        rw [hd, hok, List.mem_filter] at hm
        exact ⟨hm.1, by simpa using hm.2⟩
      have hokms : ∀ m, m ∈ (alloc.vec.Vec.deref ok).val.map (·.val) ↔ m ∈ ms ∧
          scKind (kdSt rl p.val m) = kind.val := by
        intro m
        constructor
        · intro hm
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
          exact ⟨List.mem_map_of_mem (hokm u hu).1, (hokm u hu).2⟩
        · rintro ⟨hm, hk⟩
          obtain ⟨u, hu, rfl⟩ := hmsRow m hm
          refine List.mem_map_of_mem ?_
          rw [hd, hok, List.mem_filter]
          exact ⟨hu, by simpa using hk⟩
      step with kd_sweep_group_spec heap rows vs rl hrows (alloc.vec.Vec.deref ok) p kind.val
        (fun m hm => hms m (hokm m hm).1) (fun m hm => (hokm m hm).2)
        (by
          rw [hd, hok]
          exact (List.filter_sublist.map _).nodup hnd)
        mk (by rw [hI.1, hml]) as ⟨mk1, hmk1⟩
      step as ⟨kind1, hkind1⟩
      refine ⟨by omega, ?_, by omega⟩
      refine kd_set_congr (kd_set_trans hI hmk1) (fun x => ?_)
      rw [hkind1]
      unfold kdBelow
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, j, hj, hne, hc⟩)
        · exact ⟨h1, by omega, h3⟩
        · have hx := (hokms x).mp h1
          have hj' := (hokms j).mp hj
          exact ⟨hx.1, by omega, j, hj'.1, hne, (hconf x hx.1 j hj'.1 (Ne.symm hne)).mpr hc⟩
      · rintro ⟨h1, h2, j, hj, hne, hc⟩
        by_cases hlk : scKind (kdSt rl p.val x) < kind.val
        · exact Or.inl ⟨h1, hlk, j, hj, hne, hc⟩
        · right
          have hkx : scKind (kdSt rl p.val x) = kind.val := by omega
          have hpc := (hconf x h1 j hj (Ne.symm hne)).mp hc
          have hkj := kd_conflict_kind (kd_start_st (hshape x h1)) (kd_start_st (hshape j hj)) hpc
          exact ⟨(hokms x).mpr ⟨h1, hkx⟩, j, (hokms j).mpr ⟨hj, by omega⟩, hne, hpc⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have h4 : kind.val = 4 := by scalar_tac
      refine kd_set_congr hI (fun x => ?_)
      rw [h4]
      unfold kdBelow
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, kd_scKind_lt _, h3⟩
  · refine ⟨by simp, kd_set_refl _ (fun x h => ?_)⟩
    unfold kdBelow at h
    simp at h

/-- `group_marks`: the members of a group whose keys conflict with the key of another member are
marked. With no range place every two members conflict; with the one range place `p` two members
conflict exactly when their parts at `p` do. -/
theorem kd_group_marks_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members ranges : Slice Usize)
    (C : Nat → Nat → Prop)
    (hr1 : ranges.val.length ≤ 1)
    (hnone : ranges.val = [] →
      ∀ m ∈ members.val.map (·.val), ∀ m' ∈ members.val.map (·.val), m ≠ m' → C m m')
    (hone : ∀ p, ranges.val = [p] → (∀ m ∈ members.val, KdRowAt rows rl p.val m.val) ∧
      ∀ m ∈ members.val.map (·.val), ∀ m' ∈ members.val.map (·.val), m ≠ m' →
        (C m m' ↔ PartsConflict (kdPart rl p.val m) (kdPart rl p.val m')))
    (hnd : (members.val.map (·.val)).Nodup)
    (hmlt : ∀ m ∈ members.val.map (·.val), m < rows.val.length)
    (marked : Slice Bool) (hml : marked.val.length = rows.val.length) :
    eval.keyed.group_marks heap rows vs members ranges marked ⦃ r =>
      KdSet marked.val r.val (fun x => x ∈ members.val.map (·.val) ∧
        ∃ j ∈ members.val.map (·.val), j ≠ x ∧ C x j) ⦄ := by
  unfold eval.keyed.group_marks
  step as ⟨b, hb⟩
  by_cases hbe : b = true
  · have h0 : ranges.val = [] := by
      have := hb ▸ hbe; simpa using this
    simp only [hbe, Bool.true_or, massert, ↓reduceIte, bind_ok]
    by_cases hlen : Slice.len members > 1#usize
    · simp only [hlen, ↓reduceIte]
      have hlen' : 1 < (members.val.map (·.val)).length := by simp; scalar_tac
      apply spec_mono (kd_mark_all_spec members marked (fun m hm => by
        rw [hml]; exact hmlt _ (List.mem_map_of_mem hm)))
      intro r hr
      refine kd_set_congr hr (fun x => ⟨fun hx => ?_, fun hx => hx.1⟩)
      obtain ⟨j, hj, hne⟩ := kd_other_mem hnd hlen' hx
      exact ⟨hx, j, hj, hne, hnone h0 x hx j hj (Ne.symm hne)⟩
    · simp only [hlen, ↓reduceIte, spec_ok]
      have hlen' : (members.val.map (·.val)).length ≤ 1 := by simp; scalar_tac
      exact kd_set_refl _ (fun x ⟨hx, j, hj, hne, _⟩ => hne (kd_le_one_eq hlen' hj hx))
  · have h1 : ranges.val.length = 1 := by
      have : ranges.val.length ≠ 0 := fun h => hbe (by rw [hb]; simpa using h)
      omega
    have hl1 : Slice.len ranges = 1#usize := by
      apply UScalar.eq_of_val_eq; simp [h1]
    simp only [hbe, Bool.false_or, hl1, decide_true, massert, ↓reduceIte, bind_ok,
      Bool.false_eq_true]
    step as ⟨p, hp⟩
    have hr : ranges.val = [p] := by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
      have h2 : ranges.val[0]? = some x := by rw [hx]; rfl
      rw [List.getElem?_eq_getElem (by omega), ← hp] at h2
      rw [hx, Option.some.inj h2]
    obtain ⟨hms, hconf⟩ := hone p hr
    exact kd_group_kinds_spec heap rows vs rl hrows members p C hms hnd hconf marked hml

end Lemma.Proofs
