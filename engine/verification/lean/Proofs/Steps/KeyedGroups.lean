module
public import Proofs.MultiRangeGroup

/-! A group of two or more exact keys conflicts throughout. A single range
uses a sorted sweep. Composite ranges use the first span to stop the sweep
when later candidates can no longer intersect. Every remaining coordinate
must also intersect before either member is marked. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir Ir.Execution Lemma.Link.Merge

variable {M : Type} {c : SortHost M} {prior : List Event} {state : M} {limit : Nat}

/-! ## Every member -/

/-- The loop that marks every member. -/
theorem kd_mark_all_spec (members : Slice Usize) (marked : Slice Bool)
    (hml : ∀ m ∈ members.val, m.val < marked.val.length) :
    eval.keyed.try_group_marks_loop0 members marked 0#usize ⦃ r =>
      KdSet marked.val r.val (fun x => x ∈ members.val.map (·.val)) ⦄ := by
  unfold eval.keyed.try_group_marks_loop0
  have hmax := members.property
  apply loop.spec_decr_nat
    (measure := fun (s : Slice Bool × Usize) => members.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ members.val.length ∧
      KdSet marked.val s.1.val (fun x => ∃ j < s.2.val, ∃ (hj : j < members.val.length),
        members.val[j].val = x))
  · rintro ⟨mk, i⟩ ⟨hi, hset⟩
    unfold eval.keyed.try_group_marks_loop0.body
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

theorem kd_of_kind_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : Slice Usize)
    (p kind : Usize) (hms : ∀ m ∈ members.val, KdRowAt rows rl p.val m.val) :
    eval.keyed.try_group_marks_loop1_loop0 heap rows vs members p kind (alloc.vec.Vec.new Usize)
      0#usize ⦃ r =>
        r.val = members.val.filter (fun m => scKind (kdSt rl p.val m.val) == kind.val) ⦄ := by
  unfold eval.keyed.try_group_marks_loop1_loop0
  have hmax := members.property
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec Usize × Usize) => members.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ members.val.length ∧
      s.1.val = (members.val.take s.2.val).filter
        (fun m => scKind (kdSt rl p.val m.val) == kind.val))
  · rintro ⟨ok, i⟩ ⟨hi, hok⟩
    unfold eval.keyed.try_group_marks_loop1_loop0.body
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
    (ranges : Slice Usize) (p : Usize) (ps : List Usize) (shape : ranges.val = p :: ps)
    (C : Nat → Nat → Prop)
    (all : ∀ q ∈ ranges.val, ∀ m ∈ members.val, KdRowAt rows rl q.val m.val)
    (hnd : (members.val.map (·.val)).Nodup)
    (hconf : ∀ m ∈ members.val.map (·.val), ∀ m' ∈ members.val.map (·.val), m ≠ m' →
      (C m m' ↔ KdIntervals rl ranges.val m m'))
    (marked : Slice Bool) (hml : marked.val.length = rows.val.length)
    (small : members.val.length ≤ limit) (live : c.Live limit prior state) :
    eval.keyed.try_group_marks_loop1 c.limbs c.slots heap rows vs members ranges marked state p 0#usize
      ⦃ result => c.Marked limit prior (fun r => KdSet marked.val r.val (fun x => x ∈ members.val.map (·.val) ∧
        ∃ j ∈ members.val.map (·.val), j ≠ x ∧ C x j)) result ⦄ := by
  have hp : p ∈ ranges.val := by simp [shape]
  have hms := all p hp
  set ms := members.val.map (·.val) with hmsd
  have hmsRow : ∀ m ∈ ms, ∃ u ∈ members.val, u.val = m := fun m hm => List.mem_map.mp hm
  have hshape : ∀ m ∈ ms, kdShapeOf (kdPart rl p.val m) ≠ .never := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := hmsRow m hm
    exact (hms u hu).2.2
  unfold eval.keyed.try_group_marks_loop1
  apply loop.spec_decr_nat
    (measure := fun (s : Slice Bool × M × Usize) => 4 - s.2.2.val)
    (inv := fun s => c.Live limit prior s.2.1 ∧ s.2.2.val ≤ 4 ∧
      KdSet marked.val s.1.val (kdBelow rl p.val ms C s.2.2.val))
  · rintro ⟨mk, s, kind⟩ ⟨current, hk, hI⟩
    unfold eval.keyed.try_group_marks_loop1.body
    simp only at hk hI ⊢
    by_cases hlt : kind < 4#usize
    · simp only [hlt, ↓reduceIte]
      have hlt' : kind.val < 4 := by scalar_tac
      obtain ⟨⟨r,t⟩,reserve,granted⟩ := spec_imp_exists (SortHost.fresh current members.len
        (by simpa [Slice.len_val] using small))
      simp only [reserve,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases r with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,SortHost.Marked,SortHost.Post] using granted
      | Ok v =>
      obtain ⟨ready,rfl⟩ := granted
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
      have size : (alloc.vec.Vec.deref ok).val.length ≤ limit := by
        rw [hd,hok]
        exact (List.length_filter_le _ _).trans small
      have sorted : (ok.deref.val.map (·.val)).Nodup := by
        rw [hd,hok]
        exact (List.filter_sublist.map _).nodup hnd
      have choose :
          (if Slice.len ranges = 1#usize then
            eval.keyed.sweep_group c.limbs c.slots heap rows vs ok.deref p mk t
          else eval.keyed.sweep_composite c.limbs c.slots heap rows vs ok.deref ranges mk t)
          ⦃ r => c.Marked limit prior (fun dst => KdSet mk.val dst.val (fun x =>
            x ∈ ok.deref.val.map (·.val) ∧ ∃ j ∈ ok.deref.val.map (·.val), j ≠ x ∧
              KdIntervals rl ranges.val x j)) r ⦄ := by
        split
        · rename_i one
          have nil : ps = [] := by
            have len := congrArg UScalar.val one
            simpa [Slice.len_val,shape] using len
          subst ps
          simpa [shape,KdIntervals] using (kd_sweep_group_spec heap rows vs rl hrows ok.deref p kind.val
            (fun m hm => hms m (hokm m hm).1) (fun m hm => (hokm m hm).2)
            sorted mk (by rw [hI.1,hml]) size ready)
        · exact kd_sweep_composite heap rows vs rl hrows ok.deref ranges p ps shape kind.val
            (fun q hq m hm => all q hq m (hokm m hm).1) (fun m hm => (hokm m hm).2)
            sorted mk (by rw [hI.1,hml]) size ready
      obtain ⟨⟨r,mk1,u⟩,sweep,post⟩ := spec_imp_exists choose
      split_ifs at sweep ⊢ <;> simp only [sweep,uncurry,bind_ok]
      all_goals
        cases r with
        | Err reason =>
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,SortHost.Marked] using post
        | Ok accepted =>
        obtain ⟨there,hmk1⟩ := post
        step as ⟨kind1, hkind1⟩
        refine ⟨there,by omega, ?_, by omega⟩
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
            have hkj := kd_conflict_kind (kd_start_st (hshape x h1)) (kd_start_st (hshape j hj)) (hpc p hp)
            exact ⟨(hokms x).mpr ⟨h1, hkx⟩, j, (hokms j).mpr ⟨hj, by omega⟩, hne, hpc⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨current,?_⟩
      have h4 : kind.val = 4 := by scalar_tac
      refine kd_set_congr hI (fun x => ?_)
      rw [h4]
      unfold kdBelow
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, kd_scKind_lt _, h3⟩
  · refine ⟨live,by simp, kd_set_refl _ (fun x h => ?_)⟩
    unfold kdBelow at h
    simp at h

/-- A group member is marked exactly when it conflicts with another member. -/
theorem kd_group_marks_checked (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members ranges : Slice Usize)
    (C : Nat → Nat → Prop)
    (all : ∀ q ∈ ranges.val, ∀ m ∈ members.val, KdRowAt rows rl q.val m.val)
    (hnone : ranges.val = [] →
      ∀ m ∈ members.val.map (·.val), ∀ m' ∈ members.val.map (·.val), m ≠ m' → C m m')
    (hconf :
      ∀ m ∈ members.val.map (·.val), ∀ m' ∈ members.val.map (·.val), m ≠ m' →
        (C m m' ↔ KdIntervals rl ranges.val m m'))
    (hnd : (members.val.map (·.val)).Nodup)
    (hmlt : ∀ m ∈ members.val.map (·.val), m < rows.val.length)
    (marked : Slice Bool) (hml : marked.val.length = rows.val.length)
    (small : members.val.length ≤ limit) (live : c.Live limit prior state) :
    eval.keyed.try_group_marks c.limbs c.slots heap rows vs members ranges marked state
      ⦃ result => c.Marked limit prior (fun r => KdSet marked.val r.val (fun x => x ∈ members.val.map (·.val) ∧
        ∃ j ∈ members.val.map (·.val), j ≠ x ∧ C x j)) result ⦄ := by
  unfold eval.keyed.try_group_marks
  step as ⟨b, hb⟩
  by_cases hbe : b = true
  · have h0 : ranges.val = [] := by
      have := hb ▸ hbe; simpa using this
    simp only [hbe, ↓reduceIte]
    by_cases hlen : Slice.len members > 1#usize
    · simp only [hlen, ↓reduceIte]
      have hlen' : 1 < (members.val.map (·.val)).length := by simp; scalar_tac
      step with kd_mark_all_spec members marked (fun m hm => by
        rw [hml]; exact hmlt _ (List.mem_map_of_mem hm)) as ⟨r, hr⟩
      refine ⟨live,?_⟩
      refine kd_set_congr hr (fun x => ⟨fun hx => ?_, fun hx => hx.1⟩)
      obtain ⟨j, hj, hne⟩ := kd_other_mem hnd hlen' hx
      exact ⟨hx, j, hj, hne, hnone h0 x hx j hj (Ne.symm hne)⟩
    · simp only [hlen, ↓reduceIte, spec_ok]
      have hlen' : (members.val.map (·.val)).length ≤ 1 := by simp; scalar_tac
      refine ⟨live,?_⟩
      exact kd_set_refl _ (fun x ⟨hx, j, hj, hne, _⟩ => hne (kd_le_one_eq hlen' hj hx))
  · have ne : ranges.val ≠ [] := by simpa [hb] using hbe
    obtain ⟨p,ps,shape⟩ := List.exists_cons_of_ne_nil ne
    have pos : 0 < ranges.val.length := by simp [shape]
    rw [ite_eq_right hbe]
    step as ⟨q,hq⟩
    rw [show q = p by simp [hq,shape]]
    exact kd_group_kinds_spec heap rows vs rl hrows members ranges p ps shape C all hnd hconf marked hml small live

end Lemma.Proofs
