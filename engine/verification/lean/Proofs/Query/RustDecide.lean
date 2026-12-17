module
public import Proofs.Query.RustRep
public import Proofs.Steps.KeyedOrders
public import Proofs.QueryAbsStepKeys

/-! The decisions of `engine/src/core/eval/query/decide.rs`: every
public function returns `ok` and is the Lean function of the same name in
`Specification/Ir/QueryAbs.lean`, exactly, on Rust reps that stand for the Lean reps (`RepRep`) and
heap ids of values (`ValueRep`). `may_not`, `may_bool`, `may_violation` are `ARep.mayNot`,
`ARep.mayBool`, `ARep.mayViolation`; the vectors that `junction_completes` and `find_completes`
build from the end hold `junctionCompletes` and `findCompletes` of each suffix; `junction_reads`,
`find_reads`, `found_at` are `junctionReads`, `findReads`, `foundAt`; `free_candidate`,
`place_matches`, `lookup_row` are `freeCandidate`, `placeMatches`, `lookupRow`. `find_reads` and
`found_at` panic exactly when the conditions and the elements differ in number. The only room
premise is that of the vectors of `junction_completes` and `find_completes`: a list of reps shorter
than `Usize.max`, so that its length plus one is a `Usize`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryDecide

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-! ## Lists by index -/

theorem f2_get {α β : Type} {R : α → β → Prop} {l : List α} {u : List β} (h : List.Forall₂ R l u)
    {n : Nat} {a : α} (ha : l[n]? = some a) : ∃ b, u[n]? = some b ∧ R a b := by
  have hl := h.length_eq
  have hn : n < l.length := (List.getElem?_eq_some_iff.mp ha).1
  refine ⟨u[n]'(by omega), List.getElem?_eq_getElem _, ?_⟩
  exact AbsStep.idx_of_f2 h n a _ ha (List.getElem?_eq_getElem _)

theorem drop_cons_at {α : Type} {l : List α} {n : Nat} {a : α} (h : l[n]? = some a) :
    l.drop n = a :: l.drop (n + 1) := by
  have hn : n < l.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.drop_eq_getElem_cons hn]
  simp [List.getElem?_eq_getElem hn] at h
  rw [h]

theorem push_ok' {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w, hw, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v x h)
  exact ⟨w, hw, hv⟩

/-! ## One rep -/

/-- `may_bool` is `ARep.mayBool`. -/
theorem may_bool_spec {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a)
    (b : Bool) : eval.query.decide.may_bool heap b r ⦃ x => x = a.mayBool b ⦄ := by
  cases r <;> cases a <;> simp only [RepRep] at h
  · simp [eval.query.decide.may_bool, ARep.mayBool]
  · rename_i v x
    unfold eval.query.decide.may_bool
    dsimp only
    cases h with
    | bool hc =>
      rename_i y
      rw [kd_index_cell _ _ hc]
      cases y <;> cases b <;> simp [ARep.mayBool]
    | num hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | amt hc _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | radical hc _ _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | pair hc _ _ _ _ _ _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | text hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | range hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | list hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | inst hc _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | keyed hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
  · simp [eval.query.decide.may_bool, ARep.mayBool]

/-- `may_not` is `ARep.mayNot`. -/
theorem may_not_spec {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a)
    (b : Bool) : eval.query.decide.may_not heap b r ⦃ x => x = a.mayNot b ⦄ := by
  cases r <;> cases a <;> simp only [RepRep] at h
  · simp [eval.query.decide.may_not, ARep.mayNot]
  · rename_i v x
    unfold eval.query.decide.may_not
    dsimp only
    cases h with
    | bool hc =>
      rename_i y
      rw [kd_index_cell _ _ hc]
      cases y <;> cases b <;> simp [ARep.mayNot, eval.query.decide.b_is]
    | num hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | amt hc _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | radical hc _ _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | pair hc _ _ _ _ _ _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | text hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | range hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | list hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | inst hc _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | keyed hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
  · rename_i f p g q
    obtain ⟨rfl, hp⟩ := h
    unfold eval.query.decide.may_not
    cases f
    · obtain ⟨e, he, hev⟩ := spec_imp_exists (QueryTable.parts_is_empty_spec hp)
      simp only [Bool.false_eq_true, ↓reduceIte, he, bind_ok, spec_ok, ARep.mayNot,
        Bool.false_or, hev]
      cases q.isEmpty <;> simp
    · simp [ARep.mayNot]

/-- `may_violation` is `ARep.mayViolation`. -/
theorem may_violation_spec {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a) :
    eval.query.decide.may_violation r ⦃ x => x = a.mayViolation ⦄ := by
  cases r <;> cases a <;> simp only [RepRep] at h
  · simp [eval.query.decide.may_violation, ARep.mayViolation]
  · simp [eval.query.decide.may_violation, ARep.mayViolation]
  · obtain ⟨rfl, -⟩ := h
    simp [eval.query.decide.may_violation, ARep.mayViolation]

/-! ## Junctions -/

/-- The loop of `junction_completes`: from the end down to `i`, the vector holds whether the
junction over each suffix may complete. -/
theorem junction_completes_loop_spec (absorbing : Bool) (reps : Slice eval.query.table.Rep)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (c : alloc.vec.Vec Bool) (i : Usize) (hi : i.val ≤ ar.length)
    (hc : c.val.length = ar.length + 1)
    (hcv : ∀ j, i.val ≤ j → j ≤ ar.length →
      c.val[j]? = some (junctionCompletes absorbing (ar.drop j))) :
    eval.query.decide.junction_completes_loop heap absorbing reps c i ⦃ r =>
      r.val.length = ar.length + 1 ∧
      ∀ j, j ≤ ar.length → r.val[j]? = some (junctionCompletes absorbing (ar.drop j)) ⦄ := by
  have hlen := hr.length_eq
  unfold eval.query.decide.junction_completes_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Bool × Usize => q.2.val)
    (inv := fun q => q.2.val ≤ ar.length ∧ q.1.val.length = ar.length + 1 ∧
      ∀ j, q.2.val ≤ j → j ≤ ar.length →
        q.1.val[j]? = some (junctionCompletes absorbing (ar.drop j)))
  · rintro ⟨c, i⟩ ⟨hi, hcl, hcv⟩
    dsimp only at hi hcl hcv ⊢
    unfold eval.query.decide.junction_completes_loop.body
    by_cases h0 : i > 0#usize
    · simp only [h0, ↓reduceIte]
      have h0' : 0 < i.val := by scalar_tac
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi1, bind_ok]
      have hi1' : i1.val = i.val - 1 := by simpa using hi1v
      have hlt : i1.val < reps.val.length := by omega
      obtain ⟨a, ha, hra⟩ := f2_get hr (List.getElem?_eq_getElem hlt)
      rw [slice_index_ok (List.getElem?_eq_getElem hlt), bind_ok]
      have hd : ar.drop i1.val = a :: ar.drop (i1.val + 1) := drop_cons_at ha
      have hnext : c.val[i1.val + 1]? =
          some (junctionCompletes absorbing (ar.drop (i1.val + 1))) :=
        hcv _ (by omega) (by omega)
      refine spec_bind (Pₘ := fun v => v = a.mayBool absorbing) (may_bool_spec hra absorbing) ?_
      rintro b rfl
      refine spec_bind (Pₘ := fun v => v = junctionCompletes absorbing (ar.drop i1.val)) ?_ ?_
      · rw [hd]
        simp only [junctionCompletes]
        cases hb : a.mayBool absorbing
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          refine spec_bind (Pₘ := fun v => v = a.mayNot absorbing) (may_not_spec hra absorbing) ?_
          rintro n rfl
          cases hn : a.mayNot absorbing
          · simp
          · simp only [↓reduceIte, Bool.true_and]
            obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i1) (y := 1#usize) (by simp; scalar_tac)
            have hi2' : i2.val = i1.val + 1 := by simpa using hi2v
            rw [hi2, bind_ok, vec_index_ok (u := i2) (by rw [hi2']; exact hnext), spec_ok]
        · simp
      · rintro v rfl
        have hci : c.val[i1.val]? = some (c.val[i1.val]'(by omega)) := List.getElem?_eq_getElem _
        rw [vec_index_mut_ok hci, bind_ok]
        apply (spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega, by simp [alloc.vec.Vec.set_val_eq, hcl], fun j hj hjl => ?_⟩, by omega⟩
        simp only [alloc.vec.Vec.set_val_eq]
        by_cases hji : j = i1.val
        · subst hji
          rw [List.getElem?_set_self (by omega)]
        · rw [List.getElem?_set_ne (by omega)]
          exact hcv j (by omega) hjl
    · simp only [h0, ↓reduceIte, spec_ok]
      have hi0 : i.val = 0 := by scalar_tac
      exact ⟨hcl, fun j hj => hcv j (by omega) hj⟩
  · exact ⟨hi, hc, hcv⟩

/-- `junction_completes`: for each position from `0` to the end, whether a junction over the
conditions from there may complete (`junctionCompletes` of the suffix). -/
theorem junction_completes_spec (absorbing : Bool) (reps : Slice eval.query.table.Rep)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (hroom : ar.length < Usize.max) :
    eval.query.decide.junction_completes heap absorbing reps ⦃ r =>
      r.val.length = ar.length + 1 ∧
      ∀ j, j ≤ ar.length → r.val[j]? = some (junctionCompletes absorbing (ar.drop j)) ⦄ := by
  have hlen := hr.length_eq
  unfold eval.query.decide.junction_completes
  dsimp only
  obtain ⟨n1, hn1, hn1v⟩ := usize_add_ok (x := Slice.len reps) (y := 1#usize)
    (by simp; omega)
  rw [hn1, bind_ok]
  obtain ⟨c, hc, hcv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneBool true n1 (by rfl))
  rw [hc, bind_ok]
  have hn1' : n1.val = ar.length + 1 := by simp at hn1v; omega
  refine junction_completes_loop_spec absorbing reps hr c _ (by simp; omega)
    (by rw [hcv]; simp [hn1']) ?_
  intro j hj hjl
  have hj' : j = ar.length := by simp at hj; omega
  subst hj'
  rw [hcv]
  simp [hn1', junctionCompletes]

/-- The loop of `junction_reads`: while `go`, the reads so far and those of the junction over the
rest are those of the whole; when not, the reads so far are. -/
theorem junction_reads_loop_spec (absorbing : Bool) (reps : Slice eval.query.table.Rep)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (c : alloc.vec.Vec Bool)
    (hcv : ∀ j, j ≤ ar.length → c.val[j]? = some (junctionCompletes absorbing (ar.drop j)))
    (n : Usize) (go : Bool) (hn : n.val ≤ ar.length)
    (hgo : go = true → n.val + junctionReads absorbing (ar.drop n.val) = junctionReads absorbing ar)
    (hstop : go = false → n.val = junctionReads absorbing ar) :
    eval.query.decide.junction_reads_loop heap absorbing reps c n go ⦃ r =>
      r.val = junctionReads absorbing ar ⦄ := by
  have hlen := hr.length_eq
  unfold eval.query.decide.junction_reads_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Bool => ar.length - q.1.val + (if q.2 then 1 else 0))
    (inv := fun q => q.1.val ≤ ar.length ∧
      (q.2 = true → q.1.val + junctionReads absorbing (ar.drop q.1.val) =
        junctionReads absorbing ar) ∧
      (q.2 = false → q.1.val = junctionReads absorbing ar))
  · rintro ⟨n, go⟩ ⟨hn, hgo, hstop⟩
    dsimp only at hn hgo hstop ⊢
    unfold eval.query.decide.junction_reads_loop.body
    cases go
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact hstop rfl
    · simp only [↓reduceIte]
      have hgo := hgo rfl
      by_cases hlt : n < Slice.len reps
      · simp only [hlt, ↓reduceIte]
        have hlt' : n.val < ar.length := by scalar_tac
        obtain ⟨a, ha, hra⟩ := f2_get hr (List.getElem?_eq_getElem (by omega : n.val < reps.val.length))
        have hd : ar.drop n.val = a :: ar.drop (n.val + 1) := drop_cons_at ha
        have hjr : junctionReads absorbing (ar.drop n.val) =
            if junctionCompletes absorbing (ar.drop n.val) then
              1 + (if a.mayNot absorbing then junctionReads absorbing (ar.drop (n.val + 1)) else 0)
            else 0 := by
          rw [hd]; rfl
        rw [vec_index_ok (hcv n.val (by omega)), bind_ok]
        cases hb : junctionCompletes absorbing (ar.drop n.val)
        · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          rw [hjr, hb] at hgo
          refine ⟨⟨hn, fun h => (by cases h), fun _ => (by simpa using hgo)⟩, by simp⟩
        · simp only [↓reduceIte]
          rw [slice_index_ok (List.getElem?_eq_getElem (by omega : n.val < reps.val.length)), bind_ok]
          obtain ⟨g, hg, hgv⟩ := spec_imp_exists (may_not_spec hra absorbing)
          rw [hg, bind_ok]
          obtain ⟨n1, hn1, hn1v⟩ := usize_add_ok (x := n) (y := 1#usize) (by simp; scalar_tac)
          have hn1' : n1.val = n.val + 1 := by simpa using hn1v
          rw [hn1, bind_ok, spec_ok]
          rw [hjr, hb] at hgo
          simp only [↓reduceIte] at hgo
          subst hgv
          cases hm : a.mayNot absorbing
          · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hgo
            refine ⟨⟨(by dsimp only; omega), fun h => (by simp at h), fun _ => (by dsimp only; omega)⟩,
              (by dsimp only; simp; omega)⟩
          · simp only [hm, ↓reduceIte] at hgo
            refine ⟨⟨(by dsimp only; omega), fun _ => (by dsimp only; rw [hn1']; omega),
              fun h => (by simp at h)⟩, (by dsimp only; simp; omega)⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hn' : n.val = ar.length := by scalar_tac
        rw [hn', List.drop_length] at hgo
        rw [hn']
        simpa [junctionReads] using hgo
  · exact ⟨hn, hgo, hstop⟩

/-- **`junction_reads`** is `junctionReads`: how many conditions of `any` (absorbing `true`) or
`all` (absorbing `false`) may be read. -/
theorem junction_reads_spec (absorbing : Bool) (reps : Slice eval.query.table.Rep)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (hroom : ar.length < Usize.max) :
    eval.query.decide.junction_reads heap absorbing reps ⦃ r =>
      r.val = junctionReads absorbing ar ⦄ := by
  unfold eval.query.decide.junction_reads
  refine spec_bind (junction_completes_spec absorbing reps hr hroom) ?_
  rintro c ⟨-, hcv⟩
  exact junction_reads_loop_spec absorbing reps hr c hcv 0#usize true (by simp) (by simp)
    (by simp)

/-! ## `find` -/

/-- `check_forced` returns when the conditions and the elements are as many. -/
theorem check_forced_ok (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    (h : reps.val.length = forced.val.length) :
    eval.query.decide.check_forced reps forced = ok () := by
  have e : Slice.len reps = Slice.len forced := usize_ext (by simp [h])
  simp [eval.query.decide.check_forced, e, massert]

/-- `check_forced` panics when they are not. -/
theorem check_forced_fail (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    (h : reps.val.length ≠ forced.val.length) :
    eval.query.decide.check_forced reps forced = fail .assertionFailure := by
  have e : Slice.len reps ≠ Slice.len forced := fun e => h (by
    have := congrArg (·.val) e; simpa using this)
  simp [eval.query.decide.check_forced, e, massert]

/-- The loop of `find_completes`: from the end down to `i`, the vector holds whether a `find`
over each suffix may complete. -/
theorem find_completes_loop_spec (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (hf : forced.val.length = ar.length)
    (c : alloc.vec.Vec Bool) (i : Usize) (hi : i.val ≤ ar.length)
    (hc : c.val.length = ar.length + 1)
    (hcv : ∀ j, i.val ≤ j → j ≤ ar.length →
      c.val[j]? = some (findCompletes (ar.drop j) (forced.val.drop j))) :
    eval.query.decide.find_completes_loop heap reps forced c i ⦃ r =>
      r.val.length = ar.length + 1 ∧
      ∀ j, j ≤ ar.length → r.val[j]? = some (findCompletes (ar.drop j) (forced.val.drop j)) ⦄ := by
  have hlen := hr.length_eq
  unfold eval.query.decide.find_completes_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Bool × Usize => q.2.val)
    (inv := fun q => q.2.val ≤ ar.length ∧ q.1.val.length = ar.length + 1 ∧
      ∀ j, q.2.val ≤ j → j ≤ ar.length →
        q.1.val[j]? = some (findCompletes (ar.drop j) (forced.val.drop j)))
  · rintro ⟨c, i⟩ ⟨hi, hcl, hcv⟩
    dsimp only at hi hcl hcv ⊢
    unfold eval.query.decide.find_completes_loop.body
    by_cases h0 : i > 0#usize
    · simp only [h0, ↓reduceIte]
      have h0' : 0 < i.val := by scalar_tac
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi1, bind_ok]
      have hi1' : i1.val = i.val - 1 := by simpa using hi1v
      have hlt : i1.val < reps.val.length := by omega
      obtain ⟨a, ha, hra⟩ := f2_get hr (List.getElem?_eq_getElem hlt)
      rw [slice_index_ok (List.getElem?_eq_getElem hlt), bind_ok]
      have hflt : i1.val < forced.val.length := by omega
      have hd : ar.drop i1.val = a :: ar.drop (i1.val + 1) := drop_cons_at ha
      have hfd : forced.val.drop i1.val = forced.val[i1.val] :: forced.val.drop (i1.val + 1) :=
        drop_cons_at (List.getElem?_eq_getElem hflt)
      have hnext : c.val[i1.val + 1]? =
          some (findCompletes (ar.drop (i1.val + 1)) (forced.val.drop (i1.val + 1))) :=
        hcv _ (by omega) (by omega)
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i1) (y := 1#usize) (by simp; scalar_tac)
      have hi2' : i2.val = i1.val + 1 := by simpa using hi2v
      have hnext' : c.val[i2.val]? =
          some (findCompletes (ar.drop (i1.val + 1)) (forced.val.drop (i1.val + 1))) := by
        rw [hi2']; exact hnext
      obtain ⟨bt, hbt, hbtv⟩ := spec_imp_exists (may_bool_spec hra true)
      obtain ⟨bf, hbf, hbfv⟩ := spec_imp_exists (may_bool_spec hra false)
      obtain ⟨bv, hbv, hbvv⟩ := spec_imp_exists (may_violation_spec hra)
      rw [hbt, bind_ok]
      refine spec_bind (Pₘ := fun v => v = findCompletes (ar.drop i1.val) (forced.val.drop i1.val))
        ?_ ?_
      · rw [hd, hfd]
        simp only [findCompletes]
        cases bt
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hbv, bind_ok]
          cases bv
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hbf, bind_ok]
            cases bf
            · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
              rw [← hbtv, ← hbvv, ← hbfv]; simp
            · simp only [↓reduceIte]
              rw [hi2, bind_ok, vec_index_ok hnext', spec_ok]
              rw [← hbtv, ← hbvv, ← hbfv]; simp
          · simp only [↓reduceIte, spec_ok]
            rw [← hbvv]; simp
        · simp only [↓reduceIte]
          rw [slice_index_ok (List.getElem?_eq_getElem hflt), bind_ok]
          cases hfi : forced.val[i1.val]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hbv, bind_ok]
            cases bv
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hbf, bind_ok]
              cases bf
              · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
                rw [← hbvv, ← hbfv]; simp
              · simp only [↓reduceIte]
                rw [hi2, bind_ok, vec_index_ok hnext', spec_ok]
                rw [← hbvv, ← hbfv]; simp
            · simp only [↓reduceIte, spec_ok]
              rw [← hbvv]; simp
          · simp only [↓reduceIte, spec_ok]
            rw [← hbtv]; simp
      · rintro v rfl
        have hci : c.val[i1.val]? = some (c.val[i1.val]'(by omega)) := List.getElem?_eq_getElem _
        rw [vec_index_mut_ok hci, bind_ok]
        apply (spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega, by simp [alloc.vec.Vec.set_val_eq, hcl], fun j hj hjl => ?_⟩, by omega⟩
        simp only [alloc.vec.Vec.set_val_eq]
        by_cases hji : j = i1.val
        · subst hji
          rw [List.getElem?_set_self (by omega)]
        · rw [List.getElem?_set_ne (by omega)]
          exact hcv j (by omega) hjl
    · simp only [h0, ↓reduceIte, spec_ok]
      have hi0 : i.val = 0 := by scalar_tac
      exact ⟨hcl, fun j hj => hcv j (by omega) hj⟩
  · exact ⟨hi, hc, hcv⟩

/-- `find_completes`: for each position, whether a `find` over the conditions from there may
complete (`findCompletes` of the suffixes). -/
theorem find_completes_spec (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (hf : forced.val.length = ar.length) (hroom : ar.length < Usize.max) :
    eval.query.decide.find_completes heap reps forced ⦃ r =>
      r.val.length = ar.length + 1 ∧
      ∀ j, j ≤ ar.length → r.val[j]? = some (findCompletes (ar.drop j) (forced.val.drop j)) ⦄ := by
  have hlen := hr.length_eq
  unfold eval.query.decide.find_completes
  dsimp only
  obtain ⟨n1, hn1, hn1v⟩ := usize_add_ok (x := Slice.len reps) (y := 1#usize)
    (by simp; omega)
  rw [hn1, bind_ok]
  obtain ⟨c, hc, hcv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneBool true n1 (by rfl))
  rw [hc, bind_ok]
  have hn1' : n1.val = ar.length + 1 := by simp at hn1v; omega
  refine find_completes_loop_spec reps forced hr hf c _ (by simp; omega)
    (by rw [hcv]; simp [hn1']) ?_
  intro j hj hjl
  have hj' : j = ar.length := by simp at hj; omega
  subst hj'
  rw [hcv]
  simp [hn1', findCompletes]

/-- The loop of `find_reads`, as that of `junction_reads`. -/
theorem find_reads_loop_spec (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (hf : forced.val.length = ar.length) (c : alloc.vec.Vec Bool)
    (hcv : ∀ j, j ≤ ar.length → c.val[j]? = some (findCompletes (ar.drop j) (forced.val.drop j)))
    (n : Usize) (go : Bool) (hn : n.val ≤ ar.length)
    (hgo : go = true → n.val + findReads (ar.drop n.val) (forced.val.drop n.val) =
      findReads ar forced.val)
    (hstop : go = false → n.val = findReads ar forced.val) :
    eval.query.decide.find_reads_loop heap reps c n go ⦃ r =>
      r.val = findReads ar forced.val ⦄ := by
  have hlen := hr.length_eq
  unfold eval.query.decide.find_reads_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Bool => ar.length - q.1.val + (if q.2 then 1 else 0))
    (inv := fun q => q.1.val ≤ ar.length ∧
      (q.2 = true → q.1.val + findReads (ar.drop q.1.val) (forced.val.drop q.1.val) =
        findReads ar forced.val) ∧
      (q.2 = false → q.1.val = findReads ar forced.val))
  · rintro ⟨n, go⟩ ⟨hn, hgo, hstop⟩
    dsimp only at hn hgo hstop ⊢
    unfold eval.query.decide.find_reads_loop.body
    cases go
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact hstop rfl
    · simp only [↓reduceIte]
      have hgo := hgo rfl
      by_cases hlt : n < Slice.len reps
      · simp only [hlt, ↓reduceIte]
        have hlt' : n.val < ar.length := by scalar_tac
        obtain ⟨a, ha, hra⟩ := f2_get hr (List.getElem?_eq_getElem (by omega : n.val < reps.val.length))
        have hflt : n.val < forced.val.length := by omega
        have hd : ar.drop n.val = a :: ar.drop (n.val + 1) := drop_cons_at ha
        have hfd : forced.val.drop n.val = forced.val[n.val] :: forced.val.drop (n.val + 1) :=
          drop_cons_at (List.getElem?_eq_getElem hflt)
        have hjr : findReads (ar.drop n.val) (forced.val.drop n.val) =
            if findCompletes (ar.drop n.val) (forced.val.drop n.val) then
              1 + (if a.mayBool false then
                findReads (ar.drop (n.val + 1)) (forced.val.drop (n.val + 1)) else 0)
            else 0 := by
          rw [hd, hfd]; rfl
        rw [vec_index_ok (hcv n.val (by omega)), bind_ok]
        cases hb : findCompletes (ar.drop n.val) (forced.val.drop n.val)
        · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          rw [hjr, hb] at hgo
          refine ⟨⟨hn, fun h => (by cases h), fun _ => (by simpa using hgo)⟩, by simp⟩
        · simp only [↓reduceIte]
          rw [slice_index_ok (List.getElem?_eq_getElem (by omega : n.val < reps.val.length)), bind_ok]
          obtain ⟨g, hg, hgv⟩ := spec_imp_exists (may_bool_spec hra false)
          rw [hg, bind_ok]
          obtain ⟨n1, hn1, hn1v⟩ := usize_add_ok (x := n) (y := 1#usize) (by simp; scalar_tac)
          have hn1' : n1.val = n.val + 1 := by simpa using hn1v
          rw [hn1, bind_ok, spec_ok]
          rw [hjr, hb] at hgo
          simp only [↓reduceIte] at hgo
          subst hgv
          cases hm : a.mayBool false
          · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hgo
            refine ⟨⟨(by dsimp only; omega), fun h => (by simp at h), fun _ => (by dsimp only; omega)⟩,
              (by dsimp only; simp; omega)⟩
          · simp only [hm, ↓reduceIte] at hgo
            refine ⟨⟨(by dsimp only; omega), fun _ => (by dsimp only; rw [hn1']; omega),
              fun h => (by simp at h)⟩, (by dsimp only; simp; omega)⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hn' : n.val = ar.length := by scalar_tac
        rw [hn', List.drop_length] at hgo
        rw [hn']
        simpa [findReads] using hgo
  · exact ⟨hn, hgo, hstop⟩

/-- **`find_reads`** is `findReads`: how many conditions of `find` may be read, when there is one
condition per element. -/
theorem find_reads_spec (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (hf : forced.val.length = ar.length) (hroom : ar.length < Usize.max) :
    eval.query.decide.find_reads heap reps forced ⦃ r => r.val = findReads ar forced.val ⦄ := by
  have hlen := hr.length_eq
  unfold eval.query.decide.find_reads
  rw [check_forced_ok reps forced (by omega), bind_ok]
  refine spec_bind (find_completes_spec reps forced hr hf hroom) ?_
  rintro c ⟨-, hcv⟩
  exact find_reads_loop_spec reps forced hr hf c hcv 0#usize true (by simp) (by simp) (by simp)

/-- `find_reads` panics when the conditions and the elements are not as many. -/
theorem find_reads_fail (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    (h : reps.val.length ≠ forced.val.length) :
    eval.query.decide.find_reads heap reps forced = fail .assertionFailure := by
  unfold eval.query.decide.find_reads
  rw [check_forced_fail reps forced h]
  simp

/-- The loop of `found_at`: the first `i` conditions, up to `k`, may all be `false`. -/
theorem found_at_loop_spec (reps : Slice eval.query.table.Rep)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar) (k : Usize)
    (all : Bool) (i : Usize) (hik : i.val ≤ k.val) (hi : i.val ≤ ar.length)
    (hall : all = (ar.take i.val).all (ARep.mayBool false)) :
    eval.query.decide.found_at_loop heap reps k all i ⦃ r =>
      r = (ar.take k.val).all (ARep.mayBool false) ⦄ := by
  have hlen := hr.length_eq
  unfold eval.query.decide.found_at_loop
  apply loop.spec_decr_nat
    (measure := fun q : Bool × Usize => ar.length - q.2.val)
    (inv := fun q => q.2.val ≤ k.val ∧ q.2.val ≤ ar.length ∧
      q.1 = (ar.take q.2.val).all (ARep.mayBool false))
  · rintro ⟨all, i⟩ ⟨hik, hi, hall⟩
    dsimp only at hik hi hall ⊢
    unfold eval.query.decide.found_at_loop.body
    by_cases hk : i < k
    · simp only [hk, ↓reduceIte]
      by_cases hlt : i < Slice.len reps
      · simp only [hlt, ↓reduceIte]
        have hlt' : i.val < ar.length := by scalar_tac
        have hk' : i.val < k.val := by scalar_tac
        obtain ⟨a, ha, hra⟩ := f2_get hr (List.getElem?_eq_getElem (by omega : i.val < reps.val.length))
        have htake : ar.take (i.val + 1) = ar.take i.val ++ [a] := by
          rw [List.take_succ_eq_append_getElem hlt']
          simp [List.getElem?_eq_getElem hlt'] at ha
          rw [ha]
        obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
        have hi2' : i2.val = i.val + 1 := by simpa using hi2v
        refine spec_bind (Pₘ := fun v => v = (all && a.mayBool false)) ?_ ?_
        · cases all
          · simp
          · simp only [↓reduceIte, Bool.true_and]
            rw [slice_index_ok (List.getElem?_eq_getElem (by omega : i.val < reps.val.length)),
              bind_ok]
            exact may_bool_spec hra false
        · rintro v rfl
          rw [hi2, bind_ok, spec_ok]
          refine ⟨⟨(by dsimp only; omega), (by dsimp only; omega), ?_⟩, (by dsimp only; omega)⟩
          dsimp only
          rw [hi2', htake, List.all_append, hall]
          simp
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hi' : i.val = ar.length := by scalar_tac
        rw [hall, hi', List.take_length, List.take_of_length_le (by omega)]
    · simp only [hk, ↓reduceIte, spec_ok]
      have hi' : i.val = k.val := by scalar_tac
      rw [hall, hi']
  · exact ⟨hik, hi, hall⟩

/-- **`found_at`** is `foundAt`: the element at the position `k` may be found, when there is one
condition per element. -/
theorem found_at_spec (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (hf : forced.val.length = ar.length) (k : Usize) :
    eval.query.decide.found_at heap reps forced k ⦃ r => r = foundAt ar forced.val k.val ⦄ := by
  have hlen := hr.length_eq
  unfold eval.query.decide.found_at
  rw [check_forced_ok reps forced (by omega), bind_ok]
  refine spec_bind (found_at_loop_spec reps hr k true 0#usize (by simp) (by simp) (by simp)) ?_
  rintro all rfl
  unfold foundAt
  cases hall : (ar.take k.val).all (ARep.mayBool false)
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    by_cases hk : k < Slice.len reps
    · simp only [hk, ↓reduceIte]
      have hk' : k.val < ar.length := by scalar_tac
      obtain ⟨a, ha, hra⟩ := f2_get hr (List.getElem?_eq_getElem (by omega : k.val < reps.val.length))
      rw [slice_index_ok (List.getElem?_eq_getElem (by omega : k.val < reps.val.length)), bind_ok]
      have hfk : forced.val[k.val]? = some (forced.val[k.val]'(by omega)) :=
        List.getElem?_eq_getElem _
      rw [ha, hfk]
      refine spec_bind (may_bool_spec hra true) ?_
      rintro b rfl
      cases hm : a.mayBool true
      · simp [hm]
      · simp only [↓reduceIte]
        rw [slice_index_ok hfk, spec_ok]
        simp [hm]
    · simp only [hk, ↓reduceIte, spec_ok]
      have hk' : ar.length ≤ k.val := by scalar_tac
      simp [List.getElem?_eq_none hk']

/-- `found_at` panics when the conditions and the elements are not as many. -/
theorem found_at_fail (reps : Slice eval.query.table.Rep) (forced : Slice Bool) (k : Usize)
    (h : reps.val.length ≠ forced.val.length) :
    eval.query.decide.found_at heap reps forced k = fail .assertionFailure := by
  unfold eval.query.decide.found_at
  rw [check_forced_fail reps forced h]
  simp

/-! ### Over the conditions that `find` looks at

The Rust of `find` (`astep/lists.rs`) passes the conditions while every earlier one may be `false`
(`findPrefix`) and, for the elements, whether each condition may be `true` and its element may be
forced (`findForced`). Over them `find_reads` and `found_at` are `findReads` and `foundAt` of all
the conditions (`findReads_prefix`, `foundAt_prefix`). -/

/-- The elements of `findForced` are as many as the shorter list. -/
theorem findForced_length_min : ∀ (rs : List ARep) (fs : List Bool),
    (findForced rs fs).length = min rs.length fs.length
  | [], _ => by simp [findForced]
  | _ :: _, [] => by simp [findForced]
  | r :: rs, f :: fs => by
    simp [findForced, findForced_length_min rs fs, Nat.succ_min_succ]

theorem find_reads_prefix_spec (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    {rs : List ARep} {fs : List Bool} (hl : rs.length = fs.length)
    (hr : List.Forall₂ (RepRep nodes heap) reps.val (findPrefix rs))
    (hf : forced.val = findForced (findPrefix rs) fs) (hroom : rs.length < Usize.max) :
    eval.query.decide.find_reads heap reps forced ⦃ r => r.val = findReads rs fs ⦄ := by
  have hpl := AbsStep.findPrefix_length_le rs
  have hfl : forced.val.length = (findPrefix rs).length := by
    rw [hf, findForced_length_min]; omega
  have h := find_reads_spec reps forced hr hfl (by omega)
  rw [hf, AbsStep.findReads_prefix rs fs hl] at h
  exact h

theorem found_at_prefix_spec (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    {rs : List ARep} {fs : List Bool} (hl : rs.length = fs.length)
    (hr : List.Forall₂ (RepRep nodes heap) reps.val (findPrefix rs))
    (hf : forced.val = findForced (findPrefix rs) fs) (k : Usize) :
    eval.query.decide.found_at heap reps forced k ⦃ r => r = foundAt rs fs k.val ⦄ := by
  have hpl := AbsStep.findPrefix_length_le rs
  have hfl : forced.val.length = (findPrefix rs).length := by
    rw [hf, findForced_length_min]; omega
  have h := found_at_spec reps forced hr hfl k
  rw [hf, AbsStep.foundAt_prefix rs fs hl] at h
  exact h

/-! ## Keys of `lookup` -/

/-- A part that is no range. -/
def isPoint : Value → Bool
  | .range _ _ => false
  | _ => true

/-- One step of the greatest lower end of the range parts. -/
noncomputable def candStep (acc : Option Sc) (v : Value) : Option Sc :=
  match v with
  | .range lo _ =>
    match acc, scOf lo with
    | none, some l => some l
    | some a, some l => if a.cmp l == some .lt then some l else some a
    | a, none => a
  | _ => acc

theorem freeCandidate_eq (parts : List Value) : freeCandidate parts =
    match parts.find? isPoint with
    | some v => scOf v
    | none => parts.foldl candStep none := by
  rfl

/-- `is_range` says whether the value is a range. -/
theorem is_range_spec (i : Usize) {v : Value} (hv : ValueRep nodes heap i.val v) :
    eval.query.decide.is_range heap i ⦃ b => b = !isPoint v ⦄ := by
  unfold eval.query.decide.is_range
  cases hv with
  | bool hc => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | num hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | amt hc _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | radical hc _ _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | pair hc _ _ _ _ _ _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | text hc _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | range hc _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | list hc _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | inst hc _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | keyed hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]

/-- The first point of a list whose first `i` values hold none is the value at `i`, if that is a
point. -/
theorem find?_at {l : List Value} {i : Nat} {x : Value} (hn : (l.take i).find? isPoint = none)
    (hx : l[i]? = some x) (hp : isPoint x = true) : l.find? isPoint = some x := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp hx).1
  rw [← List.take_append_drop i l, List.find?_append, hn, drop_cons_at hx]
  simp [hp]

/-- The heap ids of the parts stand for the Lean parts. -/
abbrev PartsRepL (nodes : List ir.program.Node) (heap : eval.heap.Heap) (parts : List Usize)
    (vs : List Value) : Prop :=
  List.Forall₂ (fun (i : Usize) v => ValueRep nodes heap i.val v) parts vs

/-- The first loop of `free_candidate` finds the first part that is no range. -/
theorem free_candidate_loop0_spec (parts : Slice Usize) {vs : List Value}
    (hp : PartsRepL nodes heap parts.val vs) (point : Option Usize) (i : Usize)
    (hi : i.val ≤ vs.length)
    (hnone : point = none → (vs.take i.val).find? isPoint = none)
    (hsome : ∀ p, point = some p → ∃ v, ValueRep nodes heap p.val v ∧ vs.find? isPoint = some v) :
    eval.query.decide.free_candidate_loop0 heap parts point i ⦃ r =>
      (r = none → vs.find? isPoint = none) ∧
      ∀ p, r = some p → ∃ v, ValueRep nodes heap p.val v ∧ vs.find? isPoint = some v ⦄ := by
  have hlen := hp.length_eq
  unfold eval.query.decide.free_candidate_loop0
  apply loop.spec_decr_nat
    (measure := fun q : Option Usize × Usize => vs.length - q.2.val)
    (inv := fun q => q.2.val ≤ vs.length ∧ (q.1 = none → (vs.take q.2.val).find? isPoint = none) ∧
      ∀ p, q.1 = some p → ∃ v, ValueRep nodes heap p.val v ∧ vs.find? isPoint = some v)
  · rintro ⟨point, i⟩ ⟨hi, hnone, hsome⟩
    dsimp only at hi hnone hsome ⊢
    unfold eval.query.decide.free_candidate_loop0.body
    cases point with
    | some p =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨fun h => (by cases h), hsome⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hn := hnone rfl
      by_cases hlt : i < Slice.len parts
      · simp only [hlt, ↓reduceIte]
        have hlt' : i.val < vs.length := by scalar_tac
        have hpi : parts.val[i.val]? = some (parts.val[i.val]'(by omega)) :=
          List.getElem?_eq_getElem _
        obtain ⟨v, hv, hrv⟩ := f2_get hp hpi
        rw [slice_index_ok hpi, bind_ok]
        obtain ⟨b, hb, hbv⟩ := spec_imp_exists (is_range_spec _ hrv)
        rw [hb, bind_ok]
        obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
        have hi3' : i3.val = i.val + 1 := by simpa using hi3v
        have htake : vs.take (i.val + 1) = vs.take i.val ++ [v] := by
          rw [List.take_succ_eq_append_getElem hlt']
          simp [List.getElem?_eq_getElem hlt'] at hv
          rw [hv]
        cases hpt : isPoint v
        · have hb' : b = true := by rw [hbv, hpt]; rfl
          simp only [hb', ↓reduceIte, bind_ok, hi3, spec_ok]
          refine ⟨⟨by omega, fun _ => ?_, fun p h => by cases h⟩, by omega⟩
          rw [hi3', htake, List.find?_append, hn]
          simp [hpt]
        · have hb' : b = false := by rw [hbv, hpt]; rfl
          simp only [hb', Bool.false_eq_true, ↓reduceIte, bind_ok, hi3, spec_ok]
          refine ⟨⟨by omega, fun h => (by cases h), fun p h => ?_⟩, by omega⟩
          cases h
          exact ⟨v, hrv, find?_at hn hv hpt⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hi' : i.val = vs.length := by scalar_tac
        rw [hi', List.take_length] at hn
        exact ⟨fun _ => hn, fun p h => by cases h⟩
  · exact ⟨hi, hnone, hsome⟩

/-- The second loop of `free_candidate` takes the greatest lower end of the range parts. -/
theorem free_candidate_loop1_spec (parts : Slice Usize) {vs : List Value}
    (hp : PartsRepL nodes heap parts.val vs) (acc : Option primitives.Sc) (j : Usize)
    (hj : j.val ≤ vs.length) (hacc : KdOptSc acc ((vs.take j.val).foldl candStep none)) :
    eval.query.decide.free_candidate_loop1 heap parts acc j ⦃ r =>
      KdOptSc r (vs.foldl candStep none) ⦄ := by
  have hlen := hp.length_eq
  unfold eval.query.decide.free_candidate_loop1
  apply loop.spec_decr_nat
    (measure := fun q : Option primitives.Sc × Usize => vs.length - q.2.val)
    (inv := fun q => q.2.val ≤ vs.length ∧ KdOptSc q.1 ((vs.take q.2.val).foldl candStep none))
  · rintro ⟨acc, j⟩ ⟨hj, hacc⟩
    dsimp only at hj hacc ⊢
    unfold eval.query.decide.free_candidate_loop1.body
    by_cases hlt : j < Slice.len parts
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < vs.length := by scalar_tac
      have hpi : parts.val[j.val]? = some (parts.val[j.val]'(by omega)) :=
        List.getElem?_eq_getElem _
      obtain ⟨v, hv, hrv⟩ := f2_get hp hpi
      rw [slice_index_ok hpi, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      have htake : vs.take (j.val + 1) = vs.take j.val ++ [v] := by
        rw [List.take_succ_eq_append_getElem hlt']
        simp [List.getElem?_eq_getElem hlt'] at hv
        rw [hv]
      have hfold : (vs.take j1.val).foldl candStep none =
          candStep ((vs.take j.val).foldl candStep none) v := by
        rw [hj1', htake, List.foldl_append]; rfl
      generalize (vs.take j.val).foldl candStep none = acc' at hacc hfold
      obtain ⟨c, hcell⟩ : ∃ c, heap.cells.val[(parts.val[j.val]'(by omega)).val]? = some c := by
        cases hrv with
        | bool h => exact ⟨_, h⟩
        | num h _ _ _ => exact ⟨_, h⟩
        | amt h _ _ _ _ => exact ⟨_, h⟩
        | radical h _ _ _ _ _ => exact ⟨_, h⟩
        | pair h _ _ _ _ _ _ _ _ _ => exact ⟨_, h⟩
        | text h _ _ => exact ⟨_, h⟩
        | range h _ _ => exact ⟨_, h⟩
        | list h _ _ => exact ⟨_, h⟩
        | inst h _ => exact ⟨_, h⟩
        | keyed h _ _ _ => exact ⟨_, h⟩
      rw [kd_index_cell _ _ hcell, bind_ok]
      refine spec_bind (Pₘ := fun a => KdOptSc a (candStep acc' v)) ?_ ?_
      · cases hrv with
        | bool hc => obtain rfl := Option.some.inj (hcell.symm.trans hc); simpa [candStep] using hacc
        | num hc _ _ _ => obtain rfl := Option.some.inj (hcell.symm.trans hc); simpa [candStep] using hacc
        | amt hc _ _ _ _ => obtain rfl := Option.some.inj (hcell.symm.trans hc); simpa [candStep] using hacc
        | radical hc _ _ _ _ _ => obtain rfl := Option.some.inj (hcell.symm.trans hc); simpa [candStep] using hacc
        | pair hc _ _ _ _ _ _ _ _ _ => obtain rfl := Option.some.inj (hcell.symm.trans hc); simpa [candStep] using hacc
        | text hc _ _ => obtain rfl := Option.some.inj (hcell.symm.trans hc); simpa [candStep] using hacc
        | list hc _ _ => obtain rfl := Option.some.inj (hcell.symm.trans hc); simpa [candStep] using hacc
        | inst hc _ => obtain rfl := Option.some.inj (hcell.symm.trans hc); simpa [candStep] using hacc
        | keyed hc _ _ _ => obtain rfl := Option.some.inj (hcell.symm.trans hc); simpa [candStep] using hacc
        | @range _ lo hi x y hc hx _ =>
          obtain rfl := Option.some.inj (hcell.symm.trans hc)
          simp only [candStep]
          refine spec_bind (kd_sc_of_spec heap lo x nodes hx) ?_
          intro o ho
          cases acc <;> cases acc' <;> simp only [KdOptSc] at hacc
          · cases o <;> cases hsx : scOf x <;> simp only [hsx, KdOptSc] at ho <;> simp [KdOptSc, ho]
          · rename_i a a'
            cases o with
            | none =>
              cases hsx : scOf x <;> simp only [hsx, KdOptSc] at ho
              simp [KdOptSc, hacc]
            | some l =>
              cases hsx : scOf x with
              | none => simp only [hsx, KdOptSc] at ho
              | some l' =>
                simp only [hsx, KdOptSc] at ho
                simp only
                refine spec_bind (Pₘ := fun s => ScRep s (if a'.cmp l' == some .lt then l' else a'))
                  ?_ ?_
                · refine spec_bind (kd_sc_cmp_spec hacc ho) ?_
                  intro c hc'
                  cases c with
                  | none =>
                    cases hcm : a'.cmp l' <;> simp only [hcm, KdOptOrd] at hc'
                    simp [hacc]
                  | some c =>
                    cases hcm : a'.cmp l' with
                    | none => simp only [hcm, KdOptOrd] at hc'
                    | some c' =>
                      simp only [hcm, KdOptOrd] at hc'
                      cases c <;> cases c' <;> simp only [OrderingRep] at hc' <;> simp [hacc, ho]
                · intro s hs
                  simp only [spec_ok]
                  by_cases hc : (a'.cmp l' == some .lt) = true <;>
                    simp only [hc, ↓reduceIte, KdOptSc] at hs ⊢ <;> exact hs
      · intro a ha
        rw [hj1, bind_ok, spec_ok]
        refine ⟨⟨(by dsimp only; omega), (by dsimp only; rw [hfold]; exact ha)⟩, (by dsimp only; omega)⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hj' : j.val = vs.length := by scalar_tac
      rw [hj', List.take_length] at hacc
      exact hacc
  · exact ⟨hj, hacc⟩

/-- **`free_candidate`** is `freeCandidate`. -/
theorem free_candidate_spec (parts : Slice Usize) {vs : List Value}
    (hp : PartsRepL nodes heap parts.val vs) :
    eval.query.decide.free_candidate heap parts ⦃ r => KdOptSc r (freeCandidate vs) ⦄ := by
  unfold eval.query.decide.free_candidate
  refine spec_bind (free_candidate_loop0_spec parts hp none 0#usize (by simp) (by simp)
    (fun p h => by cases h)) ?_
  rintro point ⟨hnone, hsome⟩
  rw [freeCandidate_eq]
  cases point with
  | none =>
    rw [hnone rfl]
    exact free_candidate_loop1_spec parts hp none 0#usize (by simp) (by simp [KdOptSc])
  | some p =>
    obtain ⟨v, hv, hf⟩ := hsome p rfl
    rw [hf]
    exact kd_sc_of_spec heap p v nodes hv

/-- The loop of `all_match`. -/
theorem all_match_loop_spec (parts : Slice Usize) {vs : List Value}
    (hp : PartsRepL nodes heap parts.val vs) {x : primitives.Sc} {x' : Sc} (hx : ScRep x x')
    (all : Bool) (i : Usize) (hi : i.val ≤ vs.length)
    (hall : all = (vs.take i.val).all (partMatchesB · x')) :
    eval.query.decide.all_match_loop heap parts x all i ⦃ r =>
      r = vs.all (partMatchesB · x') ⦄ := by
  have hlen := hp.length_eq
  unfold eval.query.decide.all_match_loop
  apply loop.spec_decr_nat
    (measure := fun q : Bool × Usize => vs.length - q.2.val)
    (inv := fun q => q.2.val ≤ vs.length ∧ q.1 = (vs.take q.2.val).all (partMatchesB · x'))
  · rintro ⟨all, i⟩ ⟨hi, hall⟩
    dsimp only at hi hall ⊢
    unfold eval.query.decide.all_match_loop.body
    cases all
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      rw [← List.take_append_drop i.val vs, List.all_append, ← hall]
      simp
    · simp only [↓reduceIte]
      by_cases hlt : i < Slice.len parts
      · simp only [hlt, ↓reduceIte]
        have hlt' : i.val < vs.length := by scalar_tac
        have hpi : parts.val[i.val]? = some (parts.val[i.val]'(by omega)) :=
          List.getElem?_eq_getElem _
        obtain ⟨v, hv, hrv⟩ := f2_get hp hpi
        rw [slice_index_ok hpi, bind_ok]
        obtain ⟨b, hb, hbv⟩ := spec_imp_exists (kd_part_matches_spec heap _ v x x' nodes hrv hx)
        rw [hb, bind_ok]
        obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
        have hi3' : i3.val = i.val + 1 := by simpa using hi3v
        rw [hi3, bind_ok, spec_ok]
        refine ⟨⟨(by dsimp only; omega), ?_⟩, (by dsimp only; omega)⟩
        dsimp only
        rw [hi3', List.take_succ_eq_append_getElem hlt', List.all_append, ← hall]
        simp [List.getElem?_eq_getElem hlt'] at hv
        rw [hv]
        have : b = partMatchesB v x' := by
          rw [Bool.eq_iff_iff, hbv, Decide.partMatchesB_iff]
        simp [this]
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hi' : i.val = vs.length := by scalar_tac
        rw [hall, hi', List.take_length]
  · exact ⟨hi, hall⟩

/-- `all_match`: every part matches the scalar. -/
theorem all_match_spec (parts : Slice Usize) {vs : List Value}
    (hp : PartsRepL nodes heap parts.val vs) {x : primitives.Sc} {x' : Sc} (hx : ScRep x x') :
    eval.query.decide.all_match heap parts x ⦃ r => r = vs.all (partMatchesB · x') ⦄ :=
  all_match_loop_spec parts hp hx true 0#usize (by simp) (by simp)

/-- **`place_matches`** is `placeMatches`. -/
theorem place_matches_spec {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a)
    (parts : Slice Usize) {vs : List Value} (hp : PartsRepL nodes heap parts.val vs) :
    eval.query.decide.place_matches heap r parts ⦃ b => b = placeMatches a vs ⦄ := by
  have hlen := hp.length_eq
  cases r <;> cases a <;> simp only [RepRep] at h
  · unfold eval.query.decide.place_matches placeMatches
    simp only [core.slice.Slice.is_empty, bind_ok]
    by_cases he : parts.length = 0
    · have he' : parts.val.length = 0 := he
      have : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [he, this]
    · have he' : parts.val.length ≠ 0 := he
      have hne : vs.isEmpty = false := by
        cases vs with
        | nil => rw [List.length_nil] at hlen; exact absurd hlen he'
        | cons _ _ => rfl
      simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_or]
      refine spec_bind (free_candidate_spec parts hp) ?_
      intro o ho
      cases o <;> cases hfc : freeCandidate vs <;> simp only [hfc, KdOptSc] at ho
      · simp
      · simp only
        exact all_match_spec parts hp ho
  · rename_i v x
    unfold eval.query.decide.place_matches placeMatches
    refine spec_bind (kd_sc_of_spec heap v x nodes h) ?_
    intro o ho
    cases o <;> cases hs : scOf x <;> simp only [hs, KdOptSc] at ho
    · simp [hs]
    · simp only [hs]
      exact all_match_spec parts hp ho
  · simp [eval.query.decide.place_matches, placeMatches]

/-! ### `lookup_row` -/

/-- The ids of the parts at the positions of a key that read the place `g`. -/
def selIds (g : Usize) (l : List (Usize × Usize)) : List Usize :=
  l.filterMap fun kp => if kp.1 = g then some kp.2 else none

/-- The Lean parts at the positions of a key that read the place `g`, as `lookupRow` takes them. -/
def selVals (g : Nat) (l : List (Nat × Value)) : List Value :=
  l.filterMap fun kp => if kp.1 == g then some kp.2 else none

theorem selIds_rep (g : Usize) {ps : List Usize} {vs : List Value}
    (h : PartsRepL nodes heap ps vs) : ∀ ks : List Usize,
    PartsRepL nodes heap (selIds g (ks.zip ps)) (selVals g.val ((ks.map (·.val)).zip vs)) := by
  induction h with
  | nil => intro ks; cases ks <;> simp [selIds, selVals]
  | @cons p v ps vs hr _ ih =>
    intro ks
    cases ks with
    | nil => simp [selIds, selVals]
    | cons k ks =>
      have ih' := ih ks
      simp only [selIds, selVals] at ih' ⊢
      simp only [List.zip_cons_cons, List.filterMap_cons, List.map_cons]
      by_cases hk : k = g
      · subst hk
        simp only [↓reduceIte, beq_self_eq_true]
        exact List.Forall₂.cons hr ih'
      · have hk' : (k.val == g.val) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          exact fun e => hk (usize_ext e)
        simp only [hk, ↓reduceIte, hk', Bool.false_eq_true]
        exact ih'

/-- The inner loop of `lookup_row`: the ids of the parts at the positions that read the place
`g`. -/
theorem lookup_row_inner_spec (keys parts : Slice Usize)
    (hkp : keys.val.length = parts.val.length) (g : Usize) (ac : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ keys.val.length)
    (hat : ac.val = selIds g ((keys.val.zip parts.val).take i.val)) :
    eval.query.decide.lookup_row_loop0_loop0 keys parts g ac i ⦃ r =>
      r.val = selIds g (keys.val.zip parts.val) ⦄ := by
  unfold eval.query.decide.lookup_row_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => keys.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ keys.val.length ∧
      q.1.val = selIds g ((keys.val.zip parts.val).take q.2.val))
  · rintro ⟨ac, i⟩ ⟨hi, hat⟩
    dsimp only at hi hat ⊢
    unfold eval.query.decide.lookup_row_loop0_loop0.body
    by_cases hlt : i < Slice.len keys
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < keys.val.length := by scalar_tac
      have hki : keys.val[i.val]? = some (keys.val[i.val]'hlt') := List.getElem?_eq_getElem _
      have hpi : parts.val[i.val]? = some (parts.val[i.val]'(by omega)) :=
        List.getElem?_eq_getElem _
      rw [slice_index_ok hki, bind_ok]
      have hzl : i.val < (keys.val.zip parts.val).length := by simp; omega
      have htake : (keys.val.zip parts.val).take (i.val + 1) =
          (keys.val.zip parts.val).take i.val ++ [(keys.val[i.val], parts.val[i.val])] := by
        rw [List.take_succ_eq_append_getElem hzl]
        simp
      have hatl : ac.val.length ≤ i.val := by
        rw [hat, selIds]
        exact (List.length_filterMap_le _ _).trans (by simp)
      have hkmax : keys.val.length ≤ Usize.max := by scalar_tac
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi3' : i3.val = i.val + 1 := by simpa using hi3v
      by_cases hk : keys.val[i.val] = g
      · simp only [hk, ↓reduceIte]
        rw [slice_index_ok hpi, bind_ok]
        obtain ⟨at1, hat1, hat1v⟩ := push_ok' ac (parts.val[i.val]'(by omega)) (by omega)
        rw [hat1, bind_ok, hi3, bind_ok, spec_ok]
        refine ⟨⟨(by dsimp only; omega), ?_⟩, (by dsimp only; omega)⟩
        dsimp only
        rw [hat1v, hi3', htake, selIds, List.filterMap_append, ← selIds, ← hat]
        simp [hk]
      · simp only [hk, ↓reduceIte, bind_ok, hi3, spec_ok]
        refine ⟨⟨(by omega), ?_⟩, (by omega)⟩
        rw [hi3', htake, selIds, List.filterMap_append, ← selIds, ← hat]
        simp [hk]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hi' : i.val = keys.val.length := by scalar_tac
      rw [hat, hi', List.take_of_length_le (by simp)]
  · exact ⟨hi, hat⟩

theorem lookupRow_iff (places : List ARep) (keys : List Nat) (vs : List Value) :
    lookupRow places keys vs = true ↔ keys.length = vs.length ∧
      ∀ g a, places[g]? = some a → placeMatches a (selVals g (keys.zip vs)) = true := by
  unfold lookupRow
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun g a ha => ?_⟩
    simpa [selVals] using h (a, g) (List.mk_mem_zipIdx_iff_getElem?.mpr ha)
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun p hp => ?_⟩
    simpa [selVals] using h p.2 p.1 (List.mem_zipIdx_iff_getElem?.mp hp)

/-- **`lookup_row`** is `lookupRow`: a row of a concrete table may be what `lookup` gives. -/
theorem lookup_row_spec (places : Slice eval.query.table.Rep) {aps : List ARep}
    (hpl : List.Forall₂ (RepRep nodes heap) places.val aps) (keys : Slice Usize)
    (parts : Slice Usize) {vs : List Value} (hp : PartsRepL nodes heap parts.val vs) :
    eval.query.decide.lookup_row heap places keys parts ⦃ r =>
      r = lookupRow aps (keys.val.map (·.val)) vs ⦄ := by
  have hlen := hp.length_eq
  have hal := hpl.length_eq
  unfold eval.query.decide.lookup_row eval.query.decide.lookup_row_loop0
  let P : Nat → Prop := fun n => keys.val.length = parts.val.length ∧
    ∀ g a, g < n → aps[g]? = some a →
      placeMatches a (selVals g ((keys.val.map (·.val)).zip vs)) = true
  have hfin : lookupRow aps (keys.val.map (·.val)) vs = true ↔ P aps.length := by
    rw [lookupRow_iff]
    simp only [List.length_map, P]
    constructor
    · rintro ⟨hl, h⟩
      exact ⟨by omega, fun g a _ ha => h g a ha⟩
    · rintro ⟨hl, h⟩
      refine ⟨by omega, fun g a ha => h g a (List.getElem?_eq_some_iff.mp ha).1 ha⟩
  apply loop.spec_decr_nat
    (measure := fun q : Bool × Usize => aps.length - q.2.val)
    (inv := fun q => q.2.val ≤ aps.length ∧ (q.1 = true ↔ P q.2.val))
  · rintro ⟨all, g⟩ ⟨hg, hall⟩
    dsimp only at hg hall ⊢
    unfold eval.query.decide.lookup_row_loop0.body
    cases all
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      symm
      rw [Bool.eq_false_iff]
      intro h
      have h1 := hfin.mp h
      exact absurd (hall.mpr ⟨h1.1, fun g' a hg' ha => h1.2 g' a (by omega) ha⟩) (by simp)
    · simp only [↓reduceIte]
      have hP := hall.mp rfl
      by_cases hlt : g < Slice.len places
      · simp only [hlt, ↓reduceIte]
        have hlt' : g.val < aps.length := by scalar_tac
        refine spec_bind (lookup_row_inner_spec keys parts hP.1 g (alloc.vec.Vec.new Usize)
          0#usize (by simp) (by simp [selIds])) ?_
        intro ac hat
        have hgi : places.val[g.val]? = some (places.val[g.val]'(by omega)) :=
          List.getElem?_eq_getElem _
        obtain ⟨a, ha, hra⟩ := f2_get hpl hgi
        rw [slice_index_ok hgi, bind_ok]
        have hatr : PartsRepL nodes heap (alloc.vec.Vec.deref ac).val
            (selVals g.val ((keys.val.map (·.val)).zip vs)) := by
          have hd : (alloc.vec.Vec.deref ac).val = ac.val := by simp [alloc.vec.Vec.deref]
          rw [hd, hat]
          exact selIds_rep g hp keys.val
        refine spec_bind (place_matches_spec hra _ hatr) ?_
        rintro b rfl
        obtain ⟨g1, hg1, hg1v⟩ := usize_add_ok (x := g) (y := 1#usize) (by simp; scalar_tac)
        have hg1' : g1.val = g.val + 1 := by simpa using hg1v
        rw [hg1, bind_ok, spec_ok]
        refine ⟨⟨(by dsimp only; omega), ?_⟩, (by dsimp only; omega)⟩
        dsimp only
        rw [hg1']
        constructor
        · intro hm
          refine ⟨hP.1, fun g' a' hg' ha' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hg' with hg' | rfl
          · exact hP.2 g' a' hg' ha'
          · rw [ha] at ha'; cases ha'; exact hm
        · rintro ⟨-, h⟩
          exact h g.val a (by omega) ha
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hg' : g.val = aps.length := by scalar_tac
        rw [hg'] at hP
        exact (Bool.eq_iff_iff.mpr ⟨fun _ => hfin.mpr hP, fun _ => rfl⟩)
  · refine ⟨by simp, ?_⟩
    simp only [P]
    constructor
    · intro h
      have : Slice.len keys = Slice.len parts := of_decide_eq_true h
      exact ⟨by have := congrArg (·.val) this; simpa using this, fun g a hg => absurd hg (by simp)⟩
    · rintro ⟨hl, -⟩
      have : Slice.len keys = Slice.len parts := usize_ext (by simp [hl])
      simp [this]

end Lemma.Link.QueryDecide
