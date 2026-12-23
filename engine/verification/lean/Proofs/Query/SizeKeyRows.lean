module
public import Proofs.Query.SizeListBase
public import Proofs.Query.SizeRules

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link.QueryTable Lemma.Link.QueryLists eval.query.astep
open Lemma.plan.occurrences.Direct.Insts

variable {C : Caps} {cells : List eval.heap.Cell}

/-! ## `unique` and `index` -/

theorem eval_query_astep_lists_key_places {c : eval.context.Ctx} (hc : ProgCap C c)
    (h : eval.heap.Heap) (i : Usize) :
    Post (eval.query.astep.lists.key_places Lemma_irEvalCellsFrameBuffer directPlaceSlot c h i ()) fun r => Grew h C.keys r.2.1 ∧
      OnStop r.1 (Full (h.cells.val.length + C.keys)) ∧
      OnOk r.1 fun v => v.val.length ≤ C.keys := by
  unfold eval.query.astep.lists.key_places
  refine post_bind (eval_keyed_key_len hc h i) fun n hn => ?_
  unfold eval.query.astep.lists.key_places_loop
  refine post_loop (fun x => x.2.2.2.val ≤ n.val ∧ Grew h x.2.2.2.val x.1 ∧
    x.2.2.1.val.length = x.2.2.2.val) ⟨by simp, Grew.refl _, by simp⟩ ?_
  rintro ⟨h1, ⟨⟩, v, k⟩ ⟨a1, a2, a3⟩
  simp only [eval.query.astep.lists.key_places_loop.body,eval.keyed.try_key_place,
    Lemma_irEvalCellsFrameBuffer.frame,Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  lists_walk
  all_goals size_done

/-- What reading the keys adds: at most `k` cells and `k` places. -/
abbrev KeysAdd {T : Type} (h : eval.heap.Heap) (x : eval.query.astep.lists.KeyRun) (k : Nat)
    (r : core.result.Result T eval.query.table.Halt × eval.heap.Heap ×
      eval.query.astep.lists.KeyRun × Unit) : Prop :=
  Grew h k r.2.1 ∧ OnStop r.1 (Full (h.cells.val.length + x.reads.val.length + 2 * k)) ∧
    r.2.2.1.reads.val.length ≤ x.reads.val.length + k

macro "keys_walk" : tactic => `(tactic| repeat' (post_step <;>
  (try dsimp only [uncurry] at *) <;>
  (try simp only [KeysAdd, onErr_ok, onErr_err, onStop_ok, onStop_err, onOk_ok, onOk_err,
    onSome_some, onSome_none, stopOf_stop, stopOf_need, Lemma.Proofs.deref_val] at *) <;>
  (try casesm* _ ∧ _, Grew _ _ _)))

theorem eval_query_astep_lists_instance_keys_loop1 (v ks : alloc.vec.Vec eval.outcome.Place) (all : Bool) :
    Post (eval.query.astep.lists.instance_keys_loop1 directPlaceSlot v () ks all 0#usize) fun r =>
      r.1 = .Ok all ∧ r.2.1.val.length ≤ v.val.length + ks.val.length := by
  unfold eval.query.astep.lists.instance_keys_loop1
  refine post_loop (fun x => x.2.2.val ≤ ks.val.length ∧
    x.1.val.length ≤ v.val.length + x.2.2.val) ⟨by simp, by simp⟩ ?_
  rintro ⟨w, ⟨⟩, k⟩ ⟨a1, a2⟩
  simp only [eval.query.astep.lists.instance_keys_loop1.body,
    Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  size_auto

theorem eval_query_astep_lists_instance_keys {l : eval.query.astep.Look} (hc : ProgCap C l.ctx)
    (hl : RepsIn C cells l.reps) (h : eval.heap.Heap) (i : Usize)
    (x : eval.query.astep.lists.KeyRun) :
    Post (eval.query.astep.lists.instance_keys Lemma_irEvalCellsFrameBuffer directIds directPlaceSlot directReps h l i x ()) (KeysAdd h x C.keys) := by
  unfold eval.query.astep.lists.instance_keys
  keys_walk
  all_goals subst_vars
  all_goals size_done

theorem eval_query_astep_lists_instance_candidates {l : eval.query.astep.Look}
    (hc : ProgCap C l.ctx) (hl : RepsIn C cells l.reps) (h : eval.heap.Heap)
    (x : lists.KeyRun) (js : Slice Usize) (b : Bool) :
    Post (lists.instance_candidates Lemma_irEvalCellsFrameBuffer directIds directPlaceSlot directReps
        h l js b x ()) (KeysAdd h x (js.val.length * C.keys)) := by
  unfold lists.instance_candidates lists.instance_candidates_loop
  refine post_loop (fun x1 => x1.2.2.2.2.val ≤ js.val.length ∧
    Grew h (x1.2.2.2.2.val * C.keys) x1.1 ∧
    x1.2.2.1.reads.val.length ≤ x.reads.val.length + x1.2.2.2.2.val * C.keys)
    ⟨by simp, (Grew.refl _).mono (by simp), by simp⟩ ?_
  rintro ⟨h1, b1, x1, ⟨⟩, k⟩ ⟨a1, a2, a3⟩
  have a5 : k.val < js.val.length → (k.val + 1) * C.keys ≤ js.val.length * C.keys :=
    fun h => Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at a5
  have a6 : k.val * C.keys ≤ js.val.length * C.keys := Nat.mul_le_mul_right _ a1
  have a7 : ∀ j : Usize, j.val = k.val + 1 → j.val * C.keys = k.val * C.keys + C.keys :=
    fun j h => by rw [h, Nat.succ_mul]
  simp only [eval.query.astep.lists.instance_candidates_loop.body]
  keys_walk
  all_goals
    try have := a5 (by scalar_tac)
    try have := a7 _ (by assumption)
  all_goals size_done

/-- What reading an element and its keys adds, for `i` instances with `k` keys each. -/
def elementKeys (i k : Nat) : Nat := 3 + (i + 1) * k

theorem eval_query_astep_lists_element_keys {l : eval.query.astep.Look} (hc : ProgCap C l.ctx)
    (hl : RepsIn C cells l.reps) (h : eval.heap.Heap) (v i : Usize)
    (x : eval.query.astep.lists.KeyRun) :
    Post (eval.query.astep.lists.element_keys Lemma.Link.Lists.directRows Lemma_irEvalCellsFrameBuffer directIds directPlaceSlot directReps h l v i x ()) (KeysAdd h x (elementKeys C.insts C.keys)) := by
  have hm : ∀ js : Slice Usize, js.val.length ≤ C.insts + 1 →
      js.val.length * C.keys + 3 ≤ elementKeys C.insts C.keys := fun js hj => by
    have := Nat.mul_le_mul_right C.keys hj
    unfold elementKeys
    omega
  have h3 : 3 ≤ elementKeys C.insts C.keys := Nat.le_add_right _ _
  have f1 := fun (js : Slice Usize) (hj : js.val.length ≤ C.insts + 1) h x b =>
    post_and (eval_query_astep_lists_instance_candidates (js := js) hc hl h x b) (post_iff.mpr fun _ _ => hm js hj)
  have f2 : ∀ r, RepCap C cells r → Post (eval.query.table.Rep.instances r)
      (fun js => js.val.length ≤ C.insts + 1) := by
    intro r cap
    cases r <;> simp only [eval.query.table.Rep.instances,post_ok,deref_val,RepCap,RepIn] at *
    all_goals size_done
  generalize elementKeys C.insts C.keys = K at *
  unfold eval.query.astep.lists.element_keys
  simp only [Lemma.Link.Lists.direct_row,Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,
    bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  keys_walk
  all_goals
    clear f1 f2 hm hl hc
    try simp only [RepCap, RepIn] at *
    size_done
  all_goals
    rename_i stop last
    try simp only [*, List.length_append, List.length_singleton] at stop
    exact stop.mono fun full => full.mono (by omega)

theorem eval_query_astep_lists_keys_of_list {l : eval.query.astep.Look} (hc : ProgCap C l.ctx)
    (hl : RepsIn C cells l.reps) (h : eval.heap.Heap) (v : Usize)
    (x : eval.query.astep.lists.KeyRun) :
    Post (eval.query.astep.lists.keys_of_list Lemma.Link.Lists.directRows Lemma_irEvalCellsFrameBuffer directIds directPlaceSlot directReps h l v x ())
      (KeysAdd h x (listLen h.cells.val v.val * elementKeys C.insts C.keys)) := by
  unfold eval.query.astep.lists.keys_of_list
  refine post_bind (eval_query_astep_lists_length h v) fun n hn => ?_
  rw [← hn]
  clear hn
  have fe := fun h i x => eval_query_astep_lists_element_keys hc hl h v i x
  generalize elementKeys C.insts C.keys = K at *
  unfold eval.query.astep.lists.keys_of_list_loop
  refine post_loop (fun x1 => x1.2.2.2.val ≤ n.val ∧ Grew h (x1.2.2.2.val * K) x1.1 ∧
    x1.2.1.reads.val.length ≤ x.reads.val.length + x1.2.2.2.val * K)
    ⟨by simp, (Grew.refl _).mono (by simp), by simp⟩ ?_
  rintro ⟨h1, x1, ⟨⟩, k⟩ ⟨a1, a2, a3⟩
  have a5 : k.val < n.val → (k.val + 1) * K ≤ n.val * K := fun h => Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at a5
  have a6 : k.val * K ≤ n.val * K := Nat.mul_le_mul_right _ a1
  have a7 : ∀ j : Usize, j.val = k.val + 1 → j.val * K = k.val * K + K :=
    fun j h => by rw [h, Nat.succ_mul]
  simp only [eval.query.astep.lists.keys_of_list_loop.body]
  keys_walk
  all_goals
    try have := a5 (by scalar_tac)
    try have := a7 _ (by assumption)
  all_goals size_done

/-- The bound of the keys of one list of at most `n` elements. -/
theorem eval_query_astep_lists_keys_of_lists {l : eval.query.astep.Look} {n : Nat}
    (hc : ProgCap C l.ctx) (hl : RepsIn C cells l.reps) (h : eval.heap.Heap) (vs : Slice Usize)
    (h1 : vs.val.length ≤ 1) (hv : ListsIn n h.cells.val vs.val)
    (x : eval.query.astep.lists.KeyRun) :
    Post (eval.query.astep.lists.keys_of_lists Lemma.Link.Lists.directRows Lemma_irEvalCellsFrameBuffer directIds directPlaceSlot directReps h l vs x ())
      (KeysAdd h x (n * elementKeys C.insts C.keys)) := by
  have fs : ∀ v ∈ vs.val, _ := fun v hm => eval_query_astep_lists_keys_of_list hc hl h v x
  have fm : ∀ v ∈ vs.val, listLen h.cells.val v.val * elementKeys C.insts C.keys ≤
      n * elementKeys C.insts C.keys := fun v hm => Nat.mul_le_mul_right _ (hv v hm).2
  generalize elementKeys C.insts C.keys = K at *
  unfold eval.query.astep.lists.keys_of_lists eval.query.astep.lists.keys_of_lists_loop
  refine post_loop (fun y => (y.2.2.2.val = 0 ∧ y.1 = h ∧ y.2.1 = x) ∨
    (1 ≤ y.2.2.2.val ∧ Grew h (n * K) y.1 ∧
      y.2.1.reads.val.length ≤ x.reads.val.length + n * K)) (.inl ⟨rfl, rfl, rfl⟩) ?_
  rintro ⟨h2, x2, ⟨⟩, i⟩ (⟨a1, rfl, rfl⟩ | ⟨a1, a2, a3⟩)
  · simp only [eval.query.astep.lists.keys_of_lists_loop.body]
    keys_walk
    all_goals try exact List.mem_of_getElem? (by assumption)
    all_goals
      try have := fm _ (List.mem_of_getElem? (by assumption))
    all_goals first
      | (refine .inr ?_; size_done)
      | size_done
  · simp only [eval.query.astep.lists.keys_of_lists_loop.body]
    rw [ite_eq_right (by scalar_tac)]
    keys_walk
    size_done

end Lemma.Size
