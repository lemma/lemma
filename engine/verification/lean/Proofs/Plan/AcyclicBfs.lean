module
public import Proofs.Machine.History
public import Proofs.Plan.AcyclicBuild
public import Proofs.Plan.ScopeBase

/-! `reached` of `engine/src/core/plan/scope.rs`: the search from one definition. The stack holds a
definition once, as it is marked when it is pushed; what is marked is what the search reached. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The marks and the stack: as long as `n`, the stack holds definitions below `n` once, and the
marks are those of the stack. -/
def AcInv (n : Nat) (seen : alloc.vec.Vec Bool) (stack : alloc.vec.Vec Usize) : Prop :=
  seen.val.length = n ∧ (∀ y ∈ stack.val, y.val < n) ∧ (stack.val.map (·.val)).Nodup ∧
    ∀ y, y < n → (seen.val[y]? = some true ↔ y ∈ stack.val.map (·.val))

theorem ac_stack_len {n : Nat} {seen : alloc.vec.Vec Bool} {stack : alloc.vec.Vec Usize}
    (h : AcInv n seen stack) : stack.val.length ≤ n := by
  obtain ⟨-, hlt, hnd, -⟩ := h
  have hsub : (stack.val.map (·.val)).toFinset ⊆ Finset.range n := by
    intro y hy
    simp only [List.mem_toFinset, List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact Finset.mem_range.mpr (hlt z hz)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this
  simpa using this

theorem ac_visit_loop {n : Nat} {S : Nat → List Nat} (successors : Slice (alloc.vec.Vec Usize))
    (hs : successors.val.length = n)
    (hSucc : ∀ d, d < n → ∃ w, successors.val[d]? = some w ∧ w.val.map (·.val) = S d)
    (hSn : ∀ d, d < n → ∀ y ∈ S d, y < n) (x : Usize) (hx : x.val < n)
    (stack0 : alloc.vec.Vec Usize)
    (seen : alloc.vec.Vec Bool) (stack : alloc.vec.Vec Usize) (k : Usize)
    (hk : k.val ≤ (S x.val).length) (hinv : AcInv n seen stack)
    (h1 : ∀ y ∈ (S x.val).take k.val, y ∈ stack.val.map (·.val))
    (h2 : ∀ y ∈ stack.val.map (·.val), y ∈ stack0.val.map (·.val) ∨ y ∈ (S x.val).take k.val)
    (h3 : stack0.val.map (·.val) <+: stack.val.map (·.val)) :
    plan.scope.visit_successors_loop successors x seen stack k ⦃ r =>
      AcInv n r.1 r.2 ∧ (∀ y ∈ S x.val, y ∈ r.2.val.map (·.val)) ∧
      (∀ y ∈ r.2.val.map (·.val), y ∈ stack0.val.map (·.val) ∨ y ∈ S x.val) ∧
      stack0.val.map (·.val) <+: r.2.val.map (·.val) ⦄ := by
  obtain ⟨wx, hwx, hwxv⟩ := hSucc x.val hx
  unfold plan.scope.visit_successors_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Bool × alloc.vec.Vec Usize × Usize) =>
      (S x.val).length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ (S x.val).length ∧ AcInv n q.1 q.2.1 ∧
      (∀ y ∈ (S x.val).take q.2.2.val, y ∈ q.2.1.val.map (·.val)) ∧
      (∀ y ∈ q.2.1.val.map (·.val), y ∈ stack0.val.map (·.val) ∨ y ∈ (S x.val).take q.2.2.val) ∧
      stack0.val.map (·.val) <+: q.2.1.val.map (·.val))
  · rintro ⟨sn, stk, j⟩ ⟨hj, hi, hA, hB, hC⟩
    simp only at hj hi hA hB hC ⊢
    unfold plan.scope.visit_successors_loop.body
    rw [slice_at x hwx]
    simp only [bind_ok]
    have hwl : wx.val.length = (S x.val).length := by rw [← hwxv]; simp
    obtain ⟨hlen, hlt, hnd, hmark⟩ := hi
    by_cases hjl : j.val < (S x.val).length
    · have hjl' : j < alloc.vec.Vec.len wx := (vec_len_lt wx j).mpr (by omega)
      simp only [hjl', ↓reduceIte]
      obtain ⟨y, hy⟩ : ∃ y, wx.val[j.val]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [alloc.vec.Vec.index_slice_index, vec_idx j hy]
      simp only [bind_ok]
      have hyv : (S x.val)[j.val]? = some y.val := by
        have := congrArg (fun l => l[j.val]?) hwxv
        simpa [hy] using this.symm
      have hySx : y.val ∈ S x.val := List.mem_of_getElem? hyv
      have hyn : y.val < n := hSn x.val hx y.val hySx
      have hseenlen : y.val < sn.val.length := by omega
      obtain ⟨b, hb⟩ : ∃ b, sn.val[y.val]? = some b := ⟨_, List.getElem?_eq_getElem hseenlen⟩
      rw [alloc.vec.Vec.index_slice_index, vec_idx y hb]
      simp only [bind_ok]
      have htake : (S x.val).take (j.val + 1) = (S x.val).take j.val ++ [y.val] := by
        rw [List.take_add_one, hyv]; rfl
      have hmono : ∀ z ∈ (S x.val).take j.val, z ∈ (S x.val).take (j.val + 1) := by
        intro z hz; rw [htake]; exact List.mem_append_left _ hz
      cases b with
      | true =>
        simp only [↓reduceIte]
        have hyin : y.val ∈ stk.val.map (·.val) := (hmark y.val hyn).mp hb
        step as ⟨k1, hk1⟩
        simp only [hk1]
        refine ⟨by omega, ⟨hlen, hlt, hnd, hmark⟩, ?_, ?_, hC, by omega⟩
        · intro z hz
          rw [htake] at hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hA z hz
          · simp at hz; subst hz; exact hyin
        · intro z hz
          rcases hB z hz with h | h
          · exact Or.inl h
          · exact Or.inr (hmono z h)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hyout : y.val ∉ stk.val.map (·.val) := fun h => by
          have := (hmark y.val hyn).mpr h
          rw [hb] at this; cases this
        rw [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut y hb]
        simp only [bind_ok]
        have hlenstk : stk.val.length < Usize.max := by
          have hnd' : (y.val :: stk.val.map (·.val)).Nodup := List.nodup_cons.mpr ⟨hyout, hnd⟩
          have hsub : (y.val :: stk.val.map (·.val)).toFinset ⊆ Finset.range n := by
            intro z hz
            simp only [List.mem_toFinset, List.mem_cons, List.mem_map] at hz
            rcases hz with rfl | ⟨w, hw, rfl⟩
            · exact Finset.mem_range.mpr hyn
            · exact Finset.mem_range.mpr (hlt w hw)
          have := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hnd'] at this
          have h4 := successors.property
          simp at this
          omega
        step as ⟨stk1, hstk1⟩
        step as ⟨k1, hk1⟩
        have hmapstk : stk1.val.map (·.val) = stk.val.map (·.val) ++ [y.val] := by simp [hstk1]
        simp only [hk1]
        refine ⟨by omega, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, by omega⟩
        · simp [hlen]
        · intro z hz
          rw [hstk1] at hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hlt z hz
          · simp at hz; subst hz; exact hyn
        · rw [hmapstk]
          exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, by simpa using hyout⟩
        · intro z hz
          rw [hmapstk]
          simp only [alloc.vec.Vec.set_val_eq]
          by_cases hzy : z = y.val
          · subst hzy
            rw [List.getElem?_set_self (by omega)]
            simp
          · rw [List.getElem?_set_ne (by omega), hmark z hz]
            simp [hzy]
        · intro z hz
          rw [htake] at hz
          rw [hmapstk]
          rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_append_left _ (hA z hz)
          · simp at hz; subst hz; simp
        · intro z hz
          rw [hmapstk] at hz
          rcases List.mem_append.mp hz with hz | hz
          · rcases hB z hz with h | h
            · exact Or.inl h
            · exact Or.inr (hmono z h)
          · simp at hz; subst hz; exact Or.inr (by rw [htake]; simp)
        · rw [hmapstk]
          exact hC.trans (List.prefix_append _ _)
    · have hjl' : ¬ j < alloc.vec.Vec.len wx := fun h => hjl (by have := (vec_len_lt wx j).mp h; omega)
      simp only [hjl', ↓reduceIte, spec_ok]
      have hjeq : j.val = (S x.val).length := by omega
      rw [hjeq, List.take_length] at hA hB
      exact ⟨⟨hlen, hlt, hnd, hmark⟩, hA, hB, hC⟩
  · exact ⟨hk, hinv, h1, h2, h3⟩

abbrev ReachState := alloc.vec.Vec Bool × alloc.vec.Vec Usize × Usize

abbrev reachBody (successors : Slice (alloc.vec.Vec Usize)) (q : ReachState) :=
  plan.scope.reached_loop1.body successors q.1 q.2.1 q.2.2

/-- The search retains all earlier pushes, including processed definitions. -/
def ReachPending (n : Nat) (S : Nat → List Nat) (start : Usize) (q : ReachState) : Prop :=
  q.2.2.val ≤ q.2.1.val.length ∧ AcInv n q.1 q.2.1 ∧
    (∀ y ∈ S start.val, y ∈ q.2.1.val.map (·.val)) ∧
    (∀ y ∈ q.2.1.val.map (·.val), Relation.TransGen (fun a b => b ∈ S a) start.val y) ∧
    ∀ i, i < q.2.2.val → ∀ x, (q.2.1.val.map (·.val))[i]? = some x →
      ∀ y ∈ S x, y ∈ q.2.1.val.map (·.val)

/-- The search from one definition: what is marked at the end is what is reached. -/
theorem ac_bfs_loop {n : Nat} {S : Nat → List Nat} (successors : Slice (alloc.vec.Vec Usize))
    (hs : successors.val.length = n)
    (hSucc : ∀ d, d < n → ∃ w, successors.val[d]? = some w ∧ w.val.map (·.val) = S d)
    (hSn : ∀ d, d < n → ∀ y ∈ S d, y < n) (start : Usize)
    (seen : alloc.vec.Vec Bool) (stack : alloc.vec.Vec Usize) (next : Usize)
    (hnext : next.val ≤ stack.val.length) (hinv : AcInv n seen stack)
    (h1 : ∀ y ∈ S start.val, y ∈ stack.val.map (·.val))
    (h2 : ∀ y ∈ stack.val.map (·.val), Relation.TransGen (fun a b => b ∈ S a) start.val y)
    (h3 : ∀ i, i < next.val → ∀ x, (stack.val.map (·.val))[i]? = some x →
      ∀ y ∈ S x, y ∈ stack.val.map (·.val)) :
    plan.scope.reached_loop1 successors seen stack next ⦃ r =>
      Lemma.Machine.History (reachBody successors) (fun q _ => ReachPending n S start q)
        (seen,stack,next) r ∧
      r.1.val.length = n ∧ r.2.val.length ≤ n ∧
      ∀ y, y < n → (r.1.val[y]? = some true ↔ Relation.TransGen (fun a b => b ∈ S a) start.val y) ⦄ := by
  unfold plan.scope.reached_loop1
  apply QueryWorld.invariantHistory
    (measure := fun (q : alloc.vec.Vec Bool × alloc.vec.Vec Usize × Usize) => n - q.2.2.val)
    (inv := ReachPending n S start)
  · rintro ⟨sn, stk, j⟩ ⟨hj, hi, hA, hB, hC⟩
    simp only [ReachPending] at hj hi hA hB hC ⊢
    unfold plan.scope.reached_loop1.body
    have hlenstk := ac_stack_len hi
    by_cases hjl : j.val < stk.val.length
    · have hjl' : j < alloc.vec.Vec.len stk := (vec_len_lt stk j).mpr hjl
      simp only [hjl', ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, stk.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjl⟩
      rw [alloc.vec.Vec.index_slice_index, vec_idx j hx]
      simp only [bind_ok]
      have hxv : (stk.val.map (·.val))[j.val]? = some x.val := by simp [hx]
      have hxn : x.val < n := hi.2.1 x (List.mem_of_getElem? hx)
      have hxmem : x.val ∈ stk.val.map (·.val) := List.mem_of_getElem? hxv
      step as ⟨next1, hnext1⟩
      have hvisit := ac_visit_loop (S := S) successors hs hSucc hSn x hxn stk
        sn stk 0#usize (by simp) hi (by simp) (fun y hy => Or.inl hy) (List.prefix_refl _)
      unfold plan.scope.visit_successors
      step with hvisit as ⟨sn1, stk1, hi1, hv1, hv2, hv3⟩
      have hlen1 : stk.val.length ≤ stk1.val.length := by
        simpa using hv3.length_le
      have hsub : ∀ y ∈ stk.val.map (·.val), y ∈ stk1.val.map (·.val) := fun y hy =>
        hv3.subset hy
      have hlen1' := ac_stack_len hi1
      refine ⟨by omega, hi1, fun y hy => hsub y (hA y hy), ?_, ?_, by omega⟩
      · intro y hy
        rcases hv2 y hy with h | h
        · exact hB y h
        · exact Relation.TransGen.tail (hB _ hxmem) h
      · intro i hi' x' hx' y hy
        obtain ⟨t, ht⟩ := hv3
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hnext1 ▸ hi') with hlt | heq
        · have hil : i < (stk.val.map (·.val)).length := by simp; omega
          have hx'' : (stk.val.map (·.val))[i]? = some x' := by
            rw [← ht, List.getElem?_append_left hil] at hx'; exact hx'
          have := hC i hlt x' hx'' y hy
          rw [← ht]; exact List.mem_append_left _ this
        · have hjl2 : j.val < (stk.val.map (·.val)).length := by simp; omega
          have hx'' : (stk.val.map (·.val))[i]? = some x' := by
            rw [← ht, List.getElem?_append_left (by omega)] at hx'
            exact hx'
          rw [heq, hxv] at hx''
          obtain rfl := Option.some.inj hx''
          exact hv1 y hy
    · have hjl' : ¬ j < alloc.vec.Vec.len stk := fun h => hjl ((vec_len_lt stk j).mp h)
      simp only [hjl', ↓reduceIte, spec_ok]
      have hjeq : j.val = stk.val.length := by omega
      have hcomp : ∀ y, Relation.TransGen (fun a b => b ∈ S a) start.val y →
          y ∈ stk.val.map (·.val) := by
        intro y h
        induction h with
        | single hy => exact hA _ hy
        | @tail b c _ hz ih =>
          obtain ⟨i, hbi⟩ := List.mem_iff_getElem?.mp ih
          have hi' := (List.getElem?_eq_some_iff.mp hbi).1
          exact hC i (by rw [hjeq]; simpa using hi') b hbi c hz
      refine ⟨hi.1, hlenstk, ?_⟩
      intro y hyn
      rw [(hi.2.2.2 y hyn)]
      exact ⟨hB y, hcomp y⟩
  · exact ⟨hnext, hinv, h1, h2, h3⟩

def ReachTrace (successors : Slice (alloc.vec.Vec Usize)) (n : Nat) (S : Nat → List Nat)
    (start : Usize) (out : alloc.vec.Vec Bool × alloc.vec.Vec Usize) : Prop :=
  ∃ seen first stack,
    plan.scope.reached_loop0 successors (alloc.vec.Vec.new Bool) 0#usize = ok seen ∧
    seen.val.length = n ∧
    plan.scope.visit_successors successors start seen (alloc.vec.Vec.new Usize) = ok (first,stack) ∧
    Lemma.Machine.History (reachBody successors) (fun q _ => ReachPending n S start q)
      (first,stack,0#usize) out

/-- `reached`: what is marked is what the definition `start` reaches, in one step or more. -/
theorem ac_reached_history {n : Nat} {S : Nat → List Nat} (successors : Slice (alloc.vec.Vec Usize))
    (hs : successors.val.length = n)
    (hSucc : ∀ d, d < n → ∃ w, successors.val[d]? = some w ∧ w.val.map (·.val) = S d)
    (hSn : ∀ d, d < n → ∀ y ∈ S d, y < n) (start : Usize) (hstart : start.val < n) :
    ∀ marks queue, plan.scope.reached successors start marks queue ⦃ r =>
      ReachTrace successors n S start r ∧ r.1.val.length = n ∧ r.2.val.length ≤ n ∧
      ∀ y, y < n → (r.1.val[y]? = some true ↔ Relation.TransGen (fun a b => b ∈ S a) start.val y) ⦄ := by
  intro marks queue
  unfold plan.scope.reached
  simp only [plan.scope.reset]
  obtain ⟨empty,reset,eq⟩ := Lemma.Proofs.spec_imp_exists
    (alloc.vec.Vec.resize_spec core.clone.CloneBool marks 0#usize false (by rfl))
  obtain ⟨emptyQueue,resetQueue,eqQueue⟩ := Lemma.Proofs.spec_imp_exists
    (alloc.vec.Vec.resize_spec core.clone.CloneUsize queue 0#usize 0#usize (by rfl))
  have e : empty = alloc.vec.Vec.new Bool := by
    apply alloc.vec.Vec.ext
    apply List.eq_nil_of_length_eq_zero
    simp [eq,List.resize_length]
  have q : emptyQueue = alloc.vec.Vec.new Usize := by
    apply alloc.vec.Vec.ext
    apply List.eq_nil_of_length_eq_zero
    simp [eqQueue,List.resize_length]
  rw [reset,bind_ok,resetQueue,bind_ok,e,q]
  have hseen0 := ac_seen_loop successors (alloc.vec.Vec.new Bool) 0#usize (by simp)
    (by simp [alloc.vec.Vec.new])
  step with QueryWorld.with_call hseen0 as ⟨seen, initial, hseen⟩
  rw [hs] at hseen
  have hinv0 : AcInv n seen (alloc.vec.Vec.new Usize) := by
    refine ⟨by simp [hseen], by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], ?_⟩
    intro y hy
    simp [hseen, hy, alloc.vec.Vec.new]
  have hvisit := ac_visit_loop (S := S) successors hs hSucc hSn start hstart
    (alloc.vec.Vec.new Usize) seen (alloc.vec.Vec.new Usize) 0#usize (by simp) hinv0 (by simp)
    (by simp) (List.prefix_refl _)
  unfold plan.scope.visit_successors
  step with QueryWorld.with_call hvisit as ⟨seen1, stack, visit, hi1, hv1, hv2, hv3⟩
  refine spec_mono (ac_bfs_loop (S := S) successors hs hSucc hSn start seen1 stack 0#usize (by simp) hi1
    hv1 (fun y hy => by
      rcases hv2 y hy with h | h
      · simp [alloc.vec.Vec.new] at h
      · exact Relation.TransGen.single h)
    (fun i' hi' => by simp at hi')) ?_
  exact fun _ h => ⟨⟨seen,seen1,stack,initial,by simp [hseen],visit,h.1⟩,h.2⟩

/-- `reached`: what is marked is what the definition `start` reaches, in one step or more. -/
theorem ac_reached {n : Nat} {S : Nat → List Nat} (successors : Slice (alloc.vec.Vec Usize))
    (hs : successors.val.length = n)
    (hSucc : ∀ d, d < n → ∃ w, successors.val[d]? = some w ∧ w.val.map (·.val) = S d)
    (hSn : ∀ d, d < n → ∀ y ∈ S d, y < n) (start : Usize) (hstart : start.val < n) :
    ∀ marks queue, plan.scope.reached successors start marks queue ⦃ r =>
      r.1.val.length = n ∧ r.2.val.length ≤ n ∧
      ∀ y, y < n → (r.1.val[y]? = some true ↔ Relation.TransGen (fun a b => b ∈ S a) start.val y) ⦄ := by
  intro marks queue
  exact spec_mono (ac_reached_history successors hs hSucc hSn start hstart marks queue) (fun _ h => h.2)

end Lemma.Link
