module
public import Proofs.Steps.ListsFound
public import Proofs.Steps.ListsStepMap
public import Proofs.Steps.ListsOperand
public import Proofs.Steps.PureGets
public import Proofs.Steps.ListsBKeep
public import Proofs.CommonRust

/-! The loop `fill_elements` of `engine/src/core/eval/steps_lists.rs`: the elements of a
list with the outcomes at the places of an expression in their frames, in order, up to the first
place that the memo has no outcome of (Lean `elementPlaces` and `Gets`). The heap is unchanged while
the places have an outcome (the frame of an element that the memo has is in the heap, so interning
finds it), and a place without an outcome costs at most three cells. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- A place that has an outcome in the memo has its frame in the heap. -/
theorem lb_memo_frame {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {l : List eval.outcome.Entry} {es : List Entry}
    (h : List.Forall₂ (EntryRep nodes heap) l es) {π : Place} {o : Outcome}
    (hm : Memo.ofEntries es π = some o) : ∃ f0, FrameRep nodes heap f0 π.frame := by
  induction h with
  | nil => simp [s1_ofEntries_nil] at hm
  | @cons e x l' es' hx _ ih =>
    rw [s1_ofEntries_cons] at hm
    by_cases hp : x.place = π
    · subst hp
      exact ⟨_, hx.1.1⟩
    · simp only [hp, ↓reduceIte] at hm
      exact ih hm

theorem lb_elementPlaces_take_succ (op : Expr) (Φ : Frame) (ts : List Ir.Thunk) (e : Expr)
    (k : Nat) (hk : k < ts.length) :
    (elementPlaces op Φ ts e).take (k + 1) =
      (elementPlaces op Φ ts e).take k ++ [⟨Φ.extend op ts[k] (k + 1), e⟩] := by
  rw [List.take_add_one, lb_elementPlaces_get' op Φ ts e k hk]
  rfl

theorem lb_elementPlaces_length (op : Expr) (Φ : Frame) (ts : List Ir.Thunk) (e : Expr) :
    (elementPlaces op Φ ts e).length = ts.length := by
  simp [elementPlaces]

/-- The places of the elements split at the element `k`. -/
theorem lb_elementPlaces_split (op : Expr) (Φ : Frame) (ts : List Ir.Thunk) (e : Expr) (k : Nat)
    (hk : k < ts.length) :
    elementPlaces op Φ ts e = (elementPlaces op Φ ts e).take k ++
      (⟨Φ.extend op ts[k] (k + 1), e⟩ : Place) :: (elementPlaces op Φ ts e).drop (k + 1) := by
  have hl : k < (elementPlaces op Φ ts e).length := by rw [lb_elementPlaces_length]; exact hk
  conv_lhs => rw [← List.take_append_drop k (elementPlaces op Φ ts e)]
  rw [List.drop_eq_getElem_cons hl]
  have := lb_elementPlaces_get' op Φ ts e k hk
  rw [List.getElem?_eq_getElem hl] at this
  rw [Option.some.inj this]

/-- The thunk of the element `k` of a list and the place of `expr` in its frame, the first steps of
the loops over the elements (`body_stop`, `fill_elements`): three cells at
most, and none when the memo has an outcome of the place. -/
theorem lb_elem_place {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (v k expr : Usize)
    (Φ : Frame) (op xe : Expr) (x : Value) (ts' : List Ir.Thunk)
    (hmemo : MemoReads nodes heap memo es) (hwf : WfHeap nodes heap)
    (hprog : WfExprs nodes) (hroom : ListRoom heap)
    (hΦ : FrameRep nodes heap place.frame.val Φ)
    (hop : ExprRep nodes place.expr.val op) (hxe : ExprRep nodes expr.val xe)
    (hv : ValueRep nodes heap v.val x) (hts : x.asList? = some ts')
    (hn30 : ts'.length ≤ stepRoom) (hk : k.val < ts'.length) :
    ∃ t heap1 i q heap2, eval.cells.element heap v k = ok (t, heap1) ∧
      k + 1#usize = ok i ∧ i.val = k.val + 1 ∧
      eval.reads.element_place heap1 place.expr place.frame t i expr = ok (q, heap2) ∧
      Grew nodes heap heap2 3 ∧
      PlaceRep nodes heap2 q ⟨Φ.extend op ts'[k.val] (k.val + 1), xe⟩ ∧
      MemoReads nodes heap2 memo es ∧
      (Memo.ofEntries es ⟨Φ.extend op ts'[k.val] (k.val + 1), xe⟩ ≠ none →
        heap1 = heap ∧ heap2 = heap ∧ ThunkRep nodes heap t.val ts'[k.val]) := by
  have hlen2 : heap.cells.val.length + 2 < Usize.max := hroom.len 2 (by omega)
  obtain ⟨i, hri, hi⟩ : ∃ i, k + 1#usize = ok i ∧ i.val = k.val + 1 := by
    obtain ⟨i, h, h2⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    exact ⟨i, h, by simpa using h2⟩
  have hj1 : k.val + 1 < wordLimit := hi ▸ (WordRep.of_val i).2
  by_cases hm : Memo.ofEntries es ⟨Φ.extend op ts'[k.val] (k.val + 1), xe⟩ ≠ none
  · obtain ⟨o0, hm0⟩ := Option.ne_none_iff_exists'.mp hm
    obtain ⟨f0, hf0⟩ := lb_memo_frame hmemo.1.1 hm0
    obtain ⟨t0, ht0⟩ := frameRep_extend_thunk hf0
    obtain ⟨⟨t, heap1⟩, he1, hr1, htr⟩ :=
      spec_imp_exists (element_found heap v k x ts' hwf hv hts hk ⟨t0, ht0⟩)
    simp only at hr1 htr
    subst hr1
    obtain ⟨⟨q, heap2⟩, he2, hr2, hqr⟩ := spec_imp_exists
      (element_place_found heap1 place.expr place.frame t i expr Φ op ts'[k.val] (k.val + 1) xe
        hwf hprog hΦ hop htr ⟨hi, hj1⟩ hxe ⟨f0, hf0⟩)
    simp only at hr2 hqr
    subst hr2
    exact ⟨t, _, i, q, _, he1, hri, hi, he2, (Grew.refl hwf).mono (by omega), hqr, hmemo,
      fun _ => ⟨rfl, rfl, htr⟩⟩
  · obtain ⟨⟨t, heap1⟩, he1, hg1, htr⟩ :=
      spec_imp_exists (element_spec heap v k x ts' hwf hlen2 hv hts hk)
    simp only at hg1 htr
    have hΦ1 := Lemma.Link.HeapSpec.heapExtends_frame hg1.1 hΦ
    have hl1 : heap1.cells.val.length + 2 ≤ Usize.max := by
      have := hg1.2.2.1; have := hroom.len 4 (by omega); omega
    obtain ⟨⟨q, heap2⟩, he2, hg2, hqr⟩ := spec_imp_exists
      (element_place_spec heap1 place.expr place.frame t i expr Φ op ts'[k.val] (k.val + 1) xe
        hg1.2.1 hprog hl1 hΦ1 hop htr ⟨hi, hj1⟩ hxe)
    simp only at hg2 hqr
    exact ⟨t, heap1, i, q, heap2, he1, hri, hi, he2, (hg1.trans hg2).mono (by omega), hqr,
      Lists.memoReadsMono (HeapSpec.heapExtends_trans hg1.1 hg2.1) hmemo,
      fun h => absurd h hm⟩

/-- Selection and binding in the ordinary row walk. -/
theorem direct_body {h h₁ h₂ : eval.heap.Heap} {p q : eval.outcome.Place}
    {v k t i e : Usize} (pick : eval.cells.element h v k = ok (t,h₁))
    (inc : k + 1#usize = ok i)
    (bound : eval.reads.element_place h₁ p.expr p.frame t i e = ok (q,h₂)) :
    eval.steps_lists.body_place directMap h p v k e () = ok (.Ok (q,i),h₂,()) := by
  unfold eval.reads.element_place at bound
  obtain ⟨⟨frame,dst⟩,call,eq⟩ := (HeapSpec.bind_eq_ok ..).mp bound
  cases ok_injective eq
  simp [eval.steps_lists.body_place,direct_element pick,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,inc,
    plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer.bind,call]

/-- What `body_stop` without a deciding Boolean gives, from the element `k0`: no element from there on whose place has no
outcome (and the heap is unchanged), or the first such element `k`, its place `q`, and the places of
the elements from `k0` up to `k` have outcomes. -/
def FirstMissingPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (es : List Entry)
    (op : Expr) (Φ : Frame) (ts' : List Ir.Thunk) (xe : Expr) (k0 : Nat) (n : Usize) :
    core.result.Result Usize (eval.outcome.Place × Usize) × eval.heap.Heap → Prop
  | (.Ok stop, h2) => stop = n ∧ h2 = heap ∧ ∀ j (hj : j < ts'.length), k0 ≤ j →
      Memo.ofEntries es ⟨Φ.extend op ts'[j] (j + 1), xe⟩ ≠ none
  | (.Err (q, k), h2) => Grew nodes heap h2 3 ∧ k0 ≤ k.val ∧ ∃ hk : k.val < ts'.length,
      PlaceRep nodes h2 q ⟨Φ.extend op ts'[k.val] (k.val + 1), xe⟩ ∧
      Memo.ofEntries es ⟨Φ.extend op ts'[k.val] (k.val + 1), xe⟩ = none ∧
      ∀ j (hj : j < ts'.length), k0 ≤ j → j < k.val →
        Memo.ofEntries es ⟨Φ.extend op ts'[j] (j + 1), xe⟩ ≠ none

/-- The loop `body_stop` without a deciding Boolean, from the element `k0` (any cursor). -/
theorem lb_first_missing_loop_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place)
    (list : eval.steps_lists.ListAt) (body : eval.steps_lists.Body)
    (Φ : Frame) (op xe : Expr) (x : Value) (ts' : List Ir.Thunk)
    (hmemo : MemoReads nodes heap memo es) (hwf : WfHeap nodes heap)
    (hprog : WfExprs nodes) (hroom : ListRoom heap)
    (hΦ : FrameRep nodes heap place.frame.val Φ)
    (hop : ExprRep nodes place.expr.val op) (hxe : ExprRep nodes body.expr.val xe)
    (hv : ValueRep nodes heap list.v.val x) (hts : x.asList? = some ts')
    (hn : list.n.val = ts'.length) (hn30 : ts'.length ≤ stepRoom) (k0 : Usize) :
    eval.steps_lists.body_stop_loop directMap heap memo place list () body none k0 ⦃ r =>
      ∃ s dst, r = (.Ok s,dst,()) ∧ FirstMissingPost nodes heap es op Φ ts' xe k0.val list.n (s,dst) ⦄ := by
  unfold eval.steps_lists.body_stop_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Unit × Option Bool × Usize) => list.n.val - q.2.2.2.val)
    (inv := fun q => q.1 = heap ∧ q.2.2.1 = none ∧ k0.val ≤ q.2.2.2.val ∧ ∀ j (hj : j < ts'.length), k0.val ≤ j →
      j < q.2.2.2.val → Memo.ofEntries es ⟨Φ.extend op ts'[j] (j + 1), xe⟩ ≠ none)
  · rintro ⟨hp, _, flag,k⟩ ⟨hh, rfl,hk0, hpre⟩
    simp only at hh hk0 hpre ⊢
    subst hh
    unfold eval.steps_lists.body_stop_loop.body
    by_cases hlt : ¬ k ≥ list.n
    · have hk : k.val < ts'.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨t, heap1, i, q, heap2, he1, hri, hi, he2, hg, hqr, hm2, hsame⟩ :=
        lb_elem_place hp memo es place list.v k body.expr Φ op xe x ts' hmemo hwf hprog hroom hΦ hop
          hxe hv hts hn30 hk
      obtain ⟨og, hrg, hog⟩ := spec_imp_exists (s1_get_spec hg.2.1 hprog hm2 hqr)
      simp only [direct_body (p := place) he1 hri he2, hrg, Std.bind_ok, uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      cases hM : Memo.ofEntries es ⟨Φ.extend op ts'[k.val] (k.val + 1), xe⟩ with
      | none =>
        rw [hM] at hog
        cases og with
        | some o1 => exact hog.elim
        | none =>
          simp only [spec_ok]
          exact ⟨_,_,rfl,hg, hk0, hk, hqr, hM, hpre⟩
      | some o0 =>
        rw [hM] at hog
        cases og with
        | none => exact hog.elim
        | some o1 =>
          obtain ⟨-, hh2, -⟩ := hsame (by rw [hM]; simp)
          subst hh2
          simp only [spec_ok]
          refine ⟨⟨trivial, trivial, by omega, ?_⟩, by scalar_tac⟩
          intro j hj hkj hji
          by_cases hjk : j < k.val
          · exact hpre j hj hkj hjk
          · have : j = k.val := by omega
            subst this
            rw [hM]; simp
    · have done : k ≥ list.n := not_not.mp hlt
      simp only [done, ↓reduceIte, spec_ok]
      refine ⟨_,_,rfl,rfl,rfl, fun j hj hkj => hpre j hj hkj ?_⟩
      have : ¬ k.val < list.n.val := by scalar_tac
      omega
  · exact ⟨rfl,rfl, le_refl _, fun j _ h1 h2 => absurd h2 (by simp only at h2; omega)⟩

/-- What the loop `fill_elements` gives, for its first `m` elements. -/
def ElemReadsPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (es : List Entry)
    (op : Expr) (Φ : Frame) (ts' : List Ir.Thunk) (xe : Expr) (m : Nat) (keep : Bool) (pre : List Place) :
    ((alloc.vec.Vec Usize × alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec eval.outcome.Outcome) ×
      eval.heap.Heap) → Prop
  | ((ts, places, os), h2) => h2 = heap ∧
      List.Forall₂ (ThunkRep nodes heap) (ids ts) (if keep then ts'.take m else []) ∧
      List.Forall₂ (PlaceRep nodes heap) places.val (pre ++ (elementPlaces op Φ ts' xe).take m) ∧
      ∃ os', List.Forall₂ (OutcomeRep nodes heap) os.val os' ∧
        Gets (Memo.ofEntries es) ((elementPlaces op Φ ts' xe).take m) os'

/-- The loop `fill_elements`, over the first `n` elements of a list whose places all have outcomes:
the heap is unchanged. -/
theorem lb_fill_elements_loop_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (v n expr : Usize)
    (Φ : Frame) (op xe : Expr) (x : Value) (ts' : List Ir.Thunk)
    (hmemo : MemoReads nodes heap memo es) (hwf : WfHeap nodes heap)
    (hprog : WfExprs nodes) (hroom : ListRoom heap)
    (hΦ : FrameRep nodes heap place.frame.val Φ)
    (hop : ExprRep nodes place.expr.val op) (hxe : ExprRep nodes expr.val xe)
    (hv : ValueRep nodes heap v.val x) (hts : x.asList? = some ts')
    (hn : n.val ≤ ts'.length) (hn30 : ts'.length ≤ stepRoom)
    (hall : ∀ j (hj : j < ts'.length), j < n.val →
      Memo.ofEntries es ⟨Φ.extend op ts'[j] (j + 1), xe⟩ ≠ none)
    (keep : Bool) (pre : List Place) (prefixRead : pre.length ≤ 1)
    (ts : alloc.vec.Vec Usize) (places : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (k : Usize) (hk : k.val ≤ n.val)
    (hts_k : List.Forall₂ (ThunkRep nodes heap) (ids ts) (if keep then ts'.take k.val else []))
    (hpl_k : List.Forall₂ (PlaceRep nodes heap) places.val
      (pre ++ (elementPlaces op Φ ts' xe).take k.val))
    (hos_k : ∃ os', List.Forall₂ (OutcomeRep nodes heap) os.val os' ∧
      Gets (Memo.ofEntries es) ((elementPlaces op Φ ts' xe).take k.val) os') :
    eval.steps_lists.fill_elements_loop heap memo place { v, n } expr keep ts places os k ⦃ r =>
      ElemReadsPost nodes heap es op Φ ts' xe n.val keep pre ((r.2.1, r.2.2.1, r.2.2.2), r.1) ⦄ := by
  unfold eval.steps_lists.fill_elements_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × alloc.vec.Vec eval.outcome.Place ×
      alloc.vec.Vec eval.outcome.Outcome × Usize) => n.val - q.2.2.2.2.val)
    (inv := fun q => q.2.2.2.2.val ≤ n.val ∧ q.1 = heap ∧
      List.Forall₂ (ThunkRep nodes heap) (ids q.2.1) (if keep then ts'.take q.2.2.2.2.val else []) ∧
      List.Forall₂ (PlaceRep nodes heap) q.2.2.1.val
        (pre ++ (elementPlaces op Φ ts' xe).take q.2.2.2.2.val) ∧
      ∃ os', List.Forall₂ (OutcomeRep nodes heap) q.2.2.2.1.val os' ∧
        Gets (Memo.ofEntries es) ((elementPlaces op Φ ts' xe).take q.2.2.2.2.val) os')
  · rintro ⟨hp, tc, pl, oc, j⟩ ⟨hj, hh, hc, hpc, hoc⟩
    simp only at hj hh hc hpc hoc ⊢
    have hh' := hh.symm
    subst hh'
    unfold eval.steps_lists.fill_elements_loop.body
    by_cases hlt : j < n
    · have hjn : j.val < n.val := by scalar_tac
      have hlt' : j.val < ts'.length := by omega
      simp only [hlt, ↓reduceIte]
      obtain ⟨oa, hoa, hga⟩ := hoc
      have hocl : oc.val.length = j.val := by
        have h1 := hoa.length_eq
        have h2 := Lemma.Ir.Gets.length_eq hga
        simp only [List.length_take, lb_elementPlaces_length] at h2
        omega
      have htcl : tc.val.length ≤ j.val := by
        have h1 := hc.length_eq
        split at h1 <;> simp only [ids, List.length_map, List.length_take, List.length_nil] at h1 <;> omega
      have hplcl : pl.val.length = pre.length + j.val := by
        have h1 := hpc.length_eq
        simp only [List.length_append, List.length_take, lb_elementPlaces_length] at h1
        omega
      have hmax : j.val + 1 < Usize.max := by
        have : n.val ≤ stepRoom := by omega
        scalar_tac
      have hmj := hall j.val hlt' hjn
      obtain ⟨o0, hm⟩ := Option.ne_none_iff_exists'.mp hmj
      obtain ⟨t, heap1, i, q, heap2, he1, hri, hi, he2, hg, hqr, hm2, hsame⟩ :=
        lb_elem_place heap memo es place v j expr Φ op xe x ts' hmemo hwf hprog hroom hΦ hop
          hxe hv hts hn30 hlt'
      obtain ⟨hh1, hh2, htr⟩ := hsame hmj
      subst heap1 heap2
      obtain ⟨og, hrg, hog⟩ := spec_imp_exists (s1_get_spec hwf hprog hm2 hqr)
      rw [hm] at hog
      simp only [he1, hri, he2, hrg, Std.bind_ok, uncurry]
      cases og with
      | none => exact hog.elim
      | some o1 =>
        simp only []
        have hl1 : oc.val.length < Usize.max := by rw [hocl]; omega
        step as ⟨os1, hos1⟩
        have hl2 : tc.val.length < Usize.max := by omega
        have hsave : (if keep then alloc.vec.Vec.push tc t else ok tc) ⦃ next =>
            List.Forall₂ (ThunkRep nodes heap) (ids next)
              (if keep then ts'.take (j.val + 1) else []) ⦄ := by
          cases keep
          · simpa using hc
          · simp only [↓reduceIte] at hc ⊢
            step as ⟨ts1, hts1⟩
            rw [List.take_add_one, List.getElem?_eq_getElem hlt']
            simp only [Option.toList_some]
            have hids : ids ts1 = ids tc ++ [t.val] := by simp [ids, hts1]
            rw [hids]
            exact Lemma.Ir.AbsStep.f2_append_one hc htr
        obtain ⟨ts1,save,hts1⟩ := spec_imp_exists hsave
        simp only [save, Std.bind_ok]
        have hl3 : pl.val.length < Usize.max := by rw [hplcl]; omega
        step as ⟨pl1, hpl1⟩
        refine ⟨by omega, ?_, ?_, ⟨oa ++ [o0], ?_, ?_⟩, by omega⟩
        · rw [hi]; exact hts1
        · rw [hi, lb_elementPlaces_take_succ op Φ ts' xe j.val hlt', hpl1, ← List.append_assoc]
          exact Lemma.Ir.AbsStep.f2_append_one hpc (by simpa using hqr)
        · rw [hos1]
          exact List.rel_append hoa (.cons hog .nil)
        · rw [hi, lb_elementPlaces_take_succ op Φ ts' xe j.val hlt']
          exact s1_gets_snoc hga hm
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hnn : ¬ j.val < n.val := by scalar_tac
      have hjn : j.val = n.val := by omega
      rw [hjn] at hc hpc hoc
      exact ⟨rfl, hc, hpc, hoc⟩
  · exact ⟨hk, rfl, hts_k, hpl_k, hos_k⟩

end Lemma.Link.Lists
