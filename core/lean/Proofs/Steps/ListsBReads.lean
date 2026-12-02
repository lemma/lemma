module
public import Proofs.Steps.ListsFound
public import Proofs.Steps.ListsOperand
public import Proofs.Steps.PureGets
public import Proofs.Steps.ListsBKeep

/-! Package S3 part B: the loop `element_reads` of `core/src/eval/steps_lists.rs`: the elements of a
list with the outcomes at the places of an expression in their frames, in order, up to the first
place that the memo has no outcome of (Lean `elementPlaces` and `Gets`). The heap is unchanged while
the places have an outcome (the frame of an element that the memo has is in the heap, so interning
finds it), and a place without an outcome costs at most three cells. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem lb_memoMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    {memo : eval.outcome.Memo} {es : List Entry} (hp : cs <+: cs')
    (h : MemoRep nodes cs memo es) : MemoRep nodes cs' memo es :=
  h.imp fun _ _ hr => ⟨placeMono hp hr.1, outcomeMono hp hr.2.1, placesMono hp hr.2.2⟩

/-- A place that has an outcome in the memo has its frame in the heap. -/
theorem lb_memo_frame {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    {l : List eval.outcome.Entry} {es : List Entry}
    (h : List.Forall₂ (EntryRep nodes cs) l es) {π : Place} {o : Outcome}
    (hm : Memo.ofEntries es π = some o) : ∃ f0, FrameRep nodes cs f0 π.frame := by
  induction h with
  | nil => simp [s1_ofEntries_nil] at hm
  | @cons e x l' es' hx _ ih =>
    rw [s1_ofEntries_cons] at hm
    by_cases hp : x.place = π
    · subst hp
      exact ⟨_, hx.1.1⟩
    · simp only [hp, ↓reduceIte] at hm
      exact ih hm

theorem lb_elementPlaces_get (op : Expr) (Φ : Frame) (ts : List Ir.Thunk) (e : Expr) (k : Nat)
    (hk : k < ts.length) :
    (elementPlaces op Φ ts e)[k]? = some ⟨Φ.extend op ts[k] (k + 1), e⟩ := by
  simp [elementPlaces, List.getElem?_mapIdx, List.getElem?_eq_getElem hk]

theorem lb_elementPlaces_take_succ (op : Expr) (Φ : Frame) (ts : List Ir.Thunk) (e : Expr)
    (k : Nat) (hk : k < ts.length) :
    (elementPlaces op Φ ts e).take (k + 1) =
      (elementPlaces op Φ ts e).take k ++ [⟨Φ.extend op ts[k] (k + 1), e⟩] := by
  rw [List.take_add_one, lb_elementPlaces_get op Φ ts e k hk]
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
  have := lb_elementPlaces_get op Φ ts e k hk
  rw [List.getElem?_eq_getElem hl] at this
  rw [Option.some.inj this]

/-- What the loop `element_reads` gives. -/
def ElemReadsPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (es : List Entry)
    (op : Expr) (Φ : Frame) (ts' : List Ir.Thunk) (xe : Expr) :
    eval.steps_lists.Elements × eval.heap.Heap → Prop
  | (.Got ts places os, h2) => h2 = heap ∧
      List.Forall₂ (ThunkRep nodes heap.cells.val) (ids ts) ts' ∧
      List.Forall₂ (PlaceRep nodes heap.cells.val) places.val (elementPlaces op Φ ts' xe) ∧
      ∃ os', List.Forall₂ (OutcomeRep nodes heap.cells.val) os.val os' ∧
        Gets (Memo.ofEntries es) (elementPlaces op Φ ts' xe) os'
  | (.Need q, h2) => Grew nodes heap h2 3 ∧
      ∃ j, ∃ hj : j < ts'.length,
        PlaceRep nodes h2.cells.val q ⟨Φ.extend op ts'[j] (j + 1), xe⟩ ∧
        Memo.ofEntries es ⟨Φ.extend op ts'[j] (j + 1), xe⟩ = none ∧
        ∃ os', Gets (Memo.ofEntries es) ((elementPlaces op Φ ts' xe).take j) os'

theorem lb_element_reads_loop_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (v n expr : Usize)
    (Φ : Frame) (op xe : Expr) (x : Value) (ts' : List Ir.Thunk)
    (hmemo : MemoRep nodes heap.cells.val memo es) (hwf : WfHeap nodes heap.cells.val)
    (hprog : WfExprs nodes) (hroom : ListRoom heap)
    (hΦ : FrameRep nodes heap.cells.val place.frame.val Φ)
    (hop : ExprRep nodes place.expr.val op) (hxe : ExprRep nodes expr.val xe)
    (hv : ValueRep nodes heap.cells.val v.val x) (hts : x.asList? = some ts')
    (hn : n.val = ts'.length) (hn30 : ts'.length ≤ 2 ^ 30)
    (ts : alloc.vec.Vec Usize) (places : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (k : Usize) (hk : k.val ≤ n.val)
    (hts_k : List.Forall₂ (ThunkRep nodes heap.cells.val) (ids ts) (ts'.take k.val))
    (hpl_k : List.Forall₂ (PlaceRep nodes heap.cells.val) places.val
      ((elementPlaces op Φ ts' xe).take k.val))
    (hos_k : ∃ os', List.Forall₂ (OutcomeRep nodes heap.cells.val) os.val os' ∧
      Gets (Memo.ofEntries es) ((elementPlaces op Φ ts' xe).take k.val) os') :
    eval.steps_lists.element_reads_loop heap memo place v n expr ts places os k ⦃ r =>
      ElemReadsPost nodes heap es op Φ ts' xe r ⦄ := by
  have hlen2 : heap.cells.val.length + 2 < Usize.max := hroom.len 2 (by omega)
  have hlen1 : heap.cells.val.length < Usize.max := hroom.len 0 (by omega)
  have hlen3 : heap.cells.val.length + 3 < Usize.max := hroom.len 3 (by omega)
  have hcap : ∀ i bs o, heap.cells.val[place.frame.val]? = some (.Frame i bs o) →
      bs.val.length < Usize.max := by
    intro i bs o h
    have := hroom.frame h
    omega
  unfold eval.steps_lists.element_reads_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × alloc.vec.Vec eval.outcome.Place ×
      alloc.vec.Vec eval.outcome.Outcome × Usize) => n.val - q.2.2.2.2.val)
    (inv := fun q => q.2.2.2.2.val ≤ n.val ∧ q.1 = heap ∧
      List.Forall₂ (ThunkRep nodes heap.cells.val) (ids q.2.1) (ts'.take q.2.2.2.2.val) ∧
      List.Forall₂ (PlaceRep nodes heap.cells.val) q.2.2.1.val
        ((elementPlaces op Φ ts' xe).take q.2.2.2.2.val) ∧
      ∃ os', List.Forall₂ (OutcomeRep nodes heap.cells.val) q.2.2.2.1.val os' ∧
        Gets (Memo.ofEntries es) ((elementPlaces op Φ ts' xe).take q.2.2.2.2.val) os')
  · rintro ⟨hp, tc, pl, oc, j⟩ ⟨hj, hh, hc, hpc, hoc⟩
    simp only at hj hh hc hpc hoc ⊢
    have hh' := hh.symm
    subst hh'
    unfold eval.steps_lists.element_reads_loop.body
    by_cases hlt : j < n
    · have hjn : j.val < n.val := by scalar_tac
      have hlt' : j.val < ts'.length := by omega
      simp only [hlt, ↓reduceIte]
      have hjl : j.val < nameLimit := by
        have : nameLimit = 4294967296 := rfl
        omega
      have hj1 : j.val + 1 < nameLimit := by
        have : nameLimit = 4294967296 := rfl
        have := hn30
        omega
      obtain ⟨oa, hoa, hga⟩ := hoc
      have hocl : oc.val.length = j.val := by
        have h1 := hoa.length_eq
        have h2 := s1_gets_length hga
        simp only [List.length_take, lb_elementPlaces_length] at h2
        omega
      have htcl : tc.val.length = j.val := by
        have h1 := hc.length_eq
        simp only [ids, List.length_map, List.length_take] at h1
        omega
      have hplcl : pl.val.length = j.val := by
        have h1 := hpc.length_eq
        simp only [List.length_take, lb_elementPlaces_length] at h1
        omega
      have hmax : j.val + 1 < Usize.max := by
        have : n.val ≤ 2 ^ 30 := by omega
        scalar_tac
      cases hm : Memo.ofEntries es ⟨Φ.extend op ts'[j.val] (j.val + 1), xe⟩ with
      | some o0 =>
        obtain ⟨f0, hf0⟩ := lb_memo_frame hmemo hm
        obtain ⟨t0, ht0⟩ := frameRep_extend_thunk hf0
        have hel := element_found heap v j x ts' hwf hlen1 hv hts hlt' ⟨t0, ht0⟩
        step with hel as ⟨t, h1, hr1, htr⟩
        have hr1' := hr1.symm
        subst hr1'
        step as ⟨i, hi⟩
        have hep := element_place_found heap place.expr place.frame t i expr Φ op ts'[j.val]
          (j.val + 1) xe hwf hprog hlen1 hΦ hop htr ⟨hi, hj1⟩ hxe hcap ⟨f0, hf0⟩
        step with hep as ⟨q, h2, hr2, hqr⟩
        have hr2' := hr2.symm
        subst hr2'
        step with s1_get_spec hwf hprog hmemo hqr as ⟨o, ho⟩
        rw [hm] at ho
        cases o with
        | none => exact ho.elim
        | some o1 =>
          obtain ⟨o', hMo, hor⟩ : ∃ o', o' = o0 ∧ OutcomeRep nodes heap.cells.val o1 o' :=
            ⟨o0, rfl, ho⟩
          subst hMo
          step with s1_copy_outcome o1 as ⟨o2, ho2⟩
          subst ho2
          have hl1 : oc.val.length < Usize.max := by rw [hocl]; omega
          step as ⟨os1, hos1⟩
          have hl2 : tc.val.length < Usize.max := by rw [htcl]; omega
          step as ⟨ts1, hts1⟩
          have hl3 : pl.val.length < Usize.max := by rw [hplcl]; omega
          step as ⟨pl1, hpl1⟩
          have hit : i.val = j.val + 1 := hi
          refine ⟨by omega, ?_, ?_, ⟨oa ++ [o'], ?_, ?_⟩, by omega⟩
          · rw [hit, List.take_add_one, List.getElem?_eq_getElem hlt']
            simp only [Option.toList_some]
            have hids : ids ts1 = ids tc ++ [t.val] := by simp [ids, hts1]
            rw [hids]
            exact lb_forall₂_snoc hc (by simpa using htr)
          · rw [hit, lb_elementPlaces_take_succ op Φ ts' xe j.val hlt', hpl1]
            exact lb_forall₂_snoc hpc (by simpa using hqr)
          · rw [hos1]
            exact List.rel_append hoa (.cons hor .nil)
          · rw [hit, lb_elementPlaces_take_succ op Φ ts' xe j.val hlt']
            exact s1_gets_snoc hga hm
      | none =>
        have hel := element_spec heap v j x ts' hwf hlen2 hv hts hlt'
        step with hel as ⟨t, h1, hg1, htr⟩
        step as ⟨i, hi⟩
        have hΦ1 := frameMono hg1.1 hΦ
        have hcap1 := frame_cap_ext hΦ hg1.1 hcap
        have hl1 : h1.cells.val.length < Usize.max := by have := hg1.2.2.1; omega
        have hep := element_place_spec h1 place.expr place.frame t i expr Φ op ts'[j.val]
          (j.val + 1) xe hg1.2.1 hprog hl1 hΦ1 hop htr ⟨hi, hj1⟩ hxe hcap1
        step with hep as ⟨q, h2, hg2, hqr⟩
        have hmemo2 : MemoRep nodes h2.cells.val memo es := lb_memoMono (hg1.1.trans hg2.1) hmemo
        step with s1_get_spec hg2.2.1 hprog hmemo2 hqr as ⟨o, ho⟩
        cases o with
        | some o1 =>
          rw [hm] at ho
          exact ho.elim
        | none =>
          simp only [spec_ok]
          have hg3 : Grew nodes heap h2 3 := (hg1.trans hg2).mono (by omega)
          exact ⟨hg3, j.val, hlt', hqr, hm, oa, hga⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hnn : ¬ j.val < n.val := by scalar_tac
      have hjn : j.val = ts'.length := by omega
      rw [hjn, List.take_length] at hc
      rw [hjn, List.take_of_length_le (by rw [lb_elementPlaces_length])] at hpc hoc
      obtain ⟨oa, hoa, hga⟩ := hoc
      exact ⟨rfl, hc, hpc, oa, hoa, hga⟩
  · exact ⟨hk, rfl, hts_k, hpl_k, hos_k⟩

end Lemma.Link.Lists
