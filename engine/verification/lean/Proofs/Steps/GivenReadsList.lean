module
public import Proofs.Steps.GivenReadsRangeMain
public import Proofs.CommonRust

/-! The end of the reading of a list: the thunks of the values (`thunk_ready` for
each), the list value, and the outcome of the items as a strict operator. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- Each ID from a strict list result is interned as a ready thunk
before the list cell is made. The same trace can be checked in place. -/
inductive ReadyRun (nodes : List ir.program.Node) :
    eval.heap.Heap → List Usize → eval.heap.Heap → List Usize → Prop where
  | finish {h} : ReadyRun nodes h [] h []
  | next {h h' out v vs i ids} :
      eval.cells.thunk_ready h v = ok (i,h') → Lists.Grew nodes h h' 1 →
      ReadyRun nodes h' vs out ids → ReadyRun nodes h (v :: vs) out (i :: ids)

/-- The loop of the thunks of the values of a list: a ready thunk for each, in order. -/
theorem gvr_thunks_loop {nodes : List ir.program.Node} (vs : alloc.vec.Vec Usize)
    (xs : List Value) (heap0 : eval.heap.Heap) (hvs : List.Forall₂ (ValueRep nodes heap0) (ids vs) xs)
    (hroom : heap0.cells.val.length + vs.val.length < Usize.max)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (k : Usize) (hk : k.val ≤ vs.val.length)
    (hg : Lists.Grew nodes heap0 heap k.val)
    (hth : List.Forall₂ (ThunkRep nodes heap) (ids thunks)
      ((xs.take k.val).map Thunk.ready)) :
    eval.given.reads_top_loop0_loop1 heap vs thunks k ⦃ r =>
      Lists.Grew nodes heap0 r.1 vs.val.length ∧
      List.Forall₂ (ThunkRep nodes r.1) (ids r.2) (xs.map Thunk.ready) ∧
      ReadyRun nodes heap (vs.val.drop k.val) r.1 (r.2.val.drop k.val) ⦄ := by
  have hxl : xs.length = vs.val.length := by
    have := hvs.length_eq; simpa [ids] using this.symm
  unfold eval.given.reads_top_loop0_loop1 eval.given.reads_top_loop0_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) => vs.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ vs.val.length ∧ Lists.Grew nodes heap0 q.1 q.2.2.val ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1) ((xs.take q.2.2.val).map Thunk.ready) ∧
      k.val ≤ q.2.2.val ∧ ∀ out tail, ReadyRun nodes q.1 (vs.val.drop q.2.2.val) out tail →
        ReadyRun nodes heap (vs.val.drop k.val) out (q.2.1.val.drop k.val ++ tail))
  · rintro ⟨h1, th, j⟩ ⟨hj, hgj, hthj, start, earlier⟩
    simp only at hj hgj hthj start earlier ⊢
    by_cases hlt : j.val < vs.val.length
    · have hcmp : j < alloc.vec.Vec.len vs := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : vs.val[j.val]? = some vs.val[j.val] := List.getElem?_eq_getElem hlt
      rw [Lemma.Link.HeapSpec.vec_index_ok hx]
      simp only [bind_ok]
      have hjx : j.val < xs.length := by omega
      obtain ⟨xj, hxj⟩ : ∃ xj, xs[j.val]? = some xj := ⟨_, List.getElem?_eq_getElem hjx⟩
      have hvj : ValueRep nodes heap0 (vs.val[j.val]).val xj := by
        have := given_forall₂_getElem? hvs j.val
        have e1 : (ids vs)[j.val]? = some (vs.val[j.val]).val := by simp [ids, hx]
        rw [e1, hxj] at this
        exact this
      have hvj' := Lemma.Link.HeapSpec.heapExtends_value hgj.1 hvj
      obtain ⟨⟨i2, heap2⟩, h2, hg2, hth2⟩ := s1_spec_exists
        (Lists.thunk_ready_spec h1 vs.val[j.val] xj hgj.2.1
          (by have := hgj.2.2.1; omega) hvj')
      simp only at hg2 hth2
      rw [h2]
      simp only [bind_ok, uncurry]
      have hthl : th.val.length = j.val := by
        have := hthj.length_eq; simpa [ids, hjx.le, List.length_take] using this
      have hpush : th.val.length < Usize.max := by omega
      step as ⟨th1, hth1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, ?_, by omega, ?_, by omega⟩
      · have := hgj.trans hg2
        rw [hj1]; exact this
      · rw [hj1]
        have hT : xs.take (j.val + 1) = xs.take j.val ++ [xj] := by
          rw [List.take_add_one, hxj]; rfl
        rw [hT, List.map_append]
        have : ids th1 = ids th ++ [i2.val] := by simp [ids, hth1]
        rw [this]
        exact List.rel_append (hthj.imp fun _ _ h => Lemma.Link.HeapSpec.heapExtends_thunk hg2.1 h) (.cons hth2 .nil)
      · intro out tail more
        rw [hj1] at more
        rw [hth1, List.drop_append_of_le_length (by omega), List.append_assoc]
        apply earlier
        rw [List.drop_eq_getElem_cons hlt]
        exact .next h2 hg2 more
    · have hcmp : ¬ (j < alloc.vec.Vec.len vs) := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j.val = vs.val.length := by omega
      refine ⟨by rw [← this]; exact hgj, ?_, ?_⟩
      case refine_2 =>
        simpa using earlier h1 [] (by rw [this,List.drop_length]; exact .finish)
      have hxl' : xs.take j.val = xs := by
        rw [List.take_of_length_le]; omega
      rw [hxl'] at hthj
      exact hthj
  · have len : thunks.val.length = k.val := by
      have := hth.length_eq
      simpa [ids,List.length_take, hxl, hk] using this
    refine ⟨hk,hg,hth,le_rfl,?_⟩
    intro out tail more
    simpa [len] using more


/-- The end of the reading of a list, as the Rust has it. -/
def gvrListFin {γ : Type} (heap : eval.heap.Heap) (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) :
    Result (ControlFlow γ (eval.outcome.Stepped × eval.heap.Heap)) := do
  let (s1, heap2) ← eval.outcomes.strict heap (alloc.vec.Vec.deref os)
  match s1 with
  | eval.outcomes.Strict.Values vs =>
    let (heap3, thunks) ←
      eval.given.reads_top_loop0_loop1 heap2 vs (alloc.vec.Vec.new Usize) 0#usize
    let (i6, heap4) ← eval.cells.value_list heap3 thunks
    ok (done (eval.outcome.Stepped.Done reads (eval.outcome.Outcome.Val i6), heap4))
  | eval.outcomes.Strict.Violation o => ok (done (eval.outcome.Stepped.Done reads o, heap2))

theorem gvr_list_fin {γ : Type} {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap}
    (henv : GvPure ctx heap c) (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (hn : os.val.length ≤ stepRoom)
    (hroom : heap.cells.val.length + os.val.length + 1 < Usize.max) {os' : List Outcome}
    (hos : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os') :
    (gvrListFin (γ := γ) heap reads os) ⦃ r =>
      ∃ (st' : eval.outcome.Stepped) (heap2 : eval.heap.Heap) (o : eval.outcome.Outcome)
        (o' : Outcome), r = .done (st', heap2) ∧ st' = .Done reads o ∧ HeapExtends heap heap2 ∧
        WfHeap ctx.program.exprs.nodes.val heap2 ∧ CellsSmall heap2 ∧
        heap2.cells.val.length ≤ heap.cells.val.length + os.val.length + 1 ∧
        OutcomeRep ctx.program.exprs.nodes.val heap2 o o' ∧
        strict os' (fun vs => some (.val (.list (vs.map Thunk.ready)))) = some o' ⦄ := by
  unfold gvrListFin
  obtain ⟨r, heapS, hr, hgS, hpost⟩ := s1_spec_exists_pair (s1_strict henv.2.2.1 (by omega)
    (alloc.vec.Vec.deref os) (by rw [deref_val]; exact hos))
  simp only [hr, bind_ok, uncurry_apply_pair]
  obtain ⟨_, hWP, hwf, hδ, hcs, -⟩ := henv
  have hosl := hos.length_eq
  cases r with
  | Values vs =>
    have hSeq := s1_strict_values_heap hr
    subst heapS
    obtain ⟨xs, hxs, hvs⟩ := hpost
    have hxsl : xs.length = os'.length := s1_mapM_value_length hxs
    have hvl : vs.val.length = xs.length := by
      have := hvs.length_eq; simpa [ids] using this
    have hloop := gvr_thunks_loop vs xs heap hvs (by omega) heap (alloc.vec.Vec.new Usize) 0#usize
      (by simp) ⟨HeapSpec.heapExtends_refl _, hwf, by omega, id⟩ (by simp [ids, alloc.vec.Vec.new])
    obtain ⟨⟨heap1, thunks⟩, h1, hg1, hth, -⟩ := s1_spec_exists hloop
    simp only at hg1 hth
    dsimp only
    rw [h1]
    simp only [bind_ok, uncurry]
    have hthl : thunks.val.length ≤ stepRoom := by
      have := hth.length_eq; simp [ids] at this; omega
    obtain ⟨⟨i6, heap2⟩, h2, hg2, hval⟩ := s1_spec_exists
      (Lists.value_list_spec heap1 thunks (xs.map Thunk.ready) hg1.2.1
        (by have := hg1.2.2.1; omega) hthl hth)
    simp only at hg2 hval
    rw [h2]
    simp only [bind_ok, uncurry, spec_ok]
    refine ⟨_, heap2, .Val i6, .val (.list (xs.map Thunk.ready)), rfl, rfl, (HeapSpec.heapExtends_trans hg1.1 hg2.1), hg2.2.1,
      hg2.2.2.2 (hg1.2.2.2 hcs), by have := hg1.2.2.1; have := hg2.2.2.1; omega, .val hval, ?_⟩
    unfold strict
    simp [s1_mapM_all hxs, hxs]
  | Violation o =>
    obtain ⟨hn', hrep⟩ := hpost
    obtain ⟨hextS, hwfS, hlenS, hcsS⟩ := hgS
    cases ho' : Outcome.combined os' with
    | none => rw [ho'] at hrep; simp [OptOutcomeRep] at hrep
    | some o' =>
      rw [ho'] at hrep
      simp only [OptOutcomeRep] at hrep
      simp only [spec_ok]
      refine ⟨_, heapS, o, o', rfl, rfl, hextS, hwfS, hcsS hcs, by omega, hrep, ?_⟩
      unfold strict
      simp [hn', ho']

/-- `reads_elem` of an item that gave `Done` in the heap `heap0` (left as `heap1`) and the memo
`memo0` gives the same `Done` again, and leaves the heap unchanged, in a heap that extends `heap1` and a memo
whose entries extend those of `memo0`, both of the environment of a rule. -/
def GvReadsElemStable : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap0 heap1 heap : eval.heap.Heap) (c : Ctx)
    (memo0 memo : eval.outcome.Memo) (es0 es : List Entry) (known : eval.given.KnownPaths)
    (s : eval.given.Sup)
    (e : ir.syntax.Elem) (id : Usize) (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (E : Elem)
    (rv : ReqVal) (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome),
    StepEnvCore ctx heap0 c memo0 es0 → SizeNodes ctx c →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m) →
    SupRep ctx.program.exprs.nodes.val heap0 s Φ I l Tm → ElemRep e E →
    ReqValRep ctx.request.values.val heap0 id.val rv → GvDimElem E →
    eval.given.reads_elem ctx heap0 memo0 known s e id = ok (.Done rs o, heap1) →
    HeapExtends heap1 heap → StepEnvCore ctx heap c memo es →
    memo0.entries.val <+: memo.entries.val →
      eval.given.reads_elem ctx heap memo known s e id = ok (.Done rs o, heap)

end Lemma.Link
