module
public import Proofs.Steps.GivenReadsSpecs
public import Proofs.Steps.GivenCopy
public import Proofs.Steps.GivenOps
public import Proofs.Steps.GivenArg
public import Proofs.Steps.GivenWalk
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.ListsSrcFun
public import Proofs.CommonRust

/-! What the proof of `reads_amount` takes from the functions it calls and from the
heap, and the small facts about `PathRead`, `PathsReadW` and `Gets` that it uses.

`GvPathReadGrow` is the growth of the heap that `path_read` causes: the Link statement
`Helper.pathRead` says that the heap is extended and well formed, not by how many cells, and not
that its cells are small. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `path_read` of a known path that is read adds at most one cell (the value of the instance, or
the frame of the member of a list that may yet be given), and the cells stay small. It gives the
places that are known to be read on the path, and at most one more. -/
def GvPathReadGrow : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (kp : eval.given.KnownPath) (k : Key),
    StepEnvCore ctx heap c memo es → PendingOk c (Memo.ofEntries es) →
    KnownPathRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) True kp k →
    (c.PathMade k ∨ c.PathPending k) → heap.cells.val.length + 2 ≤ Usize.max →
    kp.reads.val.length < Usize.max → CellsSmall heap →
    ∀ r heap', eval.given.path_read ctx heap memo kp = .ok (r, heap') →
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧ CellsSmall heap' ∧
        ∀ rs o, r = .Ok (rs, o) → rs.val.length ≤ kp.reads.val.length + 1

/-- `size_places` keeps the cells small: it adds places and frames with no binder (the premises are
those of `GvSizePlaces`). -/
def GvSizeSmall : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (names : Slice (Usize × Usize)) (os : Slice eval.outcome.Outcome) (os' : List Outcome),
    GvPure ctx heap c →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os' →
    ∀ nl : List (Nat × Nat), List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) =>
        NatRep p.1 q.1 ∧ NatRep p.2 q.2) names.val nl →
      (∀ q ∈ nl, ∃ (i : Nat) (mU uU : Usize),
        ctx.program.exprs.nodes.val[i]? = some (ir.program.Node.SizeOf mU uU) ∧ NatRep mU q.1 ∧
          NatRep uU q.2) →
      heap.cells.val.length + names.val.length < Usize.max →
      ∀ (r : alloc.vec.Vec eval.outcome.Place) (heap' : eval.heap.Heap),
        eval.units.size_places ctx heap names os = .ok (r, heap') → CellsSmall heap'

/-- What is known of a path, in a heap that extends the heap. -/
theorem ga_knownPathRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap} {c : Ctx}
    {M : Memo} {F : Prop} {kp : eval.given.KnownPath} {k : Key} (hext : HeapExtends heap heap')
    (h : KnownPathRep nodes heap c M F kp k) : KnownPathRep nodes heap' c M F kp k := by
  obtain ⟨hp, hc, hs, hf⟩ := h
  refine ⟨gv_pathRep_ext hext hp, ?_, hs, fun hF => ?_⟩
  · cases hcl : kp.class with
    | Made => rw [hcl] at hc; exact hc
    | Wrong => rw [hcl] at hc; exact hc
    | Pending b lb =>
      rw [hcl] at hc
      obtain ⟨q', l, j, rest, hb, hrest⟩ := hc
      exact ⟨q', l, j, rest, gv_pathRep_ext hext hb, hrest⟩
  · have hf' := hf hF
    cases hcl : kp.class with
    | Made =>
      rw [hcl] at hf'
      obtain ⟨j, i, rs, hj, hat, hi, hrs⟩ := hf'
      exact ⟨j, i, rs, hj, hat, gv_instanceRep_ext hext hi, gv_placesRep_ext hext hrs⟩
    | Wrong => trivial
    | Pending b lb =>
      rw [hcl] at hf'
      obtain ⟨j, q', i, rs, hj, hb, hat, hi, hrs⟩ := hf'
      exact ⟨j, q', i, rs, hj, gv_pathRep_ext hext hb, hat, gv_instanceRep_ext hext hi,
        gv_placesRep_ext hext hrs⟩

/-- The environment of a rule, in a heap that extends the heap and is well formed. -/
theorem ga_stepEnv_ext {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (hext : HeapExtends heap heap') (hwf : WfHeap ctx.program.exprs.nodes.val heap') :
    StepEnvCore ctx heap' c memo es := by
  obtain ⟨⟨hP, hAnn, hReq, hSizes⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  refine ⟨⟨hP, hAnn, gv_requestRep_ext hext hReq, hSizes⟩, ⟨hWP, hWA, hwf, ?_, hT⟩, hRepr, hδ, hSet,
    gv_memoRep_ext hext hMemo, hAns⟩
  obtain ⟨h1, h2⟩ := hWR
  refine ⟨h1, fun e he => ?_⟩
  obtain ⟨a, b⟩ := h2 e he
  have : heap.cells.val.length ≤ heap'.cells.val.length := hext.length_le
  exact ⟨by omega, b⟩

theorem ga_frameRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {i : Nat} {Φ : Frame} (hext : HeapExtends heap heap') (h : FrameRep nodes heap i Φ) :
    FrameRep nodes heap' i Φ := Lemma.Link.HeapSpec.heapExtends_frame hext h

theorem ga_supRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {s : eval.given.Sup} {Φ : Frame} {I : Instance} {l : Nat} {T : Ty} (hext : HeapExtends heap heap')
    (h : SupRep nodes heap s Φ I l T) : SupRep nodes heap' s Φ I l T :=
  ⟨ga_frameRep_ext hext h.1, gv_instanceRep_ext hext h.2.1, h.2.2⟩

theorem ga_outcomesRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {a : List eval.outcome.Outcome} {b : List Outcome} (hext : HeapExtends heap heap')
    (h : List.Forall₂ (OutcomeRep nodes heap) a b) : List.Forall₂ (OutcomeRep nodes heap') a b :=
  h.imp fun _ _ h => gv_outcomeRep_ext hext h

/-- `GvPure` from the environment of a rule. -/
theorem ga_pure {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (hcs : CellsSmall heap) : GvPure ctx heap c :=
  ⟨hE.1.1, hE.2.1.1, hE.2.1.2.2.1, hE.2.2.2.1, hcs, hE.2.1.2.2.2.2⟩

end Lemma.Link

namespace Lemma.Ir

open Lemma.Link

/-! ## `PathRead`, `PathsReadW`, `Gets` -/

theorem PathRead.in_memo {c : Ctx} {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) : ∀ r ∈ rs, M r ≠ none := by
  cases h with
  | inst h hm => exact h.in_memo
  | missing hi hm hD hmm hg hb hr hq h =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hi.in_memo x hx
    · simp at hx; subst hx; simp [h]

theorem PathsReadW.in_memo {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rr : List Place} (h : PathsReadW c M w ks os rr) : ∀ r ∈ rr, M r ≠ none := by
  induction h with
  | nil => simp
  | read hok h hr ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.in_memo x hx
    · exact ih x hx
  | wrong hw hr ih => exact ih

theorem PathsReadW.snoc_read {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rr : List Place} (h : PathsReadW c M w ks os rr) {q : Key} {o : Outcome} {r : List Place}
    (hok : c.PathMade q ∨ c.PathPending q) (hp : PathRead c M q o r) :
    PathsReadW c M w (ks ++ [q]) (os ++ [o]) (rr ++ r) := by
  induction h with
  | nil => simpa using PathsReadW.read hok hp PathsReadW.nil
  | read hok' h' hr ih =>
    have := PathsReadW.read hok' h' ih
    simpa using this
  | wrong hw hr ih => exact PathsReadW.wrong hw ih

theorem PathsReadW.snoc_wrong {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rr : List Place} (h : PathsReadW c M w ks os rr) {q : Key}
    (hw : ¬ (c.PathMade q ∨ c.PathPending q)) :
    PathsReadW c M w (ks ++ [q]) (os ++ [w]) rr := by
  induction h with
  | nil => simpa using PathsReadW.wrong hw PathsReadW.nil
  | read hok' h' hr ih => exact PathsReadW.read hok' h' ih
  | wrong hw' hr ih => exact PathsReadW.wrong hw' ih

end Lemma.Ir
