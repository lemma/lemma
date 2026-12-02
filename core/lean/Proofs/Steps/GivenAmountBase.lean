module
public import Proofs.Steps.GivenReadsSpecs
public import Proofs.Steps.GivenCopy
public import Proofs.Steps.GivenOps
public import Proofs.Steps.GivenArg
public import Proofs.Steps.GivenWalk
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.ListsSrcFun

/-! Package F2-C2: what the proof of `reads_amount` takes from the functions it calls and from the
heap, and the small facts about `PathRead`, `PathsReadW` and `Gets` that it uses.

`GvClassifyGrow` and `GvPathReadGrow` are the growth of the heap that `classify` and `path_read`
cause: the Link statements `Helper.classify` and `Helper.pathRead` say that the heap is extended and
well formed, not by how many cells, and not that its cells are small. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `classify` adds no cell: every prefix of a path of the heap is in the heap. -/
def GvClassifyGrow : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (q : Usize) (k : Key),
    StepEnvCore ctx heap c L memo es → PathRep heap.cells.val q.val k → CellsSmall heap →
    heap.cells.val.length + 8 * (k.length + 3) < Usize.max →
    ∀ cls heap', eval.given.classify ctx heap q = .ok (cls, heap') → heap' = heap

/-- `path_read` of a classified path that is read adds at most three cells for each part of the key
and three more, and the cells stay small. -/
def GvPathReadGrow : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (q : Usize) (k : Key)
    (cls : eval.given.PathClass),
    StepEnvCore ctx heap c L memo es → PathRep heap.cells.val q.val k →
    ClassRep c heap.cells.val cls k → (c.PathMade k ∨ c.PathPending k) → CellsSmall heap →
    heap.cells.val.length + 8 * (k.length + 3) < Usize.max →
    ∀ r heap', eval.given.path_read ctx heap memo q cls = .ok (r, heap') →
      heap'.cells.val.length ≤ heap.cells.val.length + 3 * k.length + 3 ∧ CellsSmall heap'

/-- `size_places` keeps the cells small: it adds places and frames with no binder (the premises are
those of `GvSizePlaces`). -/
def GvSizeSmall : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (names : Slice (Usize × Usize)) (os : Slice eval.outcome.Outcome) (os' : List Outcome),
    GvPure ctx heap c →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os' →
    ∀ nl : List (Nat × Nat), List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) =>
        NatRep p.1 q.1 ∧ NatRep p.2 q.2) names.val nl →
      (∀ q ∈ nl, ∃ (i : Nat) (mU uU : Usize),
        ctx.program.exprs.nodes.val[i]? = some (ir.program.Node.SizeOf mU uU) ∧ NatRep mU q.1 ∧
          NatRep uU q.2) →
      heap.cells.val.length + names.val.length < Usize.max →
      ∀ (r : alloc.vec.Vec eval.outcome.Place) (heap' : eval.heap.Heap),
        eval.units.size_places ctx heap names os = .ok (r, heap') → CellsSmall heap'

/-- The environment of a rule, in a heap that extends the heap and is well formed. -/
theorem ga_stepEnv_ext {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c L memo es)
    (hext : HeapExtends heap heap') (hwf : WfHeap ctx.program.exprs.nodes.val heap'.cells.val) :
    StepEnvCore ctx heap' c L memo es := by
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  refine ⟨⟨hP, hAnn, gv_requestRep_ext hext hReq⟩, ⟨hWP, hWA, hwf, ?_⟩, hRepr, hδ, hSet,
    gv_memoRep_ext hext hMemo, hAns⟩
  obtain ⟨h1, h2⟩ := hWR
  refine ⟨h1, fun e he => ?_⟩
  obtain ⟨a, b⟩ := h2 e he
  have : heap.cells.val.length ≤ heap'.cells.val.length := hext.length_le
  exact ⟨by omega, b⟩

theorem ga_frameRep_ext {nodes : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    {i : Nat} {Φ : Frame} (hext : cells <+: cells') (h : FrameRep nodes cells i Φ) :
    FrameRep nodes cells' i Φ := Lists.frameMono hext h

theorem ga_supRep_ext {nodes : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    {s : eval.given.Sup} {Φ : Frame} {I : Instance} {l : Nat} {T : Ty} (hext : cells <+: cells')
    (h : SupRep nodes cells s Φ I l T) : SupRep nodes cells' s Φ I l T :=
  ⟨ga_frameRep_ext hext h.1, gv_instanceRep_ext hext h.2.1, h.2.2⟩

theorem ga_outcomesRep_ext {nodes : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    {a : List eval.outcome.Outcome} {b : List Outcome} (hext : cells <+: cells')
    (h : List.Forall₂ (OutcomeRep nodes cells) a b) : List.Forall₂ (OutcomeRep nodes cells') a b :=
  h.imp fun _ _ h => gv_outcomeRep_ext hext h

/-- `GvPure` from the environment of a rule. -/
theorem ga_pure {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c L memo es)
    (hcs : CellsSmall heap) : GvPure ctx heap c :=
  ⟨hE.1.1, hE.2.1.1, hE.2.1.2.2.1, hE.2.2.2.1, hcs⟩

/-! ## `strict` without the room of the heap -/

theorem ga_sources_needed (heap : eval.heap.Heap) (vs : Slice Usize) {nodes : List ir.program.Node}
    {ss : List Source}
    (h : List.Forall₂ (SourceRep nodes heap.cells.val) (vs.val.map (·.val)) ss) :
    ∃ out, eval.outcomes.sources_needed heap vs = .ok out ∧
      List.Forall₂ (SourceRep nodes heap.cells.val) (ids out) (Sources.needed ss) := by
  have hs := s1_sources_by_finality heap vs (s1_srcs_of h) true
  obtain ⟨out, hout, hp⟩ := s1_spec_exists hs
  refine ⟨out, ?_, ?_⟩
  · unfold eval.outcomes.sources_needed
    exact hout
  · have := s1_srcs_ids hp
    simpa [Sources.needed, ids] using this

theorem ga_needed {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (os : Slice eval.outcome.Outcome) (os' : List Outcome) (henv : GvPure ctx heap c)
    (h : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os') :
    ∃ r, eval.outcomes.needed heap os = .ok r ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap.cells.val r (Outcome.needed os') := by
  obtain ⟨_, _, hwf, _⟩ := henv
  obtain ⟨all, hall, hsr⟩ := s1_spec_exists (s1_all_sources hwf os h)
  obtain ⟨out, hout, hids⟩ := ga_sources_needed heap (alloc.vec.Vec.deref all)
    (nodes := ctx.program.exprs.nodes.val) (by rw [s1_deref_val]; exact s1_srcs_ids hsr)
  have hv := s1_violation_of (nodes := ctx.program.exprs.nodes.val) (cells := heap.cells.val) out
    (ss := Sources.needed (Sources.dedup (os'.flatMap Outcome.sources)))
    (s1_srcs_of (by simpa [ids] using hids))
  obtain ⟨r, hr, hrr⟩ := s1_spec_exists hv
  refine ⟨r, ?_, hrr⟩
  unfold eval.outcomes.needed
  simp only [hall, hout, bind_ok]
  exact hr

theorem ga_strict {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (os : Slice eval.outcome.Outcome) (os' : List Outcome) (henv : GvPure ctx heap c)
    (h : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os') :
    ∃ r, eval.outcomes.strict heap os = .ok r ∧
      match r with
      | .Values vs => ∃ xs, os'.mapM Outcome.value? = some xs ∧
          List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs
      | .Violation o => ¬ os'.all Outcome.IsVal ∧
          OptOutcomeRep ctx.program.exprs.nodes.val heap.cells.val (some o) (Outcome.needed os') := by
  have henv' := henv
  unfold eval.outcomes.strict
  obtain ⟨b, hbk, hb⟩ := s1_spec_exists (s1_all_val os)
  rw [hbk]
  simp only [bind_ok]
  by_cases hbb : b = true
  · have hall : ∀ o ∈ os.val, S1IsVal o = true := hb.mp hbb
    simp only [hbb, ↓reduceIte]
    obtain ⟨values, hv, hvl⟩ := s1_spec_exists (s1_strict_loop os (alloc.vec.Vec.new Usize) 0#usize
      (by simp) (by simp [alloc.vec.Vec.new]) (by simpa using hall))
    refine ⟨.Values values, by rw [hv]; simp only [bind_ok], ?_⟩
    obtain ⟨xs, hxs, hrep⟩ := s1_vals_rep h hall
    refine ⟨xs, hxs, ?_⟩
    have : ids values = (os.val.filterMap S1ValOf).map (·.val) := by
      simp [ids, hvl, alloc.vec.Vec.new]
    rw [this]
    exact hrep
  · have hnot : ¬ (∀ o ∈ os.val, S1IsVal o = true) := fun h' => hbb (hb.mpr h')
    have hnot' : ¬ os'.all Outcome.IsVal = true := fun h' => hnot ((s1_isval_rep h).mpr h')
    have hex : ∃ o ∈ os', ¬ Outcome.IsVal o = true := by
      by_contra hcon
      apply hnot'
      simpa using hcon
    obtain ⟨o, ho⟩ := s1_needed_some os' hex
    obtain ⟨r, hr, hrr⟩ := ga_needed os os' henv' h
    simp only [hbb, Bool.false_eq_true, ↓reduceIte]
    rw [hr]
    cases r with
    | none => simp [OptOutcomeRep, ho] at hrr
    | some o1 =>
      simp only [bind_ok]
      exact ⟨.Violation o1, rfl, hnot', hrr⟩

end Lemma.Link

namespace Lemma.Ir

open Lemma.Link

/-! ## `PathRead`, `PathsReadW`, `Gets` -/

theorem InstanceAt.length_le {c : Ctx} {M : Memo} {q : Key} {I : Instance} {rs : List Place}
    (h : InstanceAt c M q I rs) : rs.length ≤ q.length := by
  induction h with
  | root hq => simp
  | app hi he h hp hq ih => subst hq; simp; omega
  | row hi hD hmm hm ht h hp hq ih =>
    subst hq
    have := Forces.length_le h
    simp; omega

theorem PathRead.length_le {c : Ctx} {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) : rs.length ≤ q.length := by
  cases h with
  | inst h hm => exact h.length_le
  | missing hi hm hD hmm hg hb hr hq h =>
    subst hq
    have := hi.length_le
    simp; omega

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

theorem PathsReadW.length_eq {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rr : List Place} (h : PathsReadW c M w ks os rr) : os.length = ks.length := by
  induction h with
  | nil => simp
  | read hok h hr ih => simp [ih]
  | wrong hw hr ih => simp [ih]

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

theorem Gets.in_memo {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ r ∈ ps, M r ≠ none := by
  induction h with
  | nil => simp
  | cons h hr ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [h]
    · exact ih x hx

theorem Gets.length_eq {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    os.length = ps.length := by
  induction h with
  | nil => simp
  | cons h hr ih => simp [ih]

/-- The outcomes that an extension has of places that the memo has are those of the memo. -/
theorem Gets.of_present {M M' : Memo} (hM : ∀ x v, M x = some v → M' x = some v)
    {ps : List Place} {os : List Outcome} (h : Gets M' ps os) (hp : ∀ r ∈ ps, M r ≠ none) :
    Gets M ps os := by
  induction h with
  | nil => exact .nil
  | @cons π ps o os h hr ih =>
    have hπ : M π ≠ none := hp π (by simp)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hπ
    have := hM _ _ hv
    rw [h] at this
    obtain rfl := Option.some.inj this
    exact .cons hv (ih fun r hr' => hp r (by simp [hr']))

theorem Gets.mono {M M' : Memo} (hM : ∀ x v, M x = some v → M' x = some v)
    {ps : List Place} {os : List Outcome} (h : Gets M ps os) : Gets M' ps os := by
  induction h with
  | nil => exact .nil
  | cons h hr ih => exact .cons (hM _ _ h) ih

end Lemma.Ir
