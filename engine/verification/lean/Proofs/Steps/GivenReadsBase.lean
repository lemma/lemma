module
public import Proofs.Steps.GivenReadsSpecs
public import Proofs.Steps.GivenReadsPure
public import Proofs.Steps.GivenOps
public import Proofs.Steps.GivenCopy
public import Proofs.Steps.GivenArg
public import Proofs.Steps.ListsIntern
public import Proofs.Steps.ListsFrame

/-! What the readings of a supplied value share. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

theorem gvr_bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    exfalso
    cases i with
    | fail e =>
      have hk : k = PEmpty.elim := funext (fun x => nomatch x)
      subst hk
      rw [← Result.fail_eq_vis] at h
      simp at h
  | div =>
    exfalso
    have h' : Std.bind (Result.div : Result α) f = ok y := h
    rw [Std.bind_div] at h'
    simp at h'

/-- The pieces of the environment of a reading that the proofs use. -/
theorem gvr_env_parts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnvCore ctx heap c memo es) :
    ProgramRep ctx.program c.prog ∧ WfProgram ctx.program ∧
      WfHeap ctx.program.exprs.nodes.val heap ∧ c.δ = δRust ∧
      TablesRep ctx.program ctx.annotations ctx.tables := by
  obtain ⟨⟨hP, _, _⟩, ⟨hWP, _, hWH, _, hT⟩, _, hδ, _⟩ := h
  exact ⟨hP, hWP, hWH, hδ, hT⟩

/-- The environment of a rule, in a heap that extends the heap and is well formed. -/
theorem gvr_stepEnv_ext {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry}
    (hE : StepEnvCore ctx heap c memo es) (hext : HeapExtends heap heap')
    (hwf : WfHeap ctx.program.exprs.nodes.val heap') :
    StepEnvCore ctx heap' c memo es := by
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  refine ⟨⟨hP, hAnn, gv_requestRep_ext hext hReq⟩, ⟨hWP, hWA, hwf, ?_, hT⟩, hRepr, hδ, hSet,
    gv_memoRep_ext hext hMemo, hAns⟩
  obtain ⟨h1, h2⟩ := hWR
  refine ⟨h1, fun e he => ?_⟩
  obtain ⟨a, b⟩ := h2 e he
  have : heap.cells.val.length ≤ heap'.cells.val.length := hext.length_le
  exact ⟨by omega, b⟩

theorem gvr_supRep_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {s : eval.given.Sup} {Φ : Frame} {I : Instance} {l : Nat} {T : Ty} (hext : HeapExtends heap heap')
    (h : SupRep nodes heap s Φ I l T) : SupRep nodes heap' s Φ I l T :=
  ⟨Lists.frameMono hext h.1, Lists.instanceMono hext h.2.1, h.2.2⟩

/-- `wrong`: the violation `shape`, at most three new cells. -/
theorem gvr_wrong (hRaise : GvRaise) {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {s : eval.given.Sup} {Φ : Frame}
    {I : Instance} {l : Nat} {Tm : Ty} (hE : StepEnvCore ctx heap c memo es)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    (hroom : heap.cells.val.length + 3 < Usize.max) (hcs : CellsSmall heap) :
    ∃ (o : eval.outcome.Outcome) (heap' : eval.heap.Heap),
      eval.given.wrong ctx heap s = .ok (.Done (alloc.vec.Vec.new eval.outcome.Place) o, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 3 ∧
      CellsSmall heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      OutcomeRep ctx.program.exprs.nodes.val heap' o (c.raise Φ (.shape Tm)) := by
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  unfold eval.given.wrong
  rw [gvCopyTy_proof s.ty]
  simp only [bind_ok]
  obtain ⟨o, heap', hr, hext, hlen, hcs', hwf', ho⟩ :=
    hRaise ctx heap c s.frame Φ (.Shape s.ty) (.shape Tm) ⟨hP, hWP, hwf, hδ, hT⟩ hS.1
      (show TyRep s.ty Tm from hS.2.2.2.2.2) (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens]) hroom hcs
  rw [hr]
  simp only [bind_ok]
  exact ⟨o, heap', rfl, hext, hlen, hcs', hwf', ho⟩

/-- A reading that reads nothing and gives one outcome. -/
theorem rsf_const {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {es : List Entry}
    {Φ : Frame} {I : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal} {cells reads : Nat}
    {run : Result (eval.outcome.Stepped × eval.heap.Heap)} {o : eval.outcome.Outcome}
    {heap1 : eval.heap.Heap} {o0 : Outcome}
    (hrun : run = .ok (.Done (alloc.vec.Vec.new eval.outcome.Place) o, heap1))
    (hext : HeapExtends heap heap1) (hwf : WfHeap ctx.program.exprs.nodes.val heap1)
    (hsm : CellsSmall heap1) (hgrow : heap1.cells.val.length ≤ heap.cells.val.length + cells)
    (hrep : OutcomeRep ctx.program.exprs.nodes.val heap1 o o0)
    (hD : ReadsSup c (Memo.ofEntries es) Φ I l Tm T rv [] o0)
    (hU : ∀ (M' : Memo) rs' o', ReadsSup c M' Φ I l Tm T rv rs' o' → rs' = [] ∧ o' = o0) :
    ReadsSupAtF ctx heap c es Φ I l Tm T rv cells reads run := by
  have hdone : DoneRep ctx.program.exprs.nodes.val heap1
      (alloc.vec.Vec.new eval.outcome.Place) o [] o0 := ⟨by simp [alloc.vec.Vec.new], hrep⟩
  refine ⟨?_, ?_⟩
  · intro st heap' h
    rw [hrun] at h
    have h' := Result.ok_injective h
    injection h' with h1 h2
    subst h1 h2
    refine ⟨hext, hwf, hsm, hgrow, by simp [alloc.vec.Vec.new], ⟨_, _, hdone⟩, ?_⟩
    intro rs' o' hd
    obtain ⟨hr, ho⟩ := hd
    have hr0 : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1)
        ([] : List eval.outcome.Place) rs' := by simpa [alloc.vec.Vec.new] using hr
    have hr' : rs' = [] := List.forall₂_nil_left_iff.mp hr0
    have := Lists.outcomeFun hrep ho
    subst this hr'
    exact hD
  · intro M' rs' o' _ hs _
    obtain ⟨h1, h2⟩ := hU M' rs' o' hs
    subst h1 h2
    exact ⟨fun _ => ⟨_, _, heap1, hrun, hdone⟩, fun hn => absurd (by simp) hn⟩

/-- A value that has not the shape is read as the violation `shape`, and no otherwise. -/
theorem readsSup_unshaped {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome}
    (hn : ¬ Shape c I.definition l T rv) (h : ReadsSup c M Φ I l Tm T rv rs o) :
    rs = [] ∧ o = c.raise Φ (.shape Tm) := by
  cases h with
  | wrong _ => exact ⟨rfl, rfl⟩
  | bool => exact absurd Shape.boolean hn
  | num h => exact absurd (Shape.number h) hn
  | text h => exact absurd h hn
  | amount hs => exact absurd hs hn
  | ratio hs => exact absurd hs hn
  | range hs => exact absurd hs hn
  | list hs => exact absurd hs hn
  | rowsInst hS => subst hS; exact absurd Shape.rowsInst hn
  | rowsRow => exact absurd Shape.rowsRow hn

/-- A value that has the shape is not the violation `shape` that the rule raises. -/
theorem readsSup_wrong_of {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} (hn : ¬ Shape c I.definition l T rv) :
    ReadsSup c M Φ I l Tm T rv [] (c.raise Φ (.shape Tm)) := .wrong hn

/-- A reading that adds at most `cells` adds at most any more. -/
theorem rsf_mono_cells {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {Φ : Frame} {I : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal}
    {cells cells' reads : Nat} {run : Result (eval.outcome.Stepped × eval.heap.Heap)}
    (hc : cells ≤ cells') (h : ReadsSupAtF ctx heap c es Φ I l Tm T rv cells reads run) :
    ReadsSupAtF ctx heap c es Φ I l Tm T rv cells' reads run := by
  refine ⟨fun st heap' hrun => ?_, h.2⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.1 st heap' hrun
  exact ⟨h1, h2, h3, by omega, h5⟩

end Lemma.Link
