module
public import Proofs.Query.SelectedGraph

public import Proofs.Query.Contract
public import Proofs.Query.SelectEntry
public import Proofs.Query.WorldRep
public import Proofs.Query.EmptyRequest
public import Proofs.Query.RustWorldNew
public import Proofs.Query.RequiredSpec
public import Proofs.Query.InspectionSwitch
public import Proofs.Machine.Extend
public import Proofs.StepRefinesAll
public import Proofs.Steps.CursorFinal
public import Proofs.Determinism
public import Proofs.Query.OpenGraph
public import Proofs.Query.DemandSited
public import Proofs.Query.KnownGraph
public import Proofs.Query.CloseLoop
public import Proofs.QueryFiniteDemand
public import Proofs.Machine.Top
public import Proofs.FiniteAnswers

/-! The contracts of the functions that `eval::query` and `eval::required` call, each on the state of
the Rust as the Lean (`WorldRep`, `ClosedRep`), with the work bound for the input memo.

- `world_new_proof`: `World::new` is the empty world of its kind.
- `close_spec`: `close` gives the places of `Pending` or `Reaches` from the place, and the `given`s
  among them, or stops for the indices.
- `viable_graph_spec` and `known_graph_spec` identify `WideDemand` and `Known`.
- `required_spec`: `required` gives the keys of `RequiredByForm`, or stops for the indices. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryContract

open Lemma.Link Lemma.Ir Lemma.Link.QueryTop Lemma.Link.HeapSpec

/-- **What `total` leaves** are inputs of `query` and `required`: the heap it returns extends the one it
starts from, the context stands for `c` and is well formed there, and the memo it returns is that of an
answer of its law (`Machine.total_from`, `Machine.memoRep_fun`). -/
theorem inputs_of_total {ctx : eval.context.Ctx} {heap0 heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hrep : CtxRep ctx heap0 c) (hwf : WfCtx ctx heap0) (hinit : InitialHeap c heap0)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hS : Setup c c.ann)
    (htot : eval.total ctx heap0 = .ok (.Ok memo, heap1))
    (hmemo : MemoRep c ctx.program.exprs.nodes.val heap1 memo es)
    (hplace : PlaceRep ctx.program.exprs.nodes.val heap1 place π) (hent : HasEntry es π) :
    QueryInputs ctx heap1 c memo es place π := by
  obtain ⟨E, hE⟩ := hS.structural.total
  obtain ⟨r, heap', hr, hpost⟩ := Machine.total_from Lemma.Proofs.stepRefines stepCursor_proof
    determinism hrep hwf hinit.2 hrepr hδ hS hE
  rw [htot] at hr
  simp only [ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨es', -, henv, hT⟩ := hpost
  refine ⟨henv.1, henv.2.1, henv.2.2.2.2.2.2.2.1, hrepr, hδ, hS, hmemo, ?_, hplace, hent⟩
  rw [Machine.memoRep_fun hmemo henv.2.2.2.2.2.1]
  exact hT

/-- **`close`** from the place of an entry of `total`, in the world of the requests that widen the
request: the places of `Pending` or `Reaches` from it, and the `given`s among them, or a stop for
the indices. The world keeps its context and kind, and stands for the same Lean world with more
places. -/
theorem close_spec {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep ctx.program.exprs.nodes.val c (wide c) W heap ps) (hctx : W.ctx = ctx)
    (hkind : W.kind = .Widening) (hx : HeapExtends heap1 heap)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (k : eval.query.machine.Closure) :
    eval.query.machine.close W heap place k ⦃ r => match r.1 with
      | .Ok cl => HeapExtends heap r.2.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2.2 ∧
          r.2.1.ctx = W.ctx ∧ r.2.1.kind = W.kind ∧ ∃ ps', ps <+: ps' ∧
          WorldRep ctx.program.exprs.nodes.val c (wide c) r.2.1 r.2.2 ps' ∧
          ClosedRep c ctx.request.values.val r.2.2 ps' k π cl
      | .Err s => s = .Index ⦄ := by
  have hT := hin.total
  obtain ⟨e, he, hep⟩ := hin.entry
  subst hep
  have hp := heapExtends_place hx hin.place
  refine spec_mono (CloseLoop.close_full_spec hin.setup hT he hin.representable hin.precision hW
    hkind hwf k (by rw [hctx]) hp) ?_
  rintro ⟨r, W', heap'⟩ hr
  cases r with
  | Err s => exact hr
  | Ok cl =>
    obtain ⟨ps', hst, hc⟩ := hr
    exact ⟨hst.heap, hst.wf, hst.ctx, hst.kind, ps', hst.places, hst.rep, hc⟩

/-- **`known_graph`** of the closure `Reaches` from the place of an entry spells `Known`, and its
edges and its ends are between its nodes. -/
theorem known_graph_spec {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep ctx.program.exprs.nodes.val c (wide c) W heap ps) (hctx : W.ctx = ctx)
    (hkind : W.kind = .Widening) (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    {cl : eval.query.machine.Closed} (hcl : ClosedRep c ctx.request.values.val heap ps .Reaches π cl) :
    eval.query.graph.known_graph W heap cl ⦃ r => match r.1 with
      | .Ok g => GraphWf g ∧ ∀ k, Known c c.ann π k ↔ (decodeGraph g).Spells k
      | .Err s => QueryGraph.GraphStop c W.ctx heap.cells.val.length cl.givens.val.length s ⦄ := by
  obtain ⟨hk, xs, -, -, hcl, hgs, hall⟩ := hcl
  have hT := hin.total
  have hS : Setup c c.ann := hin.setup
  obtain ⟨e, he, hep⟩ := hin.entry
  subst hep
  rw [← hctx] at hgs
  refine spec_mono (QueryGraph.known_graph_lang hW hkind hwf hS hin.representable hin.precision hk
    (fun g hg => (hgs g hg).2)) ?_
  rintro ⟨r, W'⟩ ⟨hr, -⟩
  cases r with
  | Err s => exact hr
  | Ok kg =>
  obtain ⟨wf, hr⟩ := hr
  refine ⟨wf, fun k => ?_⟩
  rw [hr k, Closure.known_iff hS hT he k, Closure.reach_iff hS hT he k]
  -- a `given` reached from the place of the entry is a `given` of the closure, and back
  have hfwd : ∀ (P : Frame → Nat → Prop), (∃ Φ l fb, Reaches (c.widening c.ann) e.place
      ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧ P Φ l) →
      ∃ g ∈ cl.givens.val, ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧
        Φ.instance.argument l = none ∧ P Φ l := by
    rintro P ⟨Φ, l, fb, hr, hb, hp⟩
    obtain ⟨g, hg, hpg⟩ := hall Φ l fb hr hb
    exact ⟨g, hg, Φ, l, fb, hpg, hb, hp⟩
  have hbwd : ∀ (P : Frame → Nat → Prop), (∃ g ∈ cl.givens.val, ∃ Φ l fb,
      ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧ P Φ l) →
      ∃ Φ l fb, Reaches (c.widening c.ann) e.place ⟨Φ, .given l fb⟩ ∧
        Φ.instance.argument l = none ∧ P Φ l := by
    rintro P ⟨g, hg, Φ, l, fb, hpg, hb, hp⟩
    exact ⟨Φ, l, fb, (hcl _).mp ⟨_, (hgs g hg).1, hpg⟩, hb, hp⟩
  constructor
  · rintro (h | ⟨hq, h⟩)
    · exact Or.inl (hfwd _ h)
    · exact Or.inr ⟨hq, hfwd _ h⟩
  · rintro (h | ⟨hq, h⟩)
    · exact Or.inl (hbwd _ h)
    · exact Or.inr ⟨hq, hbwd _ h⟩

/-- **`required`** at the place of an entry of `total`, in the world of the requests that a plan may
accept: the keys of `RequiredByForm`, or a stop for the indices. -/
theorem required_spec {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {W : eval.query.world.World}
    (hW : WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) W heap1 [])
    (hkind : W.kind = .Accepting) :
    eval.query.machine.required W heap1 place ⦃ r =>
      match r.1 with
      | .Ok mk => KeyFound (RequiredByForm c c.ann π) r.2.2 mk
      | .Err s => s = .Index ⦄ := by
  have hT := hin.total
  obtain ⟨e, he, rfl⟩ := hin.entry
  exact RequiredLoop.required_entry_spec hin.setup hT he hin.representable hin.precision hW hkind
    hin.wf.2.2.1 hin.place

open Classical in
/-- The work of the answer for every place of the request, which bounds the heap that `total` leaves
(`total_cells`). -/
noncomputable def totalWork (c : Ctx) : Nat :=
  if h : ∃ E, TotalLaw c E then Machine.answerWork c h.choose else 0

/-- `total` leaves at most the cells of the work of its answer. -/
theorem total_cells {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (hinit : InitialHeap c heap) (hrepr : c.Fits) (hδ : c.δ = δRust) (hS : Setup c c.ann)
    (htot : eval.total ctx heap = .ok (.Ok memo, heap1)) :
    heap1.cells.val.length ≤ totalWork c := by
  have h : ∃ E, TotalLaw c E := hS.structural.total
  rw [totalWork, dite_eq_left h]
  have hE := h.choose_spec
  generalize h.choose = E at hE ⊢
  obtain ⟨r, heap', hr, hpost⟩ := Machine.total_run Lemma.Proofs.stepRefines stepCursor_proof
    determinism hrep hwf hinit hrepr hδ hS hE
  rw [htot] at hr
  simp only [ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨es, -, hT, hcells⟩ := hpost
  have hp : es.Perm E := (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ hT.1.1)
    (List.Nodup.of_map _ hE.1.1)).mpr (Lemma.Ir.TotalLaw.unique hT hE)
  have hl := hp.length_eq
  have hs := Machine.supSum_le_ref (c := c) (E := E) hT.1.1
    (fun e he => ⟨e, hp.mem_iff.mp he, rfl⟩)
  rw [hl] at hcells
  simp only [Machine.answerWork, Nat.add_mul]
  omega

end Lemma.Link.QueryContract
