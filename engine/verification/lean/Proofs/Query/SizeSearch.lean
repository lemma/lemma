module

public import Proofs.Query.SizeHeap
public import Proofs.Query.RustSearchAt

/-! The sizes of the search of the abstract step (`search` of `astep.rs`): the loop visits each node
of the tree once, so what it adds is at most what a visit adds, for each node of the tree. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

theorem eval_query_astep_Gathered_read (g : eval.query.astep.Gathered) (p : eval.outcome.Place) :
    Post (eval.query.astep.Gathered.read g p) fun r =>
      r.reads.val.length ≤ g.reads.val.length + 1 := by
  unfold eval.query.astep.Gathered.read
  size_auto

theorem eval_query_astep_Gathered_add (g : eval.query.astep.Gathered) (h : eval.heap.Heap)
    (ps : Slice eval.outcome.Place) (o : eval.outcome.Outcome) :
    Post (eval.query.astep.Gathered.add g h ps o) fun r =>
      r.reads.val.length ≤ g.reads.val.length + ps.val.length := by
  have loop : ∀ g1 : eval.query.astep.Gathered, g1.reads = g.reads →
      Post (eval.query.astep.Gathered.add_loop g1 ps 0#usize) fun r =>
        r.reads.val.length ≤ g.reads.val.length + ps.val.length := by
    intro g1 hg
    unfold eval.query.astep.Gathered.add_loop
    refine post_loop (fun x => x.2.val ≤ ps.val.length ∧
      x.1.reads.val.length ≤ g.reads.val.length + x.2.val) ⟨by simp, by simp [hg]⟩ ?_
    rintro ⟨g2, i⟩ ⟨h1, h2⟩
    simp only [eval.query.astep.Gathered.add_loop.body]
    size_auto
  unfold eval.query.astep.Gathered.add
  size_auto

theorem eval_query_astep_present_witness (c : eval.context.Ctx) (h : eval.heap.Heap)
    (p : eval.outcome.Place) :
    Post (eval.query.astep.present_witness c h p) fun r => Grew h 3 r.2 := by
  unfold eval.query.astep.present_witness
  size_auto

theorem eval_query_astep_final_witness (c : eval.context.Ctx) (h : eval.heap.Heap)
    (p : eval.outcome.Place) :
    Post (eval.query.astep.final_witness c h p) fun r => Grew h 3 r.2 := by
  unfold eval.query.astep.final_witness
  size_auto

theorem eval_query_astep_push_witnesses (c : eval.context.Ctx) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (r : eval.query.table.Rep) (m : eval.query.astep.Mode)
    (ws : alloc.vec.Vec eval.outcome.Outcome) :
    Post (eval.query.astep.push_witnesses c h p r m ws) fun r => Grew h 5 r.1 := by
  unfold eval.query.astep.push_witnesses
  size_auto

theorem eval_query_astep_witnesses (c : eval.context.Ctx) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (r : eval.query.table.Rep) (m : eval.query.astep.Mode) :
    Post (eval.query.astep.witnesses c h p r m) fun r => Grew h 5 r.2 := by
  unfold eval.query.astep.witnesses
  size_auto

/-- The elements of an outcome that is a list. -/
def outLen (cells : List eval.heap.Cell) : eval.outcome.Outcome → Nat
  | .Val v => listLen cells v.val
  | .Violation _ => 0

/-- What one step of a rule gives: at most `k` cells, `k` places read and `k` elements, and it stops
only for the cells, the entries of its memo and `k` elements. -/
def StepSize (h : eval.heap.Heap) (m : eval.outcome.Memo) (k : Nat)
    (r : core.result.Result eval.outcome.Stepped eval.query.table.Halt × eval.heap.Heap) : Prop :=
  Grew h k r.2 ∧ OnStop r.1 (Full (h.cells.val.length + m.entries.val.length + k)) ∧
    OnOk r.1 fun s => match s with
      | .Done rs o => rs.val.length ≤ k ∧ outLen r.2.cells.val o ≤ k
      | .Need _ _ => True

/-- One round of the loop of the search. -/
theorem search_body (p : ir.program.Program) (a : ir.annotations.Annotations)
    (t : eval.context.Tables) (r : eval.request.Request) (reps : eval.query.astep.ReadReps)
    (place : eval.outcome.Place) (mode : eval.query.astep.Mode)
    (more : alloc.vec.Vec eval.outcome.Place) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (c : eval.query.astep.Choices) (g : eval.query.astep.Gathered)
    (ms : alloc.vec.Vec eval.outcome.Place) (seen : eval.table.KeyTable) (b : Bool) (cur : Usize)
    (k : Nat) (hs : b = true → Post (eval.query.astep.concrete_step ⟨⟨p, a, t, r⟩, reps⟩ h m place cur)
      (StepSize h m k)) :
    Post (eval.query.astep.search_loop1.body p a t r reps place mode more p a t r reps h m c g ms
      seen b cur) fun x => match x with
      | .cont (h', _, _, g', ms', _, _, _) => Grew h (k + 5) h' ∧
          g'.reads.val.length ≤ g.reads.val.length + k ∧
          ms'.val.length ≤ ms.val.length + 1 ∧ b = true
      | .done (r, h', more') => Grew h (k + 5) h' ∧ (b = false → h' = h ∧ OnStop r False) ∧
          OnStop r (Full (h.cells.val.length + m.entries.val.length + g.reads.val.length +
            ms.val.length + c.pool.val.length + k)) ∧
          (OnOk r fun g' => g' = g) ∧ more'.val.length ≤ more.val.length + ms.val.length := by
  have loop : ∀ more : alloc.vec.Vec eval.outcome.Place,
      Post (eval.query.astep.search_loop1_loop0 more ms 1#usize) fun r =>
        r.val.length ≤ more.val.length + ms.val.length := by
    intro more
    unfold eval.query.astep.search_loop1_loop0
    refine post_loop (fun x => x.1.val.length ≤ more.val.length + x.2.val ∧
      x.2.val ≤ ms.val.length + 1 ∧ 1 ≤ x.2.val ∧ x.1.val.length + 1 ≤ more.val.length + x.2.val)
      ⟨by simp, by simp, by simp, by simp⟩ ?_
    rintro ⟨v, i⟩ ⟨h1, h2, h3, h4⟩
    simp only [eval.query.astep.search_loop1_loop0.body]
    size_auto
  cases b with
  | false =>
    simp only [eval.query.astep.search_loop1.body]
    size_walk
    all_goals size_done
  | true =>
    replace hs := hs rfl
    unfold StepSize at hs
    simp only [eval.query.astep.search_loop1.body]
    size_walk
    all_goals simp only [outLen, Option.some.injEq, forall_eq'] at *
    all_goals size_done

end Lemma.Size
