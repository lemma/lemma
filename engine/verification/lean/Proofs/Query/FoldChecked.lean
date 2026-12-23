module
public import Proofs.Query.GatherReads
public import Proofs.Query.SearchChecked
public import Proofs.Query.RustSearchFoldRule

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QuerySearch eval.query.table eval.query.astep
open AbsStep QueryDepthW QueryDepthW.Family RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {w : Late.World} {h dst : heap.Heap}
    {ps πs : List Place} {R : Place → ARec} {π : Place} {ops : alloc.vec.Vec outcome.Place}

abbrev FoldAnswer := core.result.Result AResult Halt × heap.Heap

/-- An abstract operation may stop for a denied growth even when its
ordinary result would be an answer or a missing operand. -/
def StepEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (post : FoldAnswer → Prop) : core.result.Result AResult Halt × heap.Heap × M → Prop
  | (r,dst,next) => ∃ xs, Addressable m.bits xs ∧
      ((live next (prior ++ xs) ∧ Passed m (prior ++ xs) ∧ post (r,dst)) ∨
      ∃ reason, r = .Err (.Stop reason) ∧ GrowthStop m (prior ++ xs) reason ∧
        reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
          m.grants (prior ++ before) bytes = false)

theorem StepEnded.prepend {post : FoldAnswer → Prop} {xs : List Event} {r}
    (result : StepEnded m live (prior ++ xs) post r)
    (space : Addressable m.bits xs) (paid : Passed m prior) : StepEnded m live prior post r := by
  obtain ⟨res,heap,next⟩ := r
  obtain ⟨ys,sy,done⟩ := result
  refine ⟨_,space.append sy,?_⟩
  rw [← List.append_assoc]
  rcases done with ok | ⟨reason,eq,stop,_⟩
  · exact .inl ok
  · have failure := stop
    rw [List.append_assoc] at failure
    exact .inr ⟨reason,eq,stop,failure.denied paid (space.append sy)⟩

theorem StepEnded.before {post : FoldAnswer → Prop} {xs : List Event}
    {call : Result (core.result.Result AResult Halt × heap.Heap × M)}
    (space : Addressable m.bits xs) (paid : Passed m prior)
    (result : call ⦃ StepEnded m live (prior ++ xs) post ⦄) :
    call ⦃ StepEnded m live prior post ⦄ :=
  spec_mono result fun _ done => done.prepend space paid

open Classical in
theorem MergeHost.finish_checked (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place) (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hk : Kept nodes h dst)
    (ho : List.Forall₂ (PlaceRep nodes h) ops.val πs)
    {op : List Outcome → Option Outcome} (rule : OpRule w π πs op)
    {g : Gathered} {a : ARep} {any : Bool} (hg : GatheredRep nodes dst g a [] any)
    (hex : Exact (Clo (StepOut w π)) a) (hany : any = true ↔ ∃ o, StepOut w π o)
    (few : πs.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    (do let (r,next) ← finish_fold (table.IndexBuffer.Blanket host)
          (plan.typing.Slot.Blanket outcome.Place host) g (alloc.vec.Vec.deref ops) state
        ok (r,dst,next)) ⦃ StepEnded m live prior (fun z =>
          (do let (r,next) ← finish_fold directIds
                (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place)
                g (alloc.vec.Vec.deref ops) ()
              ok (r,dst,next)) = ok (z.1,z.2,()) ∧
          FoldPost nodes w ps R π πs ops.val h z) ⦄ := by
  unfold finish_fold
  cases any with
  | false =>
    obtain ⟨res,call,post⟩ := spec_imp_exists (fold_end_none rule hg hex (by simpa using hany))
    simp only [hg.2.2,Bool.false_eq_true,↓reduceIte,call,uncurry,bind_ok,spec_ok]
    refine ⟨[],by simp [Addressable],.inl ?_⟩
    rw [List.append_nil]
    exact ⟨here,paid,rfl,hk,fun q hq => (nomatch hq),fun s hs => (nomatch hs),
      fun r hr => by cases hr; exact post⟩
  | true =>
    have moved := ho.imp (fun _ _ hp => show PlaceRep nodes dst _ _ from
      ⟨heapExtends_frame hk.1 hp.1,hp.2⟩)
    obtain ⟨xs,sx,next,run⟩ := b.gather_loop (rs := []) (a := a) (any := true)
      (v := alloc.vec.Vec.deref ops) slots width here paid hn hk.2.1 (by simpa using moved)
      g 0#usize (by simpa [readsAdd] using hg) (by simpa using few) room cells start bytes
    simp only [hg.2.2,↓reduceIte,lists.try_read_places]
    rcases run with ⟨out,call,active,grants,direct⟩ | ⟨reason,discarded,call,stop⟩
    · obtain ⟨actual,eq,post⟩ := fold_end_some hn hk.2.1 rule hg hex (hany.mp rfl)
        moved (by have := (List.dedup_sublist πs).length_le; omega)
      unfold lists.try_read_places at eq
      rw [direct] at eq
      cases ok_injective eq
      obtain ⟨res,finish,sem⟩ := spec_imp_exists post
      simp only [call,direct,uncurry,bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
        finish,spec_ok]
      exact ⟨xs,sx,.inl ⟨active,grants,rfl,hk,fun q hq => (nomatch hq),fun s hs => (nomatch hs),
        fun r hr => by cases hr; exact sem⟩⟩
    · simp [call,uncurry,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,spec_ok]
      exact ⟨xs,sx,.inr ⟨reason,rfl,stop,stop.denied paid sx⟩⟩

end Lemma.Ir.Execution
