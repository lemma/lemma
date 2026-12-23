module
public import Proofs.Query.DecisionCopy
public import Proofs.Memo.Denial
public import Proofs.Query.RustLists2LookCopy

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable Lemma.eval.query.table QueryLists QuerySearch
open Lemma.eval.query.astep Lemma.eval.query.astep.lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry stride : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {look : Look}
    {seen : List Place} {R : Place → ARec}

theorem MergeHost.copy_key (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (given : ReadRepsRep nodes h look.reps seen R)
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound) (room : bound + 2 ≤ Usize.max)
    {p : outcome.Place} {π : Place} (hp : PlaceRep nodes h p π) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ dst, rep_copy (table.IndexBuffer.Blanket host) look p state = ok (dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        rep_copy directIds look p () = ok (dst,())) ∨
      ∃ reason, rep_copy (table.IndexBuffer.Blanket host) look p state =
        ok (.Err (.Stop reason),next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨result,fetch,err,ok⟩ := spec_imp_exists (rep_of_spec (look := look) hn hw given hp)
  unfold rep_copy
  rw [fetch,bind_ok]
  cases result with
  | Err reason =>
    refine ⟨[],.empty,state,.inl ⟨.Err reason,?_,by simpa using here,by simpa using paid,?_⟩⟩ <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldEnsure.from_halt]
  | Ok r =>
    obtain ⟨present,rep⟩ := ok r rfl
    obtain ⟨writes,bill,next,run⟩ := b.replica width here paid rep (count π present) room
    refine ⟨_,bill,next,?_⟩
    rcases run with ⟨dst,call,active,pass,direct⟩ | ⟨reason,call,stop⟩
    · refine .inl ⟨.Ok dst,?_,active,pass,?_⟩ <;>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,call,direct,uncurry]
    · refine .inr ⟨reason,?_,stop⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,call,uncurry]

/-- The scan owns one growing vector. Its elements each own three independent
indexes unless the outcome is a single rigid value. -/
theorem MergeHost.key_prefix {state : M} {prior : List Event}
    (b : MergeHost host m live word entry) (reps : SlotsAt Rep host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (given : ReadRepsRep nodes h look.reps seen R)
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    {keys : Slice outcome.Place} {paths : List Place}
    (positions : List.Forall₂ (PlaceRep nodes h) keys.val paths)
    (bytes : keys.val.length * stride.val < 2 ^ (m.bits - 1))
    (out : alloc.vec.Vec Rep) (empty : Bool) (k : Usize) (len : out.val.length = k.val) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, reps_in_order_loop (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket Rep host) look.ctx.program look.ctx.annotations look.ctx.tables
        look.ctx.request look.reps keys state out empty k = ok (dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        reps_in_order_loop directIds directReps look.ctx.program look.ctx.annotations look.ctx.tables
          look.ctx.request look.reps keys () out empty k = ok (dst,())) ∨
      ∃ reason, reps_in_order_loop (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket Rep host) look.ctx.program look.ctx.annotations look.ctx.tables
        look.ctx.request look.reps keys state out empty k = ok (.Err (.Stop reason),next) ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold reps_in_order_loop
  rw [loop.eq_1,loop.eq_1]
  dsimp only
  rw [reps_in_order_loop.body,reps_in_order_loop.body]
  by_cases done : empty = true ∨ k ≥ Slice.len keys
  · refine ⟨[],by simp [Addressable],state,.inl ⟨.Ok out,?_,by simpa using here,
      by simpa using paid,?_⟩⟩ <;> rcases done with e|e <;> simp [e]
  push Not at done
  have lt : k.val < keys.val.length := by scalar_tac
  obtain ⟨p,hp⟩ : ∃ p, keys.val[k.val]? = some p := ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨π,hπ,rep⟩ := Lemma.Ir.forall₂_getElem? positions hp
  have read : Slice.index_usize keys k = ok p := by simp [Slice.index_usize,hp]
  obtain ⟨xs,bill,s,run⟩ := b.copy_key width here paid hn hw given count room rep
  have fits := bill.layout cells start
  simp only [done.1,Bool.false_eq_true,show ¬ k ≥ Slice.len keys from not_le.mpr done.2,↓reduceIte,read,
    bind_ok]
  rcases run with ⟨result,call,active,pass,direct⟩ | ⟨reason,call,stop⟩
  case inr =>
    refine ⟨_,fits,s,.inr ⟨reason,?_,stop⟩⟩
    simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldEnsure.from_halt]
  simp only [call,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err reason =>
    refine ⟨_,fits,s,.inl ⟨.Err reason,?_,active,pass,?_⟩⟩ <;>
      simp only [WorldEnsure.from_halt,bind_ok]
  | Ok dst =>
    have spec := rep_copy_lists_spec (look := look) hn hw given
      (fun π hp => Nat.le_trans (Nat.add_le_add_right (count π hp) 2) room) rep
    rw [direct,spec_ok] at spec
    obtain ⟨flag,test,_⟩ := spec_imp_exists (rep_is_empty_spec (spec.2 dst rfl).2)
    have small : out.val.length < Usize.max := by scalar_tac
    obtain ⟨g,t,store⟩ := reps.write width active pass dst small
    have size : Addressable m.bits (g.push stride.val out.val.length) :=
      Growth.push_layout g (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
    simp only [bind_ok,plan.typing.Slot.Blanket]
    rw [test,bind_ok]
    rcases store with ⟨row,push,pushed,still,allowed⟩ | ⟨reason,push,stop⟩
    case inr =>
      refine ⟨_,fits.append size,t,.inr ⟨reason,?_,by rwa [← List.append_assoc]⟩⟩
      simp only [push,uncurry,bind_ok]
    have more := alloc.vec.Vec.push_spec out dst small
    rw [pushed,spec_ok] at more
    have step : k.val < Usize.max := by omega
    obtain ⟨j,add,eq⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    obtain ⟨ys,space,u,tail⟩ := b.key_prefix reps width still allowed hn hw given count room
      cells start positions bytes row flag j (by rw [more]; simp; scalar_tac)
    refine ⟨_,(fits.append size).append space,u,?_⟩
    rw [← List.append_assoc,← List.append_assoc]
    simp only [push,uncurry,bind_ok,directReps,
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,pushed,add]
    exact tail
termination_by keys.val.length - k.val
decreasing_by scalar_tac

/-- A missing key suspends with the accumulated allocation history. A
storage stop identifies an actual refused request within this scan. -/
theorem MergeHost.key_inputs (b : MergeHost host m live word entry)
    (reps : SlotsAt Rep host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (given : ReadRepsRep nodes h look.reps seen R)
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    {keys : Slice outcome.Place} {paths : List Place}
    (positions : List.Forall₂ (PlaceRep nodes h) keys.val paths)
    (bytes : keys.val.length * stride.val < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      reps_in_order (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket Rep host)
        look keys state ⦃ r => r.2 = next ∧
        match r.1 with
        | .Err (.Stop reason) => reason = .Refused ∧ GrowthStop m (prior ++ writes) reason ∧
            ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
              m.grants (prior ++ before) bytes = false
        | .Err (.Need p) => live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
            reps_in_order directIds directReps look keys () = ok (.Err (.Need p),()) ∧
            ∃ d σ, paths[d]? = some σ ∧ PlaceRep nodes h p σ ∧ σ ∉ seen ∧
              ∀ τ ∈ paths.take d, τ ∈ seen ∧ (R τ).rep.isEmptyB = false
        | .Ok xs => live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
            reps_in_order directIds directReps look keys () = ok (.Ok xs,()) ∧
            ∃ n ≤ paths.length, (∀ σ ∈ paths.take n, σ ∈ seen) ∧
              List.Forall₂ (RepRep nodes h) xs.val ((paths.take n).map fun σ => (R σ).rep) ∧
              NonEmptyBefore R paths n ∧ (n = paths.length ∨
                ∃ σ, paths[n - 1]? = some σ ∧ 0 < n ∧ (R σ).rep.isEmptyB = true) ⦄ := by
  obtain ⟨writes,space,next,run⟩ := b.key_prefix reps width here paid hn hw given count room
    cells start positions bytes (alloc.vec.Vec.new Rep) false 0#usize (by simp)
  refine ⟨_,space,next,?_⟩
  unfold reps_in_order
  rcases run with ⟨dst,call,active,pass,direct⟩ | ⟨reason,call,stop⟩
  · have spec := reps_in_order_spec (look := look) hn hw given
      (fun π hp => Nat.le_trans (Nat.add_le_add_right (count π hp) 2) room) positions
    unfold reps_in_order at spec
    rw [direct,spec_ok] at spec
    rw [call,spec_ok]
    cases dst with
    | Ok xs => exact ⟨rfl,active,pass,direct,spec.2 xs rfl⟩
    | Err halt =>
      obtain ⟨p,d,σ,rfl,witness⟩ := spec.1 halt rfl
      exact ⟨rfl,active,pass,direct,d,σ,witness⟩
  · obtain ⟨refused,witness⟩ := stop.denied paid space
    rw [call,spec_ok]
    exact ⟨rfl,refused,stop,witness⟩

end Lemma.Ir.Execution
