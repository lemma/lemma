module

public import Proofs.Query.ForcedWrites
public import Proofs.Query.RustLists1FindLoops

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists
open Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry flag item : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {look : Look}
    {seen : List Place} {R : Place → ARec}

/-- Each considered row adds a flag and a candidate, in that order. Only
    a predicate that may be true can incur a charge for forcing its row. -/
theorem MergeHost.find_candidates_paid {state : M} {prior : List Event} (b : MergeHost host m live word entry)
    (flags : SlotsAt Bool host m live flag) (items : SlotsAt Candidate host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (given : ReadRepsRep nodes h look.reps seen R)
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound)
    (space : h.cells.val.length ≤ bound) (pos : 0 < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    {tv : Slice Usize} {ts : List Thunk}
    (ht : List.Forall₂ (fun (i : Usize) t => ThunkRep nodes h i.val t) tv.val ts)
    {rs : Slice query.table.Rep} {As : List ARep}
    (hr : List.Forall₂ (RepRep nodes h) rs.val As) (enough : As.length ≤ ts.length)
    (bf : As.length * flag.val < 2 ^ (m.bits - 1))
    (bi : As.length * item.val < 2 ^ (m.bits - 1))
    (fv : alloc.vec.Vec Bool) (dv : alloc.vec.Vec Candidate)
    (sync : fv.val.length = dv.val.length) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, lists.find_candidates_loop (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host)
        h look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps tv rs
        state fv dv = ok (dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        lists.find_candidates_loop directIds (Lemma_irPlanTypingSlot Bool)
          (Lemma_irPlanTypingSlot Candidate) h look.ctx.program look.ctx.annotations look.ctx.tables
          look.ctx.request look.reps tv rs () fv dv = ok (dst,())) ∨
      ∃ reason, lists.find_candidates_loop (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host)
        h look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps tv rs
        state fv dv = ok (.Err (.Stop reason),next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold lists.find_candidates_loop
  rw [loop.eq_1,loop.eq_1]
  dsimp only
  rw [lists.find_candidates_loop.body,lists.find_candidates_loop.body]
  let k := alloc.vec.Vec.len dv
  have kd : k.val = dv.val.length := alloc.vec.Vec.len_val dv
  by_cases done : k ≥ Slice.len rs
  · refine ⟨[],by simp [Addressable],state,.inl ⟨.Ok (fv,dv),?_,by simpa using here,
      by simpa using paid,?_⟩⟩ <;> simp only [show alloc.vec.Vec.len dv ≥ Slice.len rs from done,↓reduceIte,bind_ok]
  have len := hr.length_eq
  have lt : k.val < rs.val.length := by scalar_tac
  obtain ⟨r,rr⟩ : ∃ r, rs.val[k.val]? = some r := ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨a,_,rep⟩ := Lemma.Ir.forall₂_getElem? hr rr
  obtain ⟨t,tq⟩ : ∃ t, ts[k.val]? = some t := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨i,ti,thunk⟩ := Lemma.Link.forall₂_getElem?' ht tq
  obtain ⟨yes,test,_⟩ := spec_imp_exists (QueryDecide.may_bool_spec rep true)
  have pick : ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ result, (if yes then lists.try_forced_of (table.IndexBuffer.Blanket host) h look i state
          else ok (.Ok none,state)) = ok (result,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes) ∧ (if yes then lists.try_forced_of directIds h look i ()
          else ok (.Ok none,())) = ok (result,())) ∨
      ∃ reason, (if yes then lists.try_forced_of (table.IndexBuffer.Blanket host) h look i state
          else ok (.Ok none,state)) = ok (.Err (.Stop reason),next) ∧ GrowthStop m (prior ++ writes) reason := by
    cases yes with
    | false =>
      exact ⟨[],by simp [Addressable],state,.inl ⟨_,rfl,by simpa using here,by simpa using paid,rfl⟩⟩
    | true =>
      obtain ⟨xs,events,next,run⟩ := b.checked_force width here paid hn hw given count space pos room
        (look := look) (t := i) thunk
      exact ⟨xs,events.layout cells start,next,run⟩
  have ctx : (⟨⟨look.ctx.program,look.ctx.annotations,look.ctx.tables,look.ctx.request⟩,look.reps⟩ : Look) = look := rfl
  dsimp only [k] at rr ti done
  simp only [done,↓reduceIte,typ_slice_index _ _ _ rr,bind_ok,test]
  obtain ⟨xs,ax,s,run⟩ := pick
  rcases run with ⟨result,call,active,pass,direct⟩ | ⟨reason,call,stop⟩
  case inr =>
    refine ⟨_,ax,s,.inr ⟨reason,?_,stop⟩⟩
    cases yes <;> simp only [Bool.false_eq_true,↓reduceIte] at call
    · cases ok_injective call
    simp only [↓reduceIte,typ_slice_index _ _ _ ti,bind_ok,ctx,call,uncurry,
      QueryWorld.branch_err',QueryWorld.from_residual_err']
  cases result with
  | Err err =>
    cases yes <;> simp only [Bool.false_eq_true,↓reduceIte] at call direct
    · cases ok_injective call
    refine ⟨_,ax,s,.inl ⟨.Err err,?_,active,pass,?_⟩⟩ <;>
      simp only [↓reduceIte,typ_slice_index _ _ _ ti,bind_ok,ctx,call,direct,uncurry,
        QueryWorld.branch_err',QueryWorld.from_residual_err']
  | Ok o =>
    have small : dv.val.length < Usize.max := by scalar_tac
    obtain ⟨fg,u,first⟩ := flags.write width active pass o.isSome (v := fv) (by omega)
    have af : Addressable m.bits (fg.push flag.val fv.val.length) :=
      Growth.push_layout fg (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bf)
    rcases first with ⟨fv1,push,pushed,still,allowed⟩ | ⟨reason,push,stop⟩
    case inr =>
      refine ⟨_,ax.append af,u,.inr ⟨reason,?_,by rwa [← List.append_assoc]⟩⟩
      cases yes <;> simp only [Bool.false_eq_true,↓reduceIte] at call
      · cases ok_injective call
        simp only [Option.isSome_none] at push
        simp only [Bool.false_eq_true,↓reduceIte,plan.typing.Slot.Blanket,push,uncurry,bind_ok,
          lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,WorldEnsure.from_halt]
      simp only [↓reduceIte,typ_slice_index _ _ _ ti,bind_ok,ctx,call,uncurry,
        plan.typing.Slot.Blanket,core.option.Option.is_some,push,
        lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,WorldEnsure.from_halt]
    obtain ⟨dg,v,second⟩ := items.write width still allowed o small
    have ad : Addressable m.bits (dg.push item.val dv.val.length) :=
      Growth.push_layout dg (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bi)
    rcases second with ⟨dv1,store,stored,held,granted⟩ | ⟨reason,store,stop⟩
    case inr =>
      refine ⟨_,(ax.append af).append ad,v,.inr ⟨reason,?_,by rwa [← List.append_assoc,← List.append_assoc]⟩⟩
      cases yes <;> simp only [Bool.false_eq_true,↓reduceIte] at call
      · cases ok_injective call
        simp only [Option.isSome_none] at push
        simp only [Bool.false_eq_true,↓reduceIte,plan.typing.Slot.Blanket,push,uncurry,bind_ok,
          lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,WorldEnsure.from_halt,store]
      simp only [↓reduceIte,typ_slice_index _ _ _ ti,bind_ok,ctx,call,uncurry,
        plan.typing.Slot.Blanket,core.option.Option.is_some,push,store,
        lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,WorldEnsure.from_halt]
    have ef := alloc.vec.Vec.push_spec fv o.isSome (by omega)
    have ed := alloc.vec.Vec.push_spec dv o small
    rw [pushed,spec_ok] at ef
    rw [stored,spec_ok] at ed
    have more : dv1.val = dv.val ++ [o] := ed
    obtain ⟨ys,ay,z,tail⟩ := b.find_candidates_paid flags items width held granted hn hw given count
      space pos room cells start ht hr enough bf bi fv1 dv1 (by simp [ef,ed,sync])
    refine ⟨_,((ax.append af).append ad).append ay,z,?_⟩
    rw [← List.append_assoc,← List.append_assoc,← List.append_assoc]
    cases yes <;> simp only [Bool.false_eq_true,↓reduceIte] at call direct
    · cases ok_injective call
      simp only [Option.isSome_none] at push pushed
      simp only [Bool.false_eq_true,↓reduceIte,plan.typing.Slot.Blanket,push,uncurry,bind_ok,
        lists.allocated,QueryWorld.branch_ok',store,Lemma_irPlanTypingSlot.store,pushed,stored]
      exact tail
    simp only [↓reduceIte,typ_slice_index _ _ _ ti,bind_ok,ctx,call,direct,uncurry,
      QueryWorld.branch_ok',plan.typing.Slot.Blanket,core.option.Option.is_some,push,store,
      lists.allocated,Lemma_irPlanTypingSlot.store,pushed,stored]
    exact tail
termination_by As.length - dv.val.length
decreasing_by rw [more]; simp only [List.length_append,List.length_singleton]; omega

end Lemma.Ir.Execution
