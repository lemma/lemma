module
public import Proofs.Query.DecisionInputs
public import Proofs.Memo.Denial
public import Proofs.Query.FindConditions

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.Ir.AbsStep Lemma.eval PlanRoom QueryTable Lemma.eval.query.table QueryLists QuerySearch
open Lemma.eval.query.astep Lemma.eval.query.astep.lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry stride : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {look : Look}
    {seen : List Place} {R : Place → ARec}

/-- A junction proceeds while the predicate can avoid the absorbing value.
    A first-match search proceeds only when the predicate can actually be false. -/
def predicatePrefix {H : Type} (ids : table.IndexBuffer H) (slots : plan.typing.Slot H Rep)
    (heap : heap.Heap) (src : Look) (keys : Slice outcome.Place) (mode : Option Bool)
    (state : H) (out : alloc.vec.Vec Rep) (go : Bool) :=
  match mode with
  | none => find_conditions_loop ids slots heap src.ctx.program src.ctx.annotations src.ctx.tables
      src.ctx.request src.reps keys state out go
  | some absorb => junction_operands_loop ids slots heap src.ctx.program src.ctx.annotations src.ctx.tables
      src.ctx.request src.reps keys absorb state out go

theorem MergeHost.predicate_prefix {state : M} {prior : List Event}
    (b : MergeHost host m live word entry) (reps : SlotsAt Rep host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (given : ReadRepsRep nodes h look.reps seen R)
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    {keys : Slice outcome.Place} {paths : List Place}
    (positions : List.Forall₂ (PlaceRep nodes h) keys.val paths)
    (bytes : keys.val.length * stride.val < 2 ^ (m.bits - 1))
    (out : alloc.vec.Vec Rep) (go : Bool) (mode : Option Bool) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, predicatePrefix (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket Rep host) h look keys mode state out go = ok (dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        predicatePrefix directIds directReps h look keys mode () out go = ok (dst,())) ∨
      ∃ reason, predicatePrefix (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket Rep host) h look keys mode state out go = ok (.Err (.Stop reason),next) ∧
        GrowthStop m (prior ++ writes) reason := by
  generalize total : keys.val.length - out.val.length = n
  induction n using Nat.strong_induction_on generalizing state prior out go
  rename_i n ih
  cases eq : mode
  case' none =>
    simp only [predicatePrefix,find_conditions_loop]
    rw [loop.eq_1,loop.eq_1]
    dsimp only
    rw [find_conditions_loop.body,find_conditions_loop.body]
  case' some =>
    simp only [predicatePrefix,junction_operands_loop]
    rw [loop.eq_1,loop.eq_1]
    dsimp only
    rw [junction_operands_loop.body,junction_operands_loop.body]
  all_goals
    let k := alloc.vec.Vec.len out
    have len : out.val.length = k.val := (alloc.vec.Vec.len_val out).symm
    by_cases done : go = false ∨ k ≥ Slice.len keys
    · refine ⟨[],by simp [Addressable],state,.inl ⟨.Ok out,?_,by simpa using here,
        by simpa using paid,?_⟩⟩ <;> rcases done with rfl|e
      · simp
      · dsimp only [k] at e
        cases go <;> simp only [↓reduceIte,Bool.false_eq_true,e,bind_ok]
      · simp
      · dsimp only [k] at e
        cases go <;> simp only [↓reduceIte,Bool.false_eq_true,e,bind_ok]
    push Not at done
    have move : go = true := by simpa using done.1
    have lt : k.val < keys.val.length := by scalar_tac
    obtain ⟨p,hp⟩ : ∃ p, keys.val[k.val]? = some p := ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨π,hπ,rep⟩ := Lemma.Ir.forall₂_getElem? positions hp
    have read : Slice.index_usize keys k = ok p := by simp [Slice.index_usize,hp]
    obtain ⟨xs,bill,s,run⟩ := b.copy_key width here paid hn hw given count room rep
    have fits := bill.layout cells start
    dsimp only [k] at read
    simp only [move,show ¬ alloc.vec.Vec.len out ≥ Slice.len keys from not_le.mpr done.2,↓reduceIte,read,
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
      obtain ⟨flag,test⟩ : ∃ flag, (match mode with
          | none => query.decide.may_bool h false dst
          | some a => query.decide.may_not h a dst) = ok flag := by
        cases mode with
        | none =>
          obtain ⟨flag,test,_⟩ := spec_imp_exists (QueryDecide.may_bool_spec (spec.2 dst rfl).2 false)
          exact ⟨flag,test⟩
        | some a =>
          obtain ⟨flag,test,_⟩ := spec_imp_exists (QueryDecide.may_not_spec (spec.2 dst rfl).2 a)
          exact ⟨flag,test⟩
      simp only [eq] at test
      have small : out.val.length < Usize.max := by scalar_tac
      obtain ⟨g,t,store⟩ := reps.write width active pass dst small
      have size : Addressable m.bits (g.push stride.val out.val.length) :=
        Growth.push_layout g (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
      simp only [bind_ok,plan.typing.Slot.Blanket]
      rw [test,bind_ok]
      rcases store with ⟨row,push,pushed,still,allowed⟩ | ⟨reason,push,stop⟩
      case inr =>
        refine ⟨_,fits.append size,t,.inr ⟨reason,?_,by rwa [← List.append_assoc]⟩⟩
        simp only [push,uncurry,bind_ok,allocated,WorldEnsure.from_halt]
      have more : row.val = out.val ++ [dst] := by
        have pushSpec := alloc.vec.Vec.push_spec out dst small
        rw [pushed,spec_ok] at pushSpec
        exact pushSpec
      have dec : keys.val.length - row.val.length < n := by
        rw [more]; simp only [List.length_append,List.length_singleton]; omega
      obtain ⟨ys,space,u,tail⟩ := ih _ dec still allowed row flag rfl
      simp only [eq,predicatePrefix] at tail
      refine ⟨_,(fits.append size).append space,u,?_⟩
      rw [← List.append_assoc,← List.append_assoc]
      simp only [push,uncurry,bind_ok,allocated,
        plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,pushed]
      exact tail

theorem MergeHost.junction_operands_checked
    (b : MergeHost host m live word entry) (reps : SlotsAt Rep host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (given : ReadRepsRep nodes h look.reps seen R)
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    {ps : Slice outcome.Place} {paths : List Place}
    (positions : List.Forall₂ (PlaceRep nodes h) ps.val paths)
    (bytes : ps.val.length * stride.val < 2 ^ (m.bits - 1))
    (size : paths.length + 3 ≤ Usize.max) (absorb : Bool) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      junction_operands (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket Rep host)
        h look ps absorb state ⦃ r => r.2 = next ∧
        match r.1 with
        | .Err (.Stop reason) => reason = .Refused ∧ GrowthStop m (prior ++ writes) reason ∧
            ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
              m.grants (prior ++ before) bytes = false
        | .Err (.Need p) => live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
            ∃ k π, (jScan absorb R paths)[k]? = some π ∧ π ∉ seen ∧
              (∀ τ ∈ (jScan absorb R paths).take k, τ ∈ seen) ∧ ps.val[k]? = some p
        | .Ok xs => live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
            (∀ ρ ∈ jScan absorb R paths, ρ ∈ seen) ∧
            List.Forall₂ (RepRep nodes h) xs.val ((jScan absorb R paths).map fun ρ => (R ρ).rep)
      ⦄ := by
  obtain ⟨writes,space,next,run⟩ := b.predicate_prefix reps width here paid hn hw given count room
    cells start positions bytes (alloc.vec.Vec.new Rep) true (some absorb)
  simp only [predicatePrefix] at run
  refine ⟨_,space,next,?_⟩
  unfold junction_operands
  rcases run with ⟨dst,call,active,pass,direct⟩ | ⟨reason,call,stop⟩
  · have spec := junction_operands_spec (look := look) hn hw given
      (fun π hp => Nat.le_trans (Nat.add_le_add_right (count π hp) 2) room) positions absorb size
    unfold junction_operands at spec
    rw [direct,spec_ok] at spec
    rw [call,spec_ok]
    cases dst with
    | Ok xs => exact ⟨rfl,active,pass,spec.2 xs rfl⟩
    | Err halt =>
      obtain ⟨p,d,σ,rfl,witness⟩ := spec.1 halt rfl
      exact ⟨rfl,active,pass,d,σ,witness⟩
  · obtain ⟨refused,witness⟩ := stop.denied paid space
    rw [call,spec_ok]
    exact ⟨rfl,refused,stop,witness⟩

end Lemma.Ir.Execution
