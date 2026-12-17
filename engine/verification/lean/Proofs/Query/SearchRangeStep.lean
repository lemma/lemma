module
public import Proofs.Query.SearchRangeVisits

/-! Charges for concrete search operands. The length of a mapped or truncated
result is obtained from the input cell, even for an indexed operand. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.steps_lists

namespace Lemma.Link.QuerySearch

open HeapSpec

theorem HeapRanges.list {h v n} (ranges : HeapRanges h)
    (call : eval.cells.list_len h v = ok (some n)) :
    n.val * idBytes ≤ AddressWidth.w32.roomLimit := by
  unfold eval.cells.list_len at call
  obtain ⟨c,idx,call⟩ := (bind_eq_ok ..).mp call
  have cap := ranges c (List.mem_of_getElem? (QueryCanon.vec_index_eq_ok idx))
  cases c <;> cases Result.ok_injective call
  · exact cap.1 _ (by simp [idLens])
  · exact (Nat.mul_le_mul_left _ (show idBytes ≤ rowBytes by decide)).trans
      (cap.2.1 _ (by simp [rowLens]))

theorem list_operand_heap {h m f l result u}
    (call : list_operand h m f l = ok (result,u)) :
    u = h ∧ ∀ a v n, result = .Elements a v n → eval.cells.list_len h v = ok (some n) := by
  unfold list_operand at call
  obtain ⟨out,_,call⟩ := (bind_eq_ok ..).mp call
  cases out with
  | none => cases Result.ok_injective call; exact ⟨rfl, by intros; contradiction⟩
  | some out =>
    cases out with
    | Violation => cases Result.ok_injective call; exact ⟨rfl, by intros; contradiction⟩
    | Val =>
      obtain ⟨len,read,call⟩ := (bind_eq_ok ..).mp call
      cases len with
      | none => exact (fail_not_ok call).elim
      | some n =>
        cases Result.ok_injective call
        refine ⟨rfl, ?_⟩
        intro a v i eq
        cases eq
        exact read

namespace RangeWrites

variable {h hv : eval.heap.Heap}

theorem map {m p l e s} (work : MapRaw h m p l e s hv) (ranges : HeapRanges h) :
    RangeWrites h hv := by
  cases s with
  | Need q k =>
    have eq := (list_operand_heap (work.1 q k rfl).1).1
    subst hv; exact same _
  | Done rs o =>
    obtain ⟨_, _, pass | build⟩ := work.2 rs o rfl
    · have eq := (list_operand_heap pass).1
      subst hv; exact same _
    obtain ⟨v, n, heap, _, _, _, read, _, path, put, _⟩ := build
    obtain ⟨rfl, get⟩ := list_operand_heap read
    exact mapped path put (ranges.list (get _ _ _ rfl))

theorem endRead {ctx m p l first s}
    (work : EndWrites ctx h m p l first hv) (call : step_end ctx h m p l first = ok (s,hv)) :
    RangeWrites h hv := by
  unfold step_end at call
  obtain ⟨⟨read, heap⟩, get, call⟩ := (bind_eq_ok ..).mp call
  have eq := (list_operand_heap get).1
  subst heap
  cases read with
  | Need => cases Result.ok_injective call; exact same _
  | Pass =>
    obtain ⟨_, _, call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact same _
  | Elements a v n =>
    have made := work a v n _ get
    split at made
    · obtain ⟨_, act⟩ := made
      exact raise act (by intro rd eq; cases Result.ok_injective eq; simp [reqDraftIdLens])
    · obtain ⟨_, _, _, elt⟩ := made
      exact element elt

theorem top {ctx f vs o} (work : TopPath ctx h f vs o hv) (ranges : HeapRanges h) :
    RangeWrites h hv := by
  obtain ⟨_, _, _, n, c, _, _, _, get, made⟩ := work
  cases c with
  | Not => exact raise made (by intro rd eq; cases Result.ok_injective eq; simp [reqDraftIdLens])
  | More => exact take made (by simpa using ranges.list get)
  | Some k =>
    exact take made ((Nat.mul_le_mul_right _ (min_le_right _ _)).trans (ranges.list get))

theorem violationDraft {vs id} (put : h.intern (.Violation vs) = ok (id,hv))
    (small : CellsSmall hv) (limit : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  refine ⟨Replay.intern_ok_len put, ?_⟩
  intro inv spare
  have made := Replay.intern_ok_light inv put spare
  refine ⟨Replay.lightInv_of_internLight made, made.1, ?_⟩
  obtain ⟨c, get, view⟩ := made.2.2.2.2.1
  apply NewRanges.intern inv put spare
  have actual := (view_eq_ok_iff ..).mp view
  have cap := small c (List.mem_of_getElem? get)
  cases c <;> try exact False.elim actual
  rename_i span
  simp only [DraftRanges]
  rw [actual.2, spanOf_length actual.1]
  exact (Nat.mul_le_mul_right _ (show span.len.val ≤ hv.cells.val.length from cap)).trans limit

theorem strictFailure {os o} (work : StrictSources h os (.Violation o) hv)
    (small : CellsSmall hv) (limit : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  obtain ⟨_, _, _, _, _, _, _, _, put⟩ := work o rfl
  exact violationDraft put.1 small limit

theorem range {vs} (work : RangeOrder h vs hv) : RangeWrites h hv := by
  obtain ⟨_, _, _, cmp, _, _, _, _, _, _, put⟩ := work
  refine intern put.1 ?_
  split <;> trivial

theorem booleanMember {vs o} (work : MemberWrite h vs o hv) : RangeWrites h hv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, put, _⟩ := work
  exact intern put.1 trivial

theorem lookup {ctx frame vs o} (work : LookupPath ctx h frame vs o hv)
    (cap : (vs.val.length - 1) * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, found, _, _, keys, _, _, _, _, _, _, _, _, result⟩ := work
  cases found with
  | none =>
    obtain ⟨_, _, copied, _, made⟩ := result
    refine raise made ?_
    intro rd eq
    cases Result.ok_injective eq
    simpa [reqDraftIdLens, copied, keys] using cap
  | some =>
    obtain ⟨_, _, _, _, put, _⟩ := result
    exact intern put.1 trivial

end RangeWrites

/-- Only the branch selected by the current expression can incur these additional writes. -/
def OperatorRanges (h hv : eval.heap.Heap) : ir.program.Node → Prop
  | .List es _ | .Violate _ es _ | .Lookup _ es => es.val.length * idBytes ≤ AddressWidth.w32.roomLimit
  | .Append .. | .Unit .. | .Prim ..
  | .Given .. | .Filter .. | .Sort .. | .Sum .. | .Product .. =>
      RangeWrites h hv
  | _ => True

theorem step_ranges {ctx h m p s hv} (work : RawWork ctx h m p s hv)
    (ranges : HeapRanges h)
    (done : ∀ rs o, s = .Done rs o → CellsSmall hv ∧ hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (budget : ∀ n, ctx.program.exprs.nodes.val[p.expr.val]? = some n → OperatorRanges h hv n) :
    RangeWrites h hv := by
  obtain ⟨call, _, n, slot, _, made⟩ := work
  specialize budget n slot
  unfold eval.steps.step eval.steps.step_with_reads at call
  obtain ⟨node, index, call⟩ := (bind_eq_ok ..).mp call
  cases Option.some.inj ((QueryCanon.vec_index_eq_ok index).symm.trans slot)
  cases n with
  | Number =>
    obtain ⟨_, _, _, ⟨_, _, _, _, put⟩, _⟩ := made
    exact .intern put.1 trivial
  | Boolean | Text =>
    obtain ⟨_, put, _⟩ := made
    exact .intern put.1 trivial
  | SelfInstance =>
    obtain ⟨_, _, _, put, _⟩ := made
    exact .intern put.1 trivial
  | Name =>
    obtain ⟨_, _, member⟩ := made
    exact .member member
  | Project =>
    obtain ⟨x, _, get⟩ := made
    cases x with
    | none => subst hv; exact .same _
    | some x =>
      cases x with
      | Violation => subst hv; exact .same _
      | Val =>
        obtain ⟨_, _, member⟩ := get
        exact .member member
  | Binder | Choose =>
    obtain ⟨_, _, call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact .same _
  | List => exact .literal made (by simpa [OperatorRanges] using budget)
  | Map => exact .map made ranges
  | First | Last =>
    simp only [step_list_operator, index, bind_ok] at call
    exact .endRead made.1 call
  | SizeOf => exact .size made
  | Apply => exact .application made
  | And | Or | Any | All | Find | Unique | Index => exact False.elim made
  | Lower | Upper | Range | Member | Top =>
    simp only [step_list_operator,index,bind_ok] at call
    obtain ⟨v, mk, call⟩ := (bind_eq_ok ..).mp call
    have finish := made.2 v mk
    obtain ⟨es,make,_,_,ps,g,places,_,get,_,post⟩ := made.1
    cases Result.ok_injective (make.symm.trans mk)
    simp only [eval.steps.step_strict, places, get, bind_ok] at call
    cases g with
    | Need => cases Result.ok_injective call; exact .same _
    | Got os =>
      obtain ⟨res,heap,test,srcs,_⟩ := post os rfl
      simp only [test,bind_ok,Std.uncurry_apply_pair] at call
      cases res with
      | Violation o =>
        cases Result.ok_injective call
        exact .strictFailure srcs (done _ _ rfl).1 (done _ _ rfl).2
      | Values vs =>
        obtain ⟨o, act, rest⟩ := finish ps os vs heap places get test
        first
        | (obtain ⟨rfl, _⟩ := rest; exact .same _)
        | exact .range rest.1
        | exact .booleanMember act
        | exact .top act ranges
  | Violate goal es ty =>
    obtain ⟨⟨ps,g,places,psPath,get,gather,post⟩,finish⟩ := made
    simp only [eval.steps.step_violate, places, get, bind_ok] at call
    cases g with
    | Need => cases Result.ok_injective call; exact .same _
    | Got os =>
      obtain ⟨res,heap,test,srcs,values⟩ := post os rfl
      simp only [test,bind_ok,Std.uncurry_apply_pair] at call
      cases res with
      | Violation o =>
        cases Result.ok_injective call
        exact .strictFailure srcs (done _ _ rfl).1 (done _ _ rfl).2
      | Values vs =>
        obtain ⟨o, act, _⟩ := finish ps os vs heap places get test
        have vlen : vs.val.length = os.val.length := by simpa using (values vs rfl).2.1
        have olen : os.val.length = ps.val.length := by simpa using gather.2.1
        have plen : ps.val.length = es.val.length := by simpa using psPath.2.1
        refine .raise act ?_
        intro rd eq
        cases Result.ok_injective eq
        simpa [reqDraftIdLens, vlen, olen, plen, OperatorRanges] using budget
  | Lookup t ks =>
    obtain ⟨head,es,start,_,loop,keys,⟨ps,g,places,psPath,get,gather,post⟩,finish⟩ := made
    simp only [step_list_operator,index,bind_ok,step_lookup,start,loop,places,get] at call
    cases g with
    | Need => cases Result.ok_injective call; exact .same _
    | Got os =>
      obtain ⟨res,heap,test,srcs,values⟩ := post os rfl
      simp only [test,bind_ok,Std.uncurry_apply_pair] at call
      cases res with
      | Violation o =>
        cases Result.ok_injective call
        exact .strictFailure srcs (done _ _ rfl).1 (done _ _ rfl).2
      | Values vs =>
        obtain ⟨o, act, _⟩ := finish ps os vs heap places get test
        have vlen : vs.val.length = os.val.length := by simpa using (values vs rfl).2.1
        have olen : os.val.length = ps.val.length := by simpa using gather.2.1
        have plen : ps.val.length = es.val.length := by simpa using psPath.2.1
        have elen : es.val.length = 1 + ks.val.length := by
          simpa [Replay.vec_push_ok_val start] using keys.2.1
        exact .lookup act (by simpa [OperatorRanges, vlen, olen, plen, elen] using budget)
  | Append | Unit | Prim | Given
  | Filter | «Sort» | Sum | Product => exact budget

end Lemma.Link.QuerySearch
