module
public import Proofs.ExecutionReadKeys
public import Proofs.Steps.KeyedLoops

/-! Storage of the row offsets and of the empty ranges in a key.
Invalid row layouts end the parse without inspecting another field. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

abbrev KeyRowsCost (n : Nat) := KeyRowsWrites n ComparisonWrites

theorem KeyRowsCost.layout {bits n events} (record : KeyRowsCost n events)
    (room : n * 24 < 2 ^ (bits - 1)) (limbs : 2048 * 4 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | row size len => exact Growth.push_layout _ (lt_of_le_of_lt (Nat.mul_le_mul len size) room)
  | part size len =>
    exact Growth.push_layout _ (lt_of_le_of_lt (Nat.mul_le_mul len (size.trans (by decide))) room)
  | order cost => exact comparison_layout cost limbs
  | append _ _ left right => exact left.append right

structure KeyRowsHost (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) extends KeyScanHost host m live where
  rowStride : Usize
  rowSize : rowStride.val ≤ 24
  rows : SlotsAt heap.Row host m live rowStride

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h : heap.Heap} {ctx : context.Ctx}
    {vs : Slice Usize}

namespace KeyRowsHost

def Returns (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (n : Nat) (call : CopyTrace.Call T M) (value : T) : Prop :=
  ∃ writes, KeyRowsCost n writes ∧ ∃ next,
    (call = ok (.Ok value,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    ∃ reason, call = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason

theorem Returns.done (here : live state prior) (paid : Passed m prior) (n : Nat) (value : T) :
    Returns m live prior n (ok (.Ok value,state)) value :=
  ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩

private theorem parse_loop {state : M} {prior : List Event} (b : KeyRowsHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {rows : alloc.vec.Vec heap.Row} {i : Usize} {good : Bool} {result : Option (alloc.vec.Vec heap.Row)}
    (count : rows.val.length ≤ i.val)
    (ordinary : keyed.try_parse_rows_loop directRows ctx.program ctx.annotations ctx.tables
      ctx.request h vs () rows good i = ok (.Ok result,())) :
    Returns m live prior vs.val.length
      (keyed.try_parse_rows_loop (plan.typing.Slot.Blanket heap.Row host)
        ctx.program ctx.annotations ctx.tables ctx.request h vs state rows good i) result := by
  unfold keyed.try_parse_rows_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  rw [keyed.try_parse_rows_loop.body] at ordinary ⊢
  cases hg : good with
  | false =>
    simp [hg] at ordinary
    simp only [Bool.false_eq_true,ite_false,bind_ok]
    subst result
    exact Returns.done here paid _ _
  | true =>
    simp only [hg,ite_true] at ordinary ⊢
    by_cases more : i < vs.len
    case neg =>
      simp [more] at ordinary
      simp only [more,ite_false,bind_ok]
      subst result
      exact Returns.done here paid _ _
    have hl := Slice.len_val vs
    have lt : i.val < vs.val.length := by scalar_tac
    have get := typ_slice_index vs i _ (List.getElem?_eq_getElem lt)
    simp only [more,ite_true,get,bind_ok,Std.bind_assoc] at ordinary ⊢
    obtain ⟨inst,read,ordinary⟩ := (bind_eq_ok ..).mp ordinary
    rw [read,bind_ok]
    cases inst with
    | none =>
      simp only [bind_ok] at ordinary ⊢
      exact parse_loop b width here paid (good := false) count ordinary
    | some id =>
      simp only [Std.bind_assoc] at ordinary ⊢
      obtain ⟨d,defn,ordinary⟩ := (bind_eq_ok ..).mp ordinary
      obtain ⟨opt,member,ordinary⟩ := (bind_eq_ok ..).mp ordinary
      simp only [defn,member,bind_ok]
      cases opt with
      | none =>
        simp only [bind_ok] at ordinary ⊢
        exact parse_loop b width here paid (good := false) count ordinary
      | some found =>
        simp only [Std.bind_assoc] at ordinary ⊢
        obtain ⟨start,next,ordinary⟩ := (bind_eq_ok ..).mp ordinary
        obtain ⟨rest,remain,ordinary⟩ := (bind_eq_ok ..).mp ordinary
        simp only [next,remain,bind_ok]
        by_cases short : rest < alloc.vec.Vec.len found.key
        · simp only [short,ite_true,bind_ok] at ordinary ⊢
          exact parse_loop b width here paid (good := false) count ordinary
        let row : heap.Row := ⟨id,start,alloc.vec.Vec.len found.key⟩
        have few : rows.val.length < vs.val.length := by omega
        obtain ⟨g,s,⟨dst,save,put,alive,pass⟩ | ⟨reason,failed,stop⟩⟩ :=
          SlotsAt.write b.rows (v := rows) width here paid row (by scalar_tac)
        all_goals dsimp only [row] at *
        case inr =>
          refine ⟨_,.row (g := g) b.rowSize few,s,.inr ⟨reason,?_,stop⟩⟩
          simp only [short,ite_false,failed,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          simp
        simp only [short,ite_false,Std.bind_assoc,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
          save,put,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
        obtain ⟨length,add,ordinary⟩ := (bind_eq_ok ..).mp ordinary
        obtain ⟨j,inc,ordinary⟩ := (bind_eq_ok ..).mp ordinary
        simp only [add,inc,bind_ok]
        have plus := (usize_add_eq_ok.mp add).2
        have jump := (usize_add_eq_ok.mp inc).2
        have lt' : i.val < j.val := by scalar_tac
        have size : dst.val.length ≤ j.val := by
          rw [Replay.vec_push_ok_val put,List.length_append,List.length_singleton]
          omega
        obtain ⟨_,cost,t,run⟩ := parse_loop b width alive pass (good := true) size ordinary
        refine ⟨_,.append (.row (g := g) b.rowSize few) cost,t,?_⟩
        rw [← List.append_assoc]
        exact run
termination_by if good then vs.val.length - i.val + 1 else 0
decreasing_by
  all_goals simp [hg]
  omega

theorem parse (b : KeyRowsHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {result : Option (alloc.vec.Vec heap.Row)}
    (ordinary : keyed.try_parse_rows directRows ctx h vs () = ok (.Ok result,())) :
    Returns m live prior vs.val.length
      (keyed.try_parse_rows (plan.typing.Slot.Blanket heap.Row host) ctx h vs state) result := by
  exact parse_loop b width here paid (by simp [alloc.vec.Vec.new]) ordinary

end KeyRowsHost
end Lemma.Ir.Execution
