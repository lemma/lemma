module
public import Proofs.Machine.PlacedFrom
public import Proofs.ExecutionConflict
public import Specification.Ir.PlaceStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution
open Lemma.eval Lemma.Link.PlanRoom Lemma.Ir Lemma.Link.Lists

namespace Lemma.Machine

/-- All successful prefixes and the first denial of a rule scan. A failed
index update has no following place write. -/
inductive PlaceWrites (bound : Nat) : List Event → Prop where
  | empty : PlaceWrites bound []
  | index {prior requests} : PlaceWrites bound prior → MergeWrites (bound+1) requests →
      PlaceWrites bound (prior ++ requests)
  | add {prior requests g stride k} : PlaceWrites bound prior → MergeWrites (bound+1) requests →
      stride ≤ 16 → k ≤ bound →
      PlaceWrites bound (prior ++ placeEvents requests g stride k true)

theorem PlaceWrites.layout {bits bound events} (cost : PlaceWrites bound events)
    (room : (bound + 2) * 96 < 2 ^ (bits - 1)) (start : 16 * 8 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction cost with
  | empty => simp [Addressable]
  | index _ charges ih => exact Addressable.append ih (charges.layout room start)
  | @add _ _ g stride k _ charges size few ih =>
    unfold placeEvents
    simp only [ite_true]
    exact Addressable.append ih (Addressable.append (charges.layout room start)
      (g.push_layout (lt_of_le_of_lt (Nat.mul_le_mul (by omega) (size.trans (by decide))) room)))

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {word entry place : Usize}

structure PlaceHost (host : storage.Storage M) (m : Lemma.Ir.Execution.Machine)
    (live : M → List Event → Prop) (word entry place : Usize) : Prop extends
    MergeHost host m live word entry where
  size : place.val ≤ 16
  rows : SlotsAt outcome.Place host m live place

/-- A scan continues from the caller's last granted event. On refusal the
working set is local to the call and is never published. -/
def PlaceHost.writer (b : PlaceHost host m live word entry place)
    (width : m.bits = Usize.numBits) (prior : List Event) (bound : Nat) (room : bound < Usize.max) :
    PlaceWriter M bound where
  table := table.IndexBuffer.Blanket host
  slot := plan.typing.Slot.Blanket outcome.Place host
  live := fun state => ∃ xs, PlaceWrites bound xs ∧ live state (prior ++ xs) ∧ Passed m (prior ++ xs)
  failed := fun reason => ∃ xs, PlaceWrites bound xs ∧ SC.WriteStop m (prior ++ xs) reason
  start := by
    rintro state t ⟨xs,cost,here,paid⟩ ordinary
    have charge : PlaceWrites bound (xs ++ typeStart word.val) :=
      .index cost (.start b.wordSize)
    obtain ⟨next,⟨create,pass⟩ | ⟨reason,create,denial⟩⟩ := checked_new_index b.slots here paid width ordinary
    · simp [machine.PlaceSet.try_new, table.IndexBuffer.Blanket.index,create,
        core.result.Result.Insts.CoreOpsTry.branch]
      exact ⟨_,charge,by rwa [← List.append_assoc]⟩
    · simp [machine.PlaceSet.try_new, table.IndexBuffer.Blanket.index,create,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨_,charge,by rwa [← List.append_assoc]⟩
  add := by
    rintro state s p added out ⟨xs,cost,here,paid⟩ few len call
    have small : s.index.entries.val.length < bound + 1 := by omega
    unfold directAdd machine.PlaceSet.try_add at call
    simp only [
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store] at call
    obtain ⟨_,first,_⟩ := (HeapSpec.bind_eq_ok ..).mp call
    obtain ⟨_,remembered,_⟩ := (HeapSpec.bind_eq_ok ..).mp first
    obtain ⟨⟨fresh,t⟩,index,_⟩ := (HeapSpec.bind_eq_ok ..).mp remembered
    obtain ⟨writes,charge,next,attempt⟩ := b.mark width here paid small index
    have charged : PlaceWrites bound (xs ++ writes) := .index cost charge
    rcases attempt with ⟨put,alive,pass⟩ | ⟨reason,put,failure⟩
    · simp only [machine.PlaceSet.try_add,
        table.IndexBuffer.Blanket.remember,put,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
      simp only [index,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at call
      cases fresh
      · simp at call
        obtain ⟨rfl,rfl⟩ := call
        simp
        exact ⟨_,charged,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
      · obtain ⟨g,last,status⟩ := SlotsAt.write b.rows width alive pass (v := s.places) p (by omega)
        have events : PlaceWrites bound (xs ++ (writes ++ g.push place.val s.places.val.length)) :=
          .add cost charge b.size few
        rcases status with ⟨dst,store,push,lastLive,lastPaid⟩ | ⟨reason,store,failed⟩
        · simp [push] at call
          obtain ⟨rfl,rfl⟩ := call
          simp [store]
          exact ⟨_,events,by simpa only [List.append_assoc] using lastLive,
            by simpa only [List.append_assoc] using lastPaid⟩
        · simp [store,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨_,events,by simpa only [List.append_assoc] using index_denial failed⟩
    · simp [machine.PlaceSet.try_add,table.IndexBuffer.Blanket.remember,put,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨_,charged,by rw [← List.append_assoc]; exact index_denial failure⟩

theorem PlaceHost.rule_places (b : PlaceHost host m live word entry place) {c : Ctx} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {es : List Entry} {memo : eval.outcome.Memo} {trail : eval.machine.Trail}
    {p : eval.outcome.Place} {π0 : Place}
    (width : m.bits = Usize.numBits) {prior : List Event} {state : M}
    (here : live state prior) (paid : Passed m prior)
    (room : es.length + π0.expr.framedParts.length < Usize.max)
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hm : MemoRep c ctx.program.exprs.nodes.val heap memo es) (hA : IsAnswer c es)
    (hd : Lemma.Bytes.MemoDoubled memo)
    (hk : KeptRep ctx.program.exprs.nodes.val heap trail.reads es)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0) (he : HasEntry es π0)
    (hparts : π0.expr.parts.length ≤ stepRoom) (hmax : 2 ^ 32 - 1 ≤ Usize.max) :
    eval.machine.try_rule_places (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) ctx memo trail p state ⦃ r =>
      ∃ writes, PlaceWrites (es.length + π0.expr.framedParts.length) writes ∧
        match r.1 with
        | .Err reason => SC.WriteStop m (prior ++ writes) reason
        | .Ok out => live r.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
          ∃ ps, PlaceSetRep ctx.program.exprs.nodes.val heap out ps ∧ ps.Nodup ∧
            ps.length ≤ es.length + π0.expr.framedParts.length ∧
            ps.length ≤ Usize.max / 2 + stepRoom ∧ ∀ π, π ∈ ps ↔ RulePlaces es π0 π ⦄ := by
  let writer := b.writer width prior _ room
  have start : writer.live state := ⟨[],.empty,by simpa using here,by simpa using paid⟩
  refine spec_mono (try_rule_places_spec writer state start hn hw hm hA hd hk hp he hparts hmax) ?_
  rintro ⟨result,next⟩ post
  cases result with
  | Err => exact post
  | Ok set =>
    obtain ⟨⟨xs,cost,alive,pass⟩,meaning⟩ := post
    exact ⟨xs,cost,alive,pass,meaning⟩

end Lemma.Machine
