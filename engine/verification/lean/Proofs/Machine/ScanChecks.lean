module
public import Proofs.Machine.PlaceChecks
public import Proofs.Machine.ScanValue
public import Proofs.Plan.SearchPush

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution
open Lemma.eval Lemma.Link.PlanRoom Lemma.Ir Lemma.Link.Lists

namespace Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {word entry place : Usize}

/-- The seen table, instance table, work stack and pending places all use
the same history. Each table may grow at a different observed capacity. -/
def PlaceHost.scanWriter (b : PlaceHost host m live word entry place)
    (width : m.bits = Usize.numBits) (prior : List Event) (n : Nat) (room : n < Usize.max) :
    ScanWriter M n where
  toPlaceWriter := b.writer width prior n room
  search := context.SearchBuffer.Blanket host
  index := by
    rintro state t ⟨xs,cost,here,paid⟩ ordinary
    have charge : PlaceWrites n (xs ++ typeStart word.val) := .index cost (.start b.wordSize)
    obtain ⟨next,⟨create,pass⟩ | ⟨reason,create,denial⟩⟩ := checked_new_index b.slots here paid width ordinary
    · simp [PlaceHost.writer,table.IndexBuffer.Blanket.index,create]
      exact ⟨_,charge,by rwa [← List.append_assoc]⟩
    · simp [PlaceHost.writer,table.IndexBuffer.Blanket.index,create]
      exact ⟨_,charge,by rwa [← List.append_assoc]⟩
  remember := by
    rintro state t id added out ⟨xs,cost,here,paid⟩ few ordinary
    obtain ⟨writes,charge,next,attempt⟩ :=
      b.mark width here paid (bound := n + 1) (by exact Nat.lt_succ_of_le few) ordinary
    have events : PlaceWrites n (xs ++ writes) := .index cost charge
    rcases attempt with ⟨put,alive,pass⟩ | ⟨reason,put,failure⟩
    · simp [PlaceHost.writer,table.IndexBuffer.Blanket.remember,put]
      exact ⟨_,events,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
    · simp [PlaceHost.writer,table.IndexBuffer.Blanket.remember,put]
      exact ⟨_,events,by rw [← List.append_assoc]; exact index_denial failure⟩
  store := by
    rintro state v id out ⟨xs,cost,here,paid⟩ few ordinary
    obtain ⟨g,next,status⟩ := SlotsAt.write b.ids width here paid (v := v) id (lt_trans few room)
    have events : PlaceWrites n (xs ++ g.push word.val v.val.length) :=
      .index cost (.push b.wordSize (by omega))
    rcases status with ⟨dst,store,push,lastLive,lastPaid⟩ | ⟨reason,store,failed⟩
    · rw [ordinary] at push
      cases ok_injective push
      simp [PlaceHost.writer,store]
      exact ⟨_,events,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
    · simp [PlaceHost.writer,store]
      exact ⟨_,events,by rw [← List.append_assoc]; exact index_denial failed⟩
  push := by
    rintro state s id out ⟨xs,cost,here,paid⟩ okStack few ordinary
    obtain ⟨g,observed⟩ := b.ids s.items here
    let growth : SearchGrowth := ⟨g,g,g⟩
    have events : PlaceWrites n (xs ++ growth.pushes word.val s.items.val.length s.top.val 1) := by
      unfold SearchGrowth.pushes
      rw [Growth.stack_push _ _ _ _ okStack.1]
      split
      · simpa using cost
      · exact .index cost (.push b.wordSize (Nat.lt_succ_of_le okStack.2))
    obtain ⟨next,attempt⟩ := search_push (g := growth) observed here paid width okStack.1
      (lt_trans few room) ordinary
    rcases attempt with ⟨put,alive,pass⟩ | ⟨reason,put,failure⟩
    · simp [PlaceHost.writer,context.SearchBuffer.Blanket.push,put]
      exact ⟨_,events,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
    · simp [PlaceHost.writer,context.SearchBuffer.Blanket.push,put]
      exact ⟨_,events,by rw [← List.append_assoc]; exact index_denial failure⟩

theorem PlaceHost.scan_value (b : PlaceHost host m live word entry place)
    (width : m.bits = Usize.numBits) {prior : List Event} {state : M}
    (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (hN : heap.cells.val.length < Usize.max) {x : Usize} {w : Value}
    (hx : ValueRep nodes heap x.val w) :
    eval.machine.try_scan_value (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) (context.SearchBuffer.Blanket host)
        heap x state ⦃ r =>
      ∃ writes, PlaceWrites heap.cells.val.length writes ∧
        match r.1 with
        | .Err reason => SC.WriteStop m (prior ++ writes) reason
        | .Ok out => live r.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
          (∃ ps, PlaceSetRep nodes heap out.places ps ∧ ps.Nodup ∧
            ∀ π, π ∈ ps ↔ ∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
              w = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩) ∧
          out.instances.val.Nodup ∧
          ∀ j, j ∈ out.instances.val ↔ ∃ y, ReadyReach heap x y ∧ j ∈ heldInstsOf heap y ⦄ := by
  let writer := b.scanWriter width prior _ hN
  have start : writer.live state := ⟨[],.empty,by simpa using here,by simpa using paid⟩
  refine spec_mono (try_scan_value_spec heap writer state start hn hw hN hx) ?_
  rintro ⟨result,next⟩ post
  cases result with
  | Err => exact post
  | Ok set =>
    obtain ⟨⟨xs,cost,alive,pass⟩,meaning⟩ := post
    exact ⟨xs,cost,alive,pass,meaning⟩

end Lemma.Machine
