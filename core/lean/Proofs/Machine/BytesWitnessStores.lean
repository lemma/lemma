module
public import Proofs.Machine.BytesStoreRun
public import Proofs.Machine.BytesRaise

/-! A suspended visit leaves a bounded heap before any search witnesses
are built. In condition mode the present source precedes both boolean writes. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.query.astep

namespace Lemma.Machine.GlobalBytes

theorem raiseRun {ctx h f req o hv nodes} (wf : WfHeap nodes h) (space : ReqSpace req)
    (call : eval.outcomes.raise ctx h f req = ok (o,hv)) : StoreRun h hv (RaisePath ctx h f req o hv) := by
  have work := Replay.runs_raise (nodes := nodes) ctx f req (fun _ => True) h _ call
  refine ⟨work.2.1,?_⟩
  intro light room
  obtain ⟨inv,ext,-⟩ := work.2.2 light room
  refine ⟨inv,ext,?_⟩
  intro last pre bytes
  have cap := (storePrefix (heapExtends_trans ext pre) bytes).cells
  unfold VecFits cellBytes isizeMax at cap
  exact raisePathPrefix (heapExtends_refl _) wf (by omega) light pre bytes room space call

def WitnessWrites (ctx : eval.context.Ctx) (h : eval.heap.Heap) (q : eval.outcome.Place)
    (rep : eval.query.table.Rep) (mode : Mode) (hv : eval.heap.Heap) : Prop :=
  match rep with
  | .Single _ => hv = h
  | .Plain final _ => if final && (match mode with | .Values => false | _ => true) then
      ∃ o, RaisePath ctx h q.frame .ListNotEmpty o hv else hv = h
  | .Top _ => ∃ o h1, RaisePath ctx h q.frame .Present o h1 ∧
      match mode with
      | .Values => False
      | .Pass => hv = h1
      | .Cond => ∃ a h2 b, DraftCall h1 (.Bool true) a h2 ∧ DraftCall h2 (.Bool false) b hv

theorem witnessWrites {ctx h q rep mode ws hv nodes} (wf : WfHeap nodes h)
    (call : witnesses ctx h q rep mode = ok (ws,hv)) :
    StoreRun h hv (WitnessWrites ctx h q rep mode hv) := by
  unfold witnesses at call
  obtain ⟨⟨heap,v⟩,run,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  unfold push_witnesses at run
  cases rep with
  | Single =>
    obtain ⟨w,-,run⟩ := (bind_eq_ok ..).mp run
    cases Result.ok_injective run
    exact .same rfl
  | Plain final parts =>
    cases final <;> cases mode <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    all_goals
      first
      | (obtain ⟨w,-,run⟩ := (bind_eq_ok ..).mp run
         cases Result.ok_injective run
         exact .same rfl)
      | (obtain ⟨⟨heap,v⟩,act,run⟩ := (bind_eq_ok ..).mp run
         obtain ⟨w,-,run⟩ := (bind_eq_ok ..).mp run
         cases Result.ok_injective run
         obtain ⟨⟨o,h1⟩,raise,act⟩ := (bind_eq_ok ..).mp act
         obtain ⟨u,-,act⟩ := (bind_eq_ok ..).mp act
         cases Result.ok_injective act
         unfold final_witness at raise
         exact (raiseRun wf (by intro t eq; cases eq) raise).map fun path => ⟨o,path⟩)
  | Top parts =>
    obtain ⟨⟨heap,v⟩,act,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨w,-,run⟩ := (bind_eq_ok ..).mp run
    cases Result.ok_injective run
    cases mode with
    | Values => exact (fail_not_ok act).elim
    | Pass =>
      obtain ⟨⟨o,h1⟩,raise,act⟩ := (bind_eq_ok ..).mp act
      obtain ⟨u,-,act⟩ := (bind_eq_ok ..).mp act
      cases Result.ok_injective act
      unfold present_witness at raise
      exact (raiseRun wf (by intro t eq; cases eq) raise).map fun path => ⟨o,_,path,rfl⟩
    | Cond =>
      obtain ⟨⟨o,h1⟩,raise,act⟩ := (bind_eq_ok ..).mp act
      obtain ⟨u,-,act⟩ := (bind_eq_ok ..).mp act
      obtain ⟨⟨a,h2⟩,yes,act⟩ := (bind_eq_ok ..).mp act
      obtain ⟨v,-,act⟩ := (bind_eq_ok ..).mp act
      obtain ⟨⟨b,h3⟩,no,act⟩ := (bind_eq_ok ..).mp act
      obtain ⟨w,-,act⟩ := (bind_eq_ok ..).mp act
      cases Result.ok_injective act
      unfold present_witness at raise
      unfold eval.cells.value_bool at yes no
      exact (raiseRun wf (by intro t eq; cases eq) raise).join
        ((StoreRun.intern yes).join (.intern no) And.intro) fun path both => ⟨o,h1,path,a,h2,b,both⟩

end Lemma.Machine.GlobalBytes
