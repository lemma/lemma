module
public import Proofs.Query.DirectChildren
public import Proofs.Query.RuleKey
public import Proofs.Query.OperandWrites
public import Proofs.Query.WorldRecordReads
public import Proofs.Query.DirectRun

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open QuerySearch eval.query.astep plan.occurrences.Direct.Insts

/-- Interning a rule read grows the parallel vectors by at most one slot.
    Repeated reads keep the same physical index. -/
theorem insert_growth (inv : WorldCore nodes c w W h ps) (hp : PlaceRep nodes h p ρ)
    {s t : IdSet} {out : eval.query.world.World} {u : Unit}
    (call : Lemma.Link.WorldStorage.directInsert W p s = ok (.Ok u,out,t)) :
    out.finished.val.length ≤ ps.length + 1 := by
  obtain ⟨⟨r,w1⟩,run,ps1,n,⟨few,-⟩,_,len,current,_⟩ :=
    spec_imp_exists (WorldId.world_id_growth inv hp)
  rw [insert_eq,rule_eq,run,bind_ok] at call
  cases r <;> simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    from_halt,ok.injEq,Prod.mk.injEq] at call
  · obtain ⟨⟨_,_⟩,_,answer⟩ := (bind_eq_ok ..).mp call
    simp only [uncurry,ok.injEq,Prod.mk.injEq] at answer
    obtain ⟨_,rfl,_⟩ := answer
    rw [current.finishedLen,len]
    omega
  · cases call.1

theorem RecordHost.checked_insert_id (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (inv : WorldCore nodes c w W h ps) (hp : PlaceRep nodes h p ρ)
    {s : IdSet} {S : Place → Prop} (seen : PlacesOf ps s S)
    (few : ps.length < bound) (layout : RecordLayout m place flag record row bound) :
    eval.query.world.World.try_insert_id (RecordBuffer.Blanket host) W p s state ⦃ r =>
      ReadEnded m live prior
        (eval.query.world.World.try_insert_id Lemma_irEvalQueryWorldRecordBuffer W p s ()) r ⦄ := by
  conv => lhs; unfold eval.query.world.World.try_insert_id
  refine spec_bind (b.checked_rule_id here paid inv hp few layout) ?_
  rintro ⟨result,out,next⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped paid space stop rfl
  cases result
  case Err =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    refine WorldEnded.granted space active pass ?_
    simp only [try_insert_eq,insert_eq,same,
      bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,from_halt]
  case Ok i =>
    obtain ⟨ids,rep,valid,_⟩ := seen
    have count := (nodup_lt_length rep.2.1 valid).trans_lt few
    have room := layout.room
    obtain ⟨ys,charge,s1,⟨added,dst,insert,ready,passed,direct⟩ | ⟨reason,discard,insert,stop⟩⟩ :=
      b.merge.decision_insert b.width active pass rep count (by omega) i
    case inr =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        RecordBuffer.Blanket.schedule,insert,query.astep.lists.allocated,from_halt,spec_ok]
      exact WorldEnded.prepend (.stopped pass (charge.layout layout.cells layout.start) stop rfl)
        space paid
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      RecordBuffer.Blanket.schedule,insert,query.astep.lists.allocated,spec_ok]
    refine WorldEnded.prepend (.granted (charge.layout layout.cells layout.start) ready passed ?_)
      space paid
    simp only [try_insert_eq,insert_eq,same,
      bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,direct]

/-- The suffix budget counts occurrences. A hit can require less than
    its allowance, including when a later occurrence repeats a read. -/
theorem RecordHost.checked_insert_loop {state : M} {prior : List Event}
    {W : eval.query.world.World} {ps : List Place}
    (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    {s : IdSet} {S : Place → Prop} (seen : PlacesOf ps s S)
    {places : Slice outcome.Place} {i : Usize} {rest : List Place}
    (hp : List.Forall₂ (PlaceRep nodes h) (places.val.drop i.val) rest)
    (few : ps.length + rest.length ≤ bound) :
    try_insert_ids_loop (RecordBuffer.Blanket host) W places s state i ⦃ r =>
      ReadEnded m live prior
        (try_insert_ids_loop Lemma_irEvalQueryWorldRecordBuffer W places s () i) r ⦄ := by
  unfold try_insert_ids_loop
  conv in (loop _ (W,s,(),i)) => rw [loop.eq_1]
  rw [loop.eq_1]
  simp only [try_insert_ids_loop.body]
  by_cases lt : i < Slice.len places
  case neg =>
    simp only [lt,↓reduceIte,bind_ok,spec_ok]
    unfold ReadEnded
    refine .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) ?_
    simp only [bind_ok,uncurry]
  have hi : i.val < places.val.length := by simpa using lt
  have idx : Slice.index_usize places i = ok places.val[i.val] := by
    simp [Slice.index_usize,List.getElem?_eq_getElem hi]
  rw [List.drop_eq_getElem_cons hi] at hp
  cases hp with
  | cons hp tail =>
  rename_i ρ rest
  simp only [List.length_cons] at few
  simp only [lt,↓reduceIte,idx,bind_ok,Std.bind_assoc]
  refine spec_bind (b.checked_insert_id here paid A.known.core hp seen (by omega) layout) ?_
  rintro ⟨result,out,dst,next⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped paid space stop rfl
  obtain ⟨⟨answer,t,rs⟩,call,post⟩ := spec_imp_exists (insert_id_spec A hp seen)
  simp only [try_insert_eq,call,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  simp only [try_insert_eq,call,bind_ok,uncurry]
  cases answer with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact WorldEnded.granted space active pass (by simp only [bind_ok,uncurry])
  | Ok u =>
    obtain ⟨ps1,n,move,known,holds⟩ := post
    have grow := insert_growth A.known.core hp call
    rw [known.core.finishedLen] at grow
    obtain ⟨j,inc,step⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
      (by have := places.property; simp; omega))
    have step : j.val = i.val + 1 := by simpa using step
    rw [← step] at tail
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc]
    exact spec_mono (b.checked_insert_loop active pass (A.next move known) layout holds tail
      (by omega)) fun r later => WorldEnded.prepend later space paid
termination_by places.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
