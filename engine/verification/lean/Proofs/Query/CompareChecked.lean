module
public import Proofs.Query.WorldRecordReads
public import Proofs.Query.WayPlaceWrites
public import Proofs.Query.WorldCompare
public import Proofs.Query.WalkRowStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Classical

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open WorldId WorldStorage plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World}
    {W : eval.query.world.World} {ps : List Place} {h : heap.Heap}
    {R E : Place → ARec} {π : Place} {pi : outcome.Place} {i : Usize}

/-- Widening needs no comparison storage. An accepting round first copies the
    reads, adds the places along each way and schedules their union. It may
    then intern and schedule a late operand. -/
theorem RecordHost.compare_checked (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (stage : Stage c w) (A : WorldEnsure.At nodes c w R E i.val π pi W h ps)
    (post : w.cut → (∀ o, w.out π o → Late.MayOut w π o) ∧ ∀ t, w.elem π t → Late.ElemFrom w π t)
    {r : Record} (exactRec : w.cut → ExactRec nodes h ps W.ways w π r)
    (size : ps.length + ps.length + 1 ≤ bound) (ways : W.ways.ways.val.length * 2 ≤ bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    W.compare (RoundBuffer.Blanket host) h i r state ⦃ z =>
      WorldEnded m live prior Halt.Stop (do
        let (a,t,_) ← W.compare Lemma_irEvalQueryWorldRoundBuffer h i r ()
        ok (a,t)) z ⦄ := by
  have inv := A.known.core
  unfold eval.query.world.World.compare
  rw [Lemma.Link.QueryGraph.kind_eq',bind_ok]
  by_cases widen : W.kind = .Widening
  · simp only [widen,decide_true,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have cut : w.cut := inv.kind.mp (by cases test : W.kind <;> simp_all)
  have exactRec := exactRec cut
  obtain ⟨priorRec,old,judge⟩ := judge_spec A cut (post cut) exactRec
  obtain ⟨same,decideLate,-⟩ := spec_imp_exists judge
  obtain ⟨a,⟨-,-,-,⟨xs,ys,rx,ry,px,reads⟩,-⟩,exactA,valid,-⟩ := exactRec
  have py : ∀ j ∈ ys, j < W.ways.ways.val.length := fun j hj => valid j (by rw [ry.1]; exact hj)
  have nx := nodup_lt_length rx.2.1 px
  have room := layout.room
  obtain ⟨as',a1,s,⟨copy,get,live1,pass1,base⟩ | ⟨reason,get,stop⟩⟩ :=
    b.merge.decision_copy b.width here paid r.reads (by rw [idSetRep_length rx]; omega) layout.room
  all_goals
    simp only [decide_eq_false widen,Bool.false_eq_true,↓reduceIte,
      get,uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  case inr =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .stopped paid (a1.layout layout.cells layout.start) stop rfl
  have copySpec := idSet_copy_spec rx (by omega)
  rw [try_copy_eq] at base
  obtain ⟨dst,directCopy,eq⟩ := (bind_eq_ok ..).mp base
  cases ok_injective eq
  rw [directCopy,spec_ok] at copySpec
  have copied := try_copy_eq r.reads
  rw [directCopy,bind_ok] at copied
  obtain ⟨bs,b1,t,⟨all,visit,live2,pass2,directVisit⟩ | ⟨reason,all,visit,stop⟩⟩ :=
    b.merge.way_places b.width live1 pass1 inv.ways (by omega) ways room copySpec px ry py
  all_goals
    simp only [copied,visit,uncurry,bind_ok]
    refine WorldEnded.after_writes (a1.layout layout.cells layout.start) paid ?_
  case inr =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .stopped pass1 (b1.layout layout.cells layout.start) stop rfl
  have spec := try_ways_places_spec inv.ways inv.placesRoom inv.waysRoom ry py copySpec px
  rw [directVisit,spec_ok] at spec
  obtain ⟨-,zs,rz,pz,mem⟩ := spec
  obtain ⟨ls,rl,pl⟩ := inv.later
  have nz := nodup_lt_length rz.2.1 pz
  have nl := nodup_lt_length rl.2.1 fun j hj => by
    obtain ⟨_,atKey,-⟩ := pl j hj
    exact (List.getElem?_eq_some_iff.mp atKey).1
  obtain ⟨cs,c1,u,⟨changed,later,merge,live3,pass3,directMerge,rs⟩ | ⟨reason,later,merge,stop⟩⟩ :=
    b.merge.way_set b.width live2 pass2 rl rz (by omega) room
  all_goals
    simp only [directVisit,merge,uncurry,bind_ok]
    refine WorldEnded.after_writes (b1.layout layout.cells layout.start) pass1 ?_
  case inr =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .stopped pass2 (c1.layout layout.cells layout.start) stop rfl
  obtain ⟨p,read,hp,-⟩ := spec_imp_exists (placeTable_place_spec inv.table A.at_)
  obtain ⟨o,late,which⟩ := spec_imp_exists (late_list_spec inv.nodesEq A.known.wf hp)
  simp only [directMerge,read,late,uncurry,bind_ok]
  rcases which with ⟨rfl,-⟩ | ⟨lp,ρ,rfl,_,operand⟩
  · cases same <;> simp only [vec_index_ok old,decideLate,bind_ok,uncurry,↓reduceIte,
      Bool.false_eq_true,spec_ok] <;> exact .granted (c1.layout layout.cells layout.start) live3 pass3 rfl
  have good : ∀ j ∈ idUnion ls zs, ∃ σ, ps[j]? = some σ ∧ Late.GoodP w c.ann σ := by
    intro j hj
    rcases mem_idUnion.mp hj with key | key
    · exact pl j key
    have occ := List.getElem?_eq_getElem (pz j key)
    exact ⟨_,occ,(stage.fam.ranked.read A.good
      ((exactA.reads _).mpr (.inl ((reads _).mpr ⟨j,occ,(mem j).mp key⟩)))).1⟩
  have current : WorldCore nodes c w {W with later := later} h ps :=
    { inv with later := ⟨_,rs,good⟩ }
  refine WorldEnded.after_writes (c1.layout layout.cells layout.start) pass2 ?_
  simp only [Std.bind_assoc]
  refine spec_bind (b.checked_rule_id live3 pass3 current operand (by omega) layout) ?_
  rintro ⟨result,out,v⟩ ⟨ds,d1,ans⟩
  dsimp only at ans ⊢
  rcases ans with ⟨live4,pass4,run⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [from_halt,uncurry,bind_ok,spec_ok]
    exact .stopped pass3 d1 stop rfl
  rw [try_rule_eq,run,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,uncurry,bind_ok,spec_ok]
    exact .granted d1 live4 pass4 rfl
  | Ok j =>
  obtain ⟨laterEq,_,_,_,_,_,_,_,prev⟩ := rule_fields current operand run
  have validOld := QueryWays.pre_get prev old
  have count := nodup_lt_length rs.2.1 fun l hl => by
    obtain ⟨_,atKey,-⟩ := good l hl
    exact (List.getElem?_eq_some_iff.mp atKey).1
  have repOut : IdSetRep out.later (idUnion ls zs) := laterEq.symm ▸ rs
  obtain ⟨es,e1,z,⟨_,dst,ins,ready,passed,direct⟩ | ⟨reason,dst,ins,stop⟩⟩ :=
    b.merge.decision_insert b.width live4 pass4 repOut (by omega : (idUnion ls zs).length < bound)
      (by omega) j
  all_goals
    simp only [uncurry,bind_ok,
      RecordBuffer.Blanket.schedule,ins]
    refine WorldEnded.after_writes d1 pass3 ?_
  case inr =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .stopped pass4 (e1.layout layout.cells layout.start) stop rfl
  cases same <;> simp only [
    Lemma_irEvalQueryWorldRecordBuffer.schedule,direct,
    vec_index_ok validOld,decideLate,uncurry,bind_ok,
    ↓reduceIte,Bool.false_eq_true,spec_ok] <;>
      exact .granted (e1.layout layout.cells layout.start) ready passed rfl

end Lemma.Ir.Execution
