module
public import Proofs.Query.GlobalPlacesChecked
public import Proofs.Query.GlobalPublish
public import Proofs.Query.SpanUnits
public import Proofs.Query.GlobalDirect
public import Proofs.Query.GlobalStartChecked
public import Proofs.Query.GlobalCollect
public import Proofs.Query.GlobalSiteChecked
public import Proofs.Query.SizeGlobalWalk
public import Proofs.Query.GlobalReads

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec

open Globals

open Aeneas.Std.ControlFlow

variable {C : Caps} {ctx : context.Ctx} {S : Start} {P fee g : Nat} {rt : Rate}

variable {setSize edgeSize : Usize}

open Lemma.Link.Lists TableSpec

open RoomUnit Meas QueryHnf Hnf QueryWorld

set_option maxHeartbeats 6500000 in
theorem WalkHost.global_reads {header edge Ustride integer pivot : Usize} {abi : InferenceLayout}
    (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (sets : SlotsAt IdSet host m live setSize) (edges : SlotsAt StepE host m live edgeSize)
    (setBytes : bound * setSize.val < 2 ^ (m.bits - 1))
    (edgeBytes : bound * edgeSize.val < 2 ^ (m.bits - 1))
    (sites : SiteHost host m live word entry header edge)
    (candidates : CandidateHost host m live word entry Ustride bound)
    (physical : ObservedHost host m live abi) (native : abi.Native)
    (terms : FreshHost (Usize × plan.measures.Wide) host m live abi.term)
    (axes : ColumnHost host m live word measureLimit)
    (headers : FreshHost (alloc.vec.Vec eval.query.hnf.Integer) host m live abi.row)
    (coeff : FreshHost eval.query.hnf.Integer host m live integer) (size : integer.val ≤ 48)
    (limbs : FreshHost U32 host m live 4#usize)
    (pivots : FreshHost eval.query.hnf.Pivot host m live pivot) (pivotSize : pivot.val ≤ 48)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (R : Rest C ctx nodes c S W heap ps) (kind : W.kind = .Widening)
    {d l : Usize} {Φ : Frame} {fb : Option Expr}
    (hπ : ps[id.val]? = some ⟨Φ, .given l.val fb⟩)
    (hm : Late.MadeP (wide c) c.ann S ⟨Φ, .given l.val fb⟩)
    (hd : Φ.instance.definition = d.val)
    (member : ∃ D x, c.prog.definitions[d.val]? = some D ∧ D.member l.val = some x)
    {U : Nat} (cap : UnitsCap ctx U)
    (rows : defRowsFrom W.ctx.program.definitions.val 0 ≤ bound)
    (work : c.prog.unitWork c.ann ≤ stepRoom)
    (capacity : C.walk + walkAdds C U ≤ bound) (allEdges : C.walk * walkAdds C U ≤ bound)
    (space : 18 * (owed c S P rt (fee + walkAdds C U) W heap ps + unitAdds C (walkAdds C U) + 1) + 1 ≤ bound)
    (here : live state prior) (paid : Passed m prior) :
    globalCall host W heap d l state ⦃ globalResult m live prior W heap d l ⦄ := by
  have rep := R.rep
  have env := RoomUnit.vEnv_of_rep rep.ctx rep.wfCtx V.rep V.setup.planned.hshaped
  obtain ⟨o,lookup,key⟩ := spec_imp_exists (get_spec W.globals (d,l,0#usize) (rep.globals kind).1.1)
  have held0 : held W heap < bound := by
    have := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := fee + walkAdds C U) W heap ps
    omega
  unfold held at held0
  cases o
  case some k =>
    obtain ⟨s,xs,index,valid,range,spells⟩ := (rep.globals kind).2 d.val l.val k.val
      (by simpa using key.symm)
    have reads : PlacesOf ps s (GlobalRead (c.widening c.ann) d.val l.val) :=
      ⟨xs,valid,range,fun ρ => (spells ρ).symm⟩
    exact b.records.global_hit layout.arrays here paid lookup index
      (reads.length.trans (by rw [← rep.table.1.length_eq]; omega))
  unfold globalCall globalResult eval.query.world.World.global_reads eval.query.world.World.try_global_reads
  simp only [lookup,bind_ok]
  refine spec_bind (candidates.nameable_units sites physical native terms axes headers coeff size limbs
    pivots pivotSize here paid env V.rep.2.1 V.setup.planned.hshaped member rows work) ?_
  rintro ⟨res,mid⟩ ⟨xs,fit,result⟩
  rcases result with ⟨active,pass,direct⟩ | ⟨reason,eq,stop,_⟩
  case inr =>
    change res = .Err reason at eq
    subst res
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped paid fit stop rfl
  simp only at direct active pass
  simp only [direct,uncurry,bind_ok]
  refine WorldEnded.after_writes fit paid ?_
  cases res
  case Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  case Ok units =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    have directUnits : eval.query.graph.nameable_units W.ctx d l = ok (.Ok units) := by
      unfold eval.query.graph.nameable_units
      simp only [direct,bind_ok,uncurry]
    have sem := nameable_units_spec env d l member
    rw [directUnits,spec_ok] at sem
    by_cases empty : units.val = []
    · have check : alloc.vec.Vec.is_empty units = ok true := by simp [alloc.vec.Vec.is_empty, empty]
      simp only [check,bind_ok,↓reduceIte]
      obtain ⟨next,⟨s,new,active1,pass1,blank⟩ | ⟨reason,new,stop⟩⟩ :=
        b.records.merge.empty_decision b.records.width active pass
      all_goals have seed := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout layout.arrays.cells layout.arrays.start
      case inr =>
        simp only [new,uncurry,bind_ok,WorldId.from_err,spec_ok]
        exact .stopped pass seed stop rfl
      have valid := idSet_new_spec
      rw [blank,spec_ok] at valid
      simp only [new,direct_new_ids,blank,direct_keep_globals,uncurry,bind_ok,Std.bind_assoc]
      refine WorldEnded.after_writes seed pass ?_
      have small : s.items.val.length ≤ bound := by rw [idSetRep_length valid]; simp
      obtain ⟨wf,keys⟩ := (rep.globals kind).1
      exact b.records.global_save sets layout.arrays setBytes active1 pass1 d l s small wf
        (by omega) (by omega)
    · have check : alloc.vec.Vec.is_empty units = ok false := by simp [alloc.vec.Vec.is_empty, empty]
      simp only [check,bind_ok,Bool.false_eq_true,↓reduceIte]
      obtain ⟨gate,hu,closure⟩ := units_gate sem empty
      have leaf := gate_no_leaf gate hd (Φ := Φ) (fb := fb)
      obtain ⟨pi,_,placeRep⟩ := Lemma.Link.forall₂_getElem?' rep.table.1 hπ
      have hl : Post (eval.query.graph.nameable_units W.ctx d l) _ := R.held.same ▸ cap d l
      have length : units.val.length ≤ U := (hl.out directUnits).2 _ rfl
      have pos : U ≠ 0 := fun h => empty (List.eq_nil_of_length_eq_zero (by omega))
      have hg : globalChildren C (alloc.vec.Vec.deref units).val.length ≤ walkAdds C U := by
        rw [deref_val]; unfold walkAdds; rw [ite_eq_right pos]; unfold globalChildren; omega
      refine spec_bind (b.unit_places sites layout sets edges setBytes edgeBytes V visit hm leaf hu hg
        capacity allEdges active pass R hπ placeRep kind space) ?_
      rintro ⟨out,t,h,u⟩ ⟨ys,fit1,status⟩
      rcases status with ⟨active1,pass1,run⟩ | ⟨reason,eq,stop,_⟩
      case inr =>
        change out = .Err reason at eq
        subst out
        simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
        exact .stopped pass fit1 stop rfl
      simp only at active1 pass1 run
      simp only [direct_unit_places,run,bind_ok,uncurry,direct_keep_globals,Std.bind_assoc]
      refine WorldEnded.after_writes fit1 pass ?_
      cases out
      case Err reason =>
        simp only [bind_ok,uncurry,WorldId.from_err,spec_ok]
        exact .granted (writes := []) (by simp [Addressable]) (by simpa using active1)
          (by simpa using pass1) rfl
      case Ok s =>
        simp only [bind_ok, Std.bind_assoc]
        have clean := unit_places_spec V.setup V.rep V.step rep kind R.wf hπ placeRep
          (Late.goodP_whole.mp hm.1) leaf hu closure
        rw [run,spec_ok] at clean
        obtain ⟨ps1,rep1,ext,reads⟩ := clean
        obtain ⟨_,_,cost,_⟩ := ((unit_places_owed V R hπ placeRep hm leaf hu hg).out run).2 s rfl
        dsimp only at rep1 ext cost
        have small : held t h < bound := by
          exact lt_of_le_of_lt ((held_le_owed _ _ _).trans cost) (by omega)
        unfold held at small
        obtain ⟨wf,keys⟩ := (rep1.globals (ext.kind.trans kind)).1
        exact b.records.global_save sets layout.arrays setBytes active1 pass1 d l s
          (reads.length.trans (by rw [← rep1.table.1.length_eq]; omega)) wf (by omega) (by omega)

end Lemma.Ir.Execution
