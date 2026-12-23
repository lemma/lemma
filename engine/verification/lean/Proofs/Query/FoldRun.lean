module
public import Proofs.Query.FoldChecked
public import Proofs.Query.DecisionJoin

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QuerySearch eval.query.table eval.query.astep
open AbsStep QueryDepthW QueryDepthW.Family RecordJoin QueryDepthW.Rank WorldEnsure QueryLists
open Classical

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place dense witness : Usize} {bound U : Nat}
    {ctx : context.Ctx} {rr : ReadReps} {w : Late.World} {h : heap.Heap} {A : Annotations}
    {ps πs : List Place} {R : Place → ARec} {π : Place} {loc : outcome.Place} {fold : Fold}

theorem MergeHost.checked_fold (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (choices : ChoiceHost host m live word place dense witness)
    (strict : StrictHost host m live) (entries : FreshHost outcome.Entry host m live dense)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (P : RepsAt w A ⟨ctx,rr⟩ h ps R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val h loc π)
    (hfo : foldOperands w.ctx π = some πs)
    (ho : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) fold.operands.val πs)
    (hvio : fold.violate = foldViolate π.expr)
    (space : ∀ ht, let search := foldSearchAt P Q hfo ht
      SearchSpace search m.bits word place dense witness (alloc.vec.Vec.new _) U ∧
        ∃ κ, Lemma.Size.NodeGrow search.loop ⟨ctx,rr⟩ loc κ ∧
          3 * (h.cells.val.length + Lemma.Size.treeCost search.loop κ) ≤ bound)
    (physical : ∀ state prior, live state prior → StepBuffers host m state prior)
    (retains : ∀ state prior next n writes, live state prior →
      StepAction host m state prior next π n writes none → Passed m (prior ++ writes) →
      live next (prior ++ writes))
    (few : πs.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    try_strict_fold (SearchBuffer.Blanket host) (SearchStep.Blanket host) ctx h rr loc fold state
      ⦃ StepEnded m live prior (fun z =>
        try_strict_fold plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer
          plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep ctx h rr loc fold () =
          ok (z.1,z.2,()) ∧ FoldPost ctx.program.exprs.nodes.val w ps R π πs fold.operands.val h z) ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := P.env.wf.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val h := P.env.wf.2.2.1
  have hkr := Kept.refl hw P.env.small
  have facts := foldFacts_of P.env.fam Q.good (fun m u h => (Q.size m u h).1) hfo
  rw [← hvio] at facts
  obtain ⟨hk, op, f, hR, hS, hf, hrig, hvi⟩ := facts
  unfold try_strict_fold
  obtain ⟨⟨e,t,fl,v,need⟩,scan,hnone,hsome⟩ :=
    spec_imp_exists (strict_fold_loop0_spec hn hw P.reps ho)
  simp only [scan,bind_ok,uncurry]
  cases need with
  | some q =>
    rw [spec_ok]
    refine ⟨[],by simp [Addressable],.inl ?_⟩
    rw [List.append_nil]
    exact ⟨here,paid,rfl,hkr,fun q' hq' => by cases hq'; exact hsome q rfl,
      fun s hs => (nomatch hs),fun res hres => (nomatch hres)⟩
  | none =>
    obtain ⟨hpre,hfl⟩ := hnone rfl
    have topFlag : (if e then ok false else ok t : Result Bool) = ok (!e && t) := by cases e <;> rfl
    have finFlag : (if e then ok false else if fl then ok true else if v then ok fold.violate
        else ok false : Result Bool) = ok (!e && (fl || (v && fold.violate))) := by
      cases e <;> cases fl <;> cases v <;> rfl
    obtain ⟨xs,cx,mid,res⟩ := b.gather_initial (!e && t) (!e && (fl || (v && fold.violate)))
      width here paid
    have sx := cx.layout (by omega) start
    simp only [topFlag,finFlag,bind_ok]
    rcases res with ⟨g,call,active,grants,direct⟩ | ⟨reason,call,denied⟩
    case inr =>
      erw [call,bind_ok]
      simp [uncurry,lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,spec_ok]
      exact ⟨xs,sx,.inr ⟨reason,rfl,denied,denied.denied paid sx⟩⟩
    erw [call,bind_ok]
    simp only [uncurry,lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    apply StepEnded.before sx paid
    obtain ⟨p,hp,hpr⟩ := spec_imp_exists (parts_empty_spec ctx.program.exprs.nodes.val h)
    obtain ⟨idx,hi,hidx⟩ := spec_imp_exists TableSpec.new_spec
    let seed (top flag : Bool) : Gathered := ⟨if top then .Top p else .Plain flag p,
      alloc.vec.Vec.new _,idx,top || flag⟩
    have init : ∀ top flag, Gathered.try_initial directIds top flag () =
        ok (.Ok (seed top flag),()) := by
      intro top flag
      cases top <;> simp [Gathered.try_initial,direct_empty_parts,hp,
        plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,hi,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,seed]
    simp only [show plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer.tableIndexBufferInst =
      directIds from rfl,direct,uncurry,bind_ok]
    rw [init] at direct
    cases ok_injective direct
    have plain : ∀ flag, GatheredRep ctx.program.exprs.nodes.val h (seed false flag)
        (if flag then .plain true AParts.empty else ARep.empty) [] flag := by
      intro flag
      cases flag <;> exact ⟨⟨rfl,hpr⟩,seenRep_nil hidx.1 hidx.2,rfl⟩
    cases e with
    | true =>
      have he : ((readPrefix ps R πs).map fun ρ => (R ρ).rep).any ARep.isEmptyB = true := by
        simp only [foldFlags,Prod.mk.injEq] at hfl
        exact hfl.1.symm
      obtain ⟨a,ha,hb⟩ := List.any_eq_true.mp he
      obtain ⟨ρ,hρ,rfl⟩ := List.mem_map.mp ha
      have impossible : ∀ o, ¬ StepOut w π o := fun o ho =>
        fold_empty (mem_of_mem_readPrefix hρ)
          (fun x hx => (Decide.rep_isEmpty (P.recs ρ (hpre ρ hρ))).mp hb ⟨x,hx⟩) o
          ((stepOut_out hR).mp ho)
      simp only [↓reduceIte,Bool.not_true,Bool.false_and]
      exact b.finish_checked slots width active grants hn hkr ho hR (plain false)
        (exact_congr (clo_congr fun o => ⟨False.elim,impossible o⟩) exact_empty)
        (by simpa using impossible) few room cells start bytes
    | false =>
      simp only [foldFlags,Prod.mk.injEq] at hfl
      have hrp : readPrefix ps R πs = πs := (readPrefix_self_or_stop πs).resolve_right
        fun ⟨ρ,hρ,stop⟩ => List.any_eq_false.mp hfl.1.symm _ (List.mem_map_of_mem hρ) stop.2
      rw [hrp] at hpre hfl
      obtain ⟨he,ht,hfin,hv⟩ := hfl
      have key := fun (sv : ARep) (svAny : Bool) hsv =>
        foldRep_exact (eqv := fun x y => @decide (x = y) (Classical.propDecidable _))
          (fun r s _ _ => by simp) hk hR hS (fun ρ hρ => P.recs ρ (hpre ρ hρ))
          hf hrig fold.violate hvi (sv := sv) (svAny := svAny) hsv
      simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.true_and]
      cases t with
      | true =>
        obtain ⟨hx,ha⟩ := key ARep.empty false (fun _ h' => by rw [← ht] at h'; cases h')
        simp only [foldRep,foldAny,← he,← ht,Bool.false_eq_true,↓reduceIte,
          Bool.not_false,Bool.true_or,Bool.true_and] at hx ha
        simp only [↓reduceIte]
        exact b.finish_checked slots width active grants hn hkr ho hR
          (a := .top AParts.empty) (any := true) ⟨hpr,seenRep_nil hidx.1 hidx.2,rfl⟩
          hx (by simpa using ha) few room cells start bytes
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        cases v with
        | false =>
          obtain ⟨hx,ha⟩ := key ARep.empty false (fun _ _ h' => by rw [← hv] at h'; cases h')
          simp [foldRep,foldAny,← he,← ht,← hv,← hfin] at hx ha
          simp only [Bool.false_and,Bool.or_false,Bool.false_eq_true,↓reduceIte]
          exact b.finish_checked slots width active grants hn hkr ho hR (plain fl)
            hx ha few room cells start bytes
        | true =>
          simp only [↓reduceIte,Bool.true_and]
          cases vio : fold.violate with
          | true =>
            obtain ⟨hx,ha⟩ := key ARep.empty false (fun _ _ _ h' => by rw [vio] at h'; cases h')
            simp [foldRep,foldAny,← he,← ht,← hv,vio] at hx ha
            simp only [↓reduceIte,Bool.or_true]
            exact b.finish_checked slots width active grants hn hkr ho hR (plain true)
              hx (by simpa using ha) few room cells start bytes
          | false =>
            simp only [Bool.false_eq_true,↓reduceIte,Bool.or_false,lift,bind_ok]
            have sr := foldSearchAt P Q hfo ht.symm
            obtain ⟨layout,κ,grow,cap⟩ := space ht.symm
            obtain ⟨⟨res,dst,ms,next⟩,run,ys,sy,post⟩ := spec_imp_exists
              (choices.checked_search strict b entries width active grants sr
                (Array.to_slice (Std.Array.empty outcome.Entry)) (alloc.vec.Vec.new _) rfl
                (by simp) layout physical retains)
            erw [run,bind_ok]
            rcases post with ⟨current,passed,matchCall,charged,sem⟩ | ⟨reason,rfl,stop,denied⟩
            case inr =>
              simp only [uncurry,spec_ok]
              exact ⟨ys,sy,.inr ⟨reason,rfl,stop,denied⟩⟩
            change try_search _ _ h ⟨ctx,rr⟩ loc Mode.Values (Array.to_slice (Std.Array.empty outcome.Entry))
              (alloc.vec.Vec.new _) () = _ at matchCall
            simp only [matchCall,uncurry,bind_ok]
            apply StepEnded.before sy grants
            cases res with
            | Err err =>
              cases err with
              | Need q =>
                obtain ⟨-,σ,ms,tl,-,-,iff,-⟩ := sem
                obtain ⟨hσ,M,rs,o,k,-,hs,hk',-⟩ := sr.miss_step ((iff σ).mp List.mem_cons_self)
                exact absurd (hpre σ (step_reads_fold hfo hs ▸ List.mem_of_getElem? hk')) (by simpa using hσ)
              | Stop s =>
                simp only [spec_ok]
                refine ⟨[],by simp [Addressable],.inl ?_⟩
                rw [List.append_nil]
                exact ⟨current,passed,rfl,sem.1,fun q hq => (nomatch hq),
                  fun s' hs => by cases hs; exact sem.2,fun r hr => (nomatch hr)⟩
            | Ok g =>
              obtain ⟨kept,-,okg,-⟩ := sr.ok sem
              obtain ⟨fit,sv,rs,hgr,hsx,-,hsa⟩ := searchOkF_nil.mp okg
              have left := WorldMono.repRep_mono kept.1 (plain fl).1
              have count : (if fl then ARep.plain true AParts.empty else ARep.empty).size +
                  sv.size ≤ bound := by
                have size := (charged g rfl κ grow).size
                change dst.cells.val.length ≤ h.cells.val.length + Lemma.Size.treeCost sr.loop κ at size
                have := repRep_size hgr.1
                rw [finRep_size]
                omega
              obtain ⟨zs,cz,last,joined⟩ := b.join_reps width left hgr.1 count room current passed
              have sz := cz.layout cells start
              simp only
              rcases joined with ⟨rj,join,live',paid',direct⟩ | ⟨reason,join,stop⟩
              case inr =>
                erw [join,bind_ok]
                simp [uncurry,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from,spec_ok]
                rw [← List.append_assoc prior xs ys]
                exact ⟨zs,sz,.inr ⟨reason,rfl,stop,stop.denied passed sz⟩⟩
              obtain ⟨rj',spec,C,hC,hCs⟩ := spec_imp_exists
                (rep_join_spec_wf kept.2.1 left hgr.1 (by omega))
              have direct' := direct_copy_result
                (call := Rep.try_join directIds (seed false fl).rep g.rep ()) spec
              cases ok_injective (direct.symm.trans direct')
              obtain ⟨hx,ha⟩ := key sv g.any (fun _ _ _ _ => ⟨hsx,hsa⟩)
              simp only [foldRep,foldAny,← he,← ht,← hv,← hfin,vio,Bool.not_false,
                Bool.true_and,Bool.false_or,Bool.false_eq_true,↓reduceIte] at hx ha
              have exactRep := exact_same (ARep.Same.symm' hCs) hx
              have seen := seenRep_mono kept.1 (plain fl).2.1
              have flag : (if (seed false fl).any then ok true else ok g.any : Result Bool) =
                  ok (fl || g.any) := by cases fl <;> rfl
              erw [join,bind_ok]
              change Rep.try_join plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
                (seed false fl).rep g.rep () = _ at direct
              simp only [direct,uncurry,bind_ok,flag]
              apply StepEnded.before sz passed
              exact b.finish_checked slots width live' paid' hn kept ho hR (a := C)
                (any := fl || g.any) ⟨hC,seen,rfl⟩ exactRep ha few room cells start bytes

end Lemma.Ir.Execution
