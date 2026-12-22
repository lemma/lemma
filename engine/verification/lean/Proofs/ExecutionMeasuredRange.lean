module
public import Proofs.ExecutionMeasuredLeaf
public import Proofs.ExecutionRatioRange

/-! The two endpoints are visited left to right. A missing size
returns immediately, including when a previous endpoint succeeded.
When both finish, their read lists remain in that order. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {u : given.MeasuredInput}
    {c : Ctx} {es : List Entry} {Φ : Frame} {l : Nat} {t : Ty} {bound : Nat}
    {r : ir.syntax.RangeOf} {id : Usize} {dim : Dimension} {raw : request.ReqVal}
    {value : ReqVal} {ns : List Nat} {result : outcome.Stepped}

theorem MeasuredResult.prepend {nodes start call writes}
    (initial : SuppliedUnitCost m.bits bound writes) (ext : HeapExtends start h)
    (tail : MeasuredResult m live bound (prior ++ writes) nodes h call result out) :
    MeasuredResult m live bound prior nodes start call result out := by
  obtain ⟨_,charge,next,attempt⟩ := tail
  refine ⟨_,initial.append charge,next,?_⟩
  rw [← List.append_assoc]
  rcases attempt with done | ⟨reason,part,fail,grow,valid,stop⟩
  · exact .inl done
  · exact .inr ⟨reason,part,fail,heapExtends_trans ext grow,valid,stop⟩

theorem path_count {known : given.KnownPaths} {ks : List Key}
    (counts : List.Forall₂ (KnownReads h known) ks ns) : ns.length ≤ ns.sum := by
  induction counts with
  | nil => simp
  | cons a _ ih =>
    obtain ⟨_,_,_,_,rfl⟩ := a
    simp only [List.length_cons,List.sum_cons]
    omega

theorem StrictHost.measured_range (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : MeasuredEnv u h c es Φ l t bound)
    (element : RangeOfRep r (.measure (.dimension dim)))
    (node : u.ctx.request.values.val[id.val]? = some raw)
    (rep : ReqValRep u.ctx.request.values.val h id.val value)
    (shape : Shape c Φ.instance.definition l (.elem (.range (.measure (.dimension dim)))) value)
    (known : KnownRep u.ctx.program.exprs.nodes.val h c (Memo.ofEntries es) True u.known value)
    (room : ReqStepRoom value) (named : value.Named)
    (counts : List.Forall₂ (KnownReads h u.known) value.pathsRead ns)
    (budget : ns.sum ≤ stepRoom) (safe : ReadRoom h (elemCells value))
    (limit : h.cells.val.length + elemCells value ≤ bound)
    (run : given.reads_elem u.ctx h u.memo u.known u.member (.Range r) id = ok (result,out)) :
    MeasuredResult m live bound prior u.ctx.program.exprs.nodes.val h
      (given.MeasuredInput.element host u h raw state) result out := by
  obtain ⟨v,check,correct⟩ := gvShapeElem_proof gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof
    u.ctx h c u.memo es u.known True u.member (.Range r) id raw Φ Φ.instance l t
    (.range (.measure (.dimension dim))) value env.model env.member env.source element node rep named known
  have yes := correct.mpr shape
  obtain ⟨e,endpoint,typed,_⟩ := gvr_range_end element
  cases shape with
  | @range _ x y left right =>
    cases rep with
    | @range _ a d _ _ read repX repY =>
      rw [node] at read
      cases Option.some.inj read
      obtain ⟨xa,getX⟩ := reqValRep_node repX
      obtain ⟨ya,getY⟩ := reqValRep_node repY
      have namesX : x.Named := by cases named; assumption
      have namesY : y.Named := by cases named; assumption
      have subX : ReqVal.Sub x (.range x y) := .single (by simp [ReqVal.parts])
      have subY : ReqVal.Sub y (.range x y) := .single (by simp [ReqVal.parts])
      have kx := known.sub (y := x) (fun key mem => by
        have hmem : key ∈ x.pathsRead := mem
        rw [gvr_end_paths left] at hmem
        show key ∈ (ReqVal.range x y).pathsRead
        simp [ReqVal.pathsRead,itemPaths,hmem])
      have ky := known.sub (y := y) (fun key mem => by
        have hmem : key ∈ y.pathsRead := mem
        rw [gvr_end_paths right] at hmem
        show key ∈ (ReqVal.range x y).pathsRead
        simp [ReqVal.pathsRead,itemPaths,hmem])
      have splitCounts : List.Forall₂ (KnownReads h u.known) (x.pathsRead ++ y.pathsRead) ns := by
        rw [gvr_end_paths left,gvr_end_paths right]
        exact counts
      have len := path_count counts
      obtain ⟨nx,ny,rfl,nxRep,nyRep⟩ := gvr_forall₂_split splitCounts
      simp only [ReadRoom,elemCells,List.sum_append,List.length_append] at safe limit len budget
      simp only [given.reads_elem,vec_index_ok node,check,yes,ite_true,endpoint,bind_ok] at run
      obtain ⟨⟨stepX,h1⟩,first,rest⟩ := (bind_eq_ok ..).mp run
      obtain ⟨extended,wf,small,cells,xpost,_,costX,s1,attempt⟩ :=
        b.measured_leaf width here paid env typed getX repX left kx (room.sub subX)
          namesX nxRep (by omega) (by unfold ReadRoom; omega) (by omega) first
      simp only [given.MeasuredInput.element,vec_index_ok getX,vec_index_ok getY,bind_ok]
      rcases attempt with ⟨callX,live1,pass1⟩ | ⟨reason,part,fail,grow,valid,stop⟩
      case inr =>
        refine ⟨_,costX,s1,.inr ⟨reason,part,?_,grow,valid,stop⟩⟩
        simp [fail,uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
      apply MeasuredResult.prepend costX extended
      simp only [callX,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases stepX with
      | Need p k =>
        change k = _ at xpost
        subst k
        simp [uncurry,given.split] at rest
        obtain ⟨rfl,rfl⟩ := rest
        exact ⟨[],.empty,s1,.inl ⟨rfl,by simpa using live1,by simpa using pass1⟩⟩
      | Done ra oa =>
        obtain ⟨fewX,vx,xRep⟩ := xpost
        have env1 := env.extend extended wf small
        simp only [uncurry,given.split,bind_ok] at rest
        obtain ⟨⟨stepY,h2⟩,second,finish⟩ := (bind_eq_ok ..).mp rest
        obtain ⟨extY,wfY,smallY,cellsY,ypost,_,costY,s2,attempt⟩ :=
          b.measured_leaf width live1 pass1 env1 typed getY (gv_reqValRep_ext extended repY)
            right (gv_knownRep_ext extended ky) (room.sub subY) namesY
            (gv_knownReads_ext extended nyRep) (by omega) (by unfold ReadRoom; omega) (by omega) second
        rcases attempt with ⟨callY,live2,pass2⟩ | ⟨reason,part,fail,grow,valid,stop⟩
        case inr =>
          refine ⟨_,costY,s2,.inr ⟨reason,part,?_,grow,valid,stop⟩⟩
          simp [fail,uncurry,WorldId.from_err]
        apply MeasuredResult.prepend costY extY
        simp only [callY,uncurry,bind_ok]
        cases stepY with
        | Need p k =>
          change k = _ at ypost
          subst k
          simp [uncurry] at finish
          obtain ⟨rfl,rfl⟩ := finish
          exact ⟨[],.empty,s2,.inl ⟨rfl,by simpa using live2,by simpa using pass2⟩⟩
        | Done rb ob =>
          obtain ⟨fewY,vy,yRep⟩ := ypost
          have both : ra.val.length + rb.val.length ≤ 2 * stepRoom := by omega
          obtain ⟨full,join,eq⟩ := s1_spec_exists (gvr_append_elem rb ra (by omega))
          have endPair : gvrRangeFin h2 ra rb oa ob = ok (result,out) := by
            simp only [uncurry,bind_ok] at finish
            exact finish
          obtain ⟨o,rfl,direct⟩ := range_without_reads h2 oa ob (by omega) join endPair
          have short : full.val.length ≤ 2 * stepRoom := by rw [eq,List.length_append]; exact both
          obtain ⟨writes,bill,s3,joined⟩ := SlotsAt.append_operands b.reads b.placeSize width live2 pass2
            (row := ra) (sizes := rb.deref) (i := 0#usize) (by rwa [deref_val]) short bound
          have cost : SuppliedUnitCost m.bits bound writes := .record ⟨_,le_rfl,.operands bill⟩
          simp only [units.append_operands]
          rcases joined with ⟨put,live3,pass3⟩ | ⟨why,denied,stop⟩
          case inr =>
            exact ⟨_,cost,s3,.inr ⟨why,h2,by simp [denied,uncurry,WorldId.from_err],
              heapExtends_refl _,wfY,stop⟩⟩
          simp only [put,uncurry,bind_ok]
          obtain ⟨answer,same,_,charge,s4,done⟩ := b.ratio_pair width live3 pass3
            (ga_pure (env1.extend extY wfY smallY).model smallY) (by omega)
            (heapExtends_outcome extY xRep) yRep direct
          cases same
          refine ⟨_,cost.append (.strict ⟨_,by omega,2,by omega,charge⟩),s4,?_⟩
          rw [← List.append_assoc]
          rcases done with ⟨made,live4,pass4⟩ | ⟨why,failed,stop⟩
          · exact .inl ⟨by simp [made,uncurry],live4,pass4⟩
          · exact .inr ⟨why,h2,by simp [failed,uncurry,WorldId.from_err],heapExtends_refl _,wfY,stop⟩

end Lemma.Ir.Execution
