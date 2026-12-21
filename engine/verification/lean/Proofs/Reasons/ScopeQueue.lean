module
public import Proofs.Reasons.ScopeWalk
public import Proofs.Plan.OccWalk

/-! `ann_positions` of `engine/src/core/plan/scope_reasons.rs`: the queue holds the nodes that the paths of the
root lead to by the walk of the evidence (`Expr.AnnStep`), each once with its path. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open plan.occurrences.Direct.Insts

/-- A position of the queue of the Rust stands for a node with its path. -/
def PosRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (v : plan.scope_reasons.AnnPos) (it : Nd × List Nat) : Prop :=
  ExprRep rp.exprs.nodes.val v.expr.val it.1.1 ∧ AnnRefRep ra v.ann it.1.2.1 ∧
    v.in_body = it.1.2.2 ∧ IndexPathRep v.path it.2

theorem extended_spec (path : Slice Usize) (k : Usize) (h : path.val.length + 1 ≤ Usize.max) :
    Lemma_irPlanReportsReportBuffer.child_path () path k ⦃ r =>
      ∃ v, r = (.Ok v,()) ∧ v.val = path.val ++ [k] ⦄ := by
  unfold Lemma_irPlanReportsReportBuffer.child_path
  step with to_vec_usize_spec path as ⟨out, hout⟩
  step with alloc.vec.Vec.push_spec out k (by rw [hout]; omega) as ⟨out1, hout1⟩
  exact ⟨out1,rfl,by simp [hout1,hout]⟩


theorem kidItems_eq_kidsOf_length (it : Nd × List Nat) :
    (kidItems kidsB it).length = (kidsOf it.1.2.2 it.1.2.1 it.1.1).length := by
  rw [kidItems_length, kidsB_eq_kidsOf]
  simp

/-- The loop that pushes the parts of a node on the queue. -/
theorem ann_inner_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (L : List (Nd × List Nat)) (it : Nd × List Nat) (next : Usize)
    (hnext : L[next.val]? = some it) (kids : alloc.vec.Vec plan.occurrences.Occurrence)
    {node : ir.program.Node} {parent : plan.occurrences.Occurrence} {count : Usize}
    (limit : kids.val.length ≤ count.val) (view : ChildView node ra parent count count.val kids)
    (hkids : List.Forall₂ (OccurrenceRep rp ra) kids.val (kidsOf it.1.2.2 it.1.2.1 it.1.1))
    (hroom : L.length + (kidItems kidsB it).length ≤ nodeLimit)
    (hpl : it.2.length + 1 ≤ nodeLimit)
    (queue : alloc.vec.Vec plan.scope_reasons.AnnPos)
    (hq : List.Forall₂ (PosRep rp ra) queue.val L) :
    plan.scope_reasons.enqueue_children_loop Lemma_irPlanReportsReportBuffer ra queue next () parent.expr parent.in_body parent.ann node count 0#usize ⦃ r =>
      ∃ q, r = (.Ok q,()) ∧
      List.Forall₂ (PosRep rp ra) q.val (L ++ kidItems kidsB it) ⦄ := by
  unfold plan.scope_reasons.enqueue_children_loop plan.scope_reasons.enqueue_children_loop.body
  have hmax := nodeLimit_room
  have hnext' : next.val < L.length := (List.getElem?_eq_some_iff.mp hnext).1
  have hlen : (kidItems kidsB it).length = kids.val.length := by
    rw [kidItems_eq_kidsOf_length, hkids.length_eq]
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.scope_reasons.AnnPos × Unit × Usize) =>
      kids.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ kids.val.length ∧
      List.Forall₂ (PosRep rp ra) q.1.val (L ++ (kidItems kidsB it).take q.2.2.val))
  · rintro ⟨q, ⟨⟩, i⟩ ⟨hi, hqi⟩
    simp only at hi hqi ⊢
    by_cases hlt : i.val < kids.val.length
    · have hlt' : i < count := by scalar_tac
      simp only [hlt', ↓reduceIte]
      have hkl : i.val < (kidsOf it.1.2.2 it.1.2.1 it.1.1).length := by
        rw [← hkids.length_eq]; exact hlt
      obtain ⟨kk, hkk⟩ : ∃ kk, (kidsOf it.1.2.2 it.1.2.1 it.1.1)[i.val]? = some kk :=
        ⟨_, List.getElem?_eq_getElem hkl⟩
      obtain ⟨o, ho, horep⟩ := forall₂_getElem?' hkids hkk
      rw [view i (lt_of_lt_of_le hlt limit),ho]
      simp only [bind_ok]
      have hkb : (kidsB it.1)[i.val]? = some (kk.1, kk.2.2, kk.2.1) := by
        rw [kidsB_eq_kidsOf]
        simp [List.getElem?_map, hkk]
      have hitem := kidItems_getElem? kidsB it i.val _ hkb
      have hql : q.val.length = L.length + i.val := by
        rw [hqi.length_eq]; simp [List.length_take]; omega
      have hnl : (L ++ (kidItems kidsB it).take i.val)[next.val]? = some it := by
        rw [List.getElem?_append_left hnext']; exact hnext
      obtain ⟨v, hv, hvrep⟩ := forall₂_getElem?' hqi hnl
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx next hv]
      simp only [bind_ok]
      have hpath := hvrep.2.2.2
      have hpv : v.path.val.length = it.2.length := hpath.length_eq
      step with extended_spec (alloc.vec.Vec.deref v.path) i (by
        simp [alloc.vec.Vec.deref, hpv]; omega) as ⟨result,path,eq,hpathv⟩
      simp only [eq,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        Lemma_irPlanReportsReportBuffer.position]
      have hpl2 : q.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec q ({ expr := o.expr, ann := o.ann, in_body := o.in_body, children_fit := true, path := path } : plan.scope_reasons.AnnPos) hpl2 as ⟨queue1, hqueue1⟩
      step as ⟨i1, hi1⟩
      have hin : i.val < nameLimit := by
        have := nodeLimit_room.2; omega
      have htake : (kidItems kidsB it).take (i.val + 1) = (kidItems kidsB it).take i.val ++
          [((kk.1, kk.2.2, kk.2.1), it.2 ++ [i.val])] := by
        rw [List.take_add_one, hitem]; rfl
      refine ⟨by omega, ?_, by omega⟩
      rw [hqueue1, hi1, htake, ← List.append_assoc]
      refine List.rel_append hqi (List.Forall₂.cons ?_ List.Forall₂.nil)
      refine ⟨horep.1, horep.2.2, horep.2.1, ?_⟩
      show List.Forall₂ NatRep path.val (it.2 ++ [i.val])
      rw [hpathv]
      have h := List.rel_append hpath (List.Forall₂.cons (⟨rfl, hin⟩ : NatRep i i.val)
        List.Forall₂.nil)
      simpa [alloc.vec.Vec.deref] using h
    · have eq : i.val = kids.val.length := by omega
      rw [eq, ← hlen, List.take_length] at hqi
      by_cases more : i < count
      · rw [ite_eq_left more,view i (by scalar_tac),List.getElem?_eq_none (by omega)]
        simp only [bind_ok,spec_ok]
        exact ⟨q,rfl,hqi⟩
      · simp only [more,ite_false,spec_ok]
        exact ⟨q,rfl,hqi⟩
  · exact ⟨by simp, by simpa using hq⟩


/-- The loop over the nodes of the queue. -/
theorem ann_outer_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) (root : Nd) (hHE : P.HasExpr root.1)
    (hbig : wB root < nodeLimit) (queue : alloc.vec.Vec plan.scope_reasons.AnnPos)
    (next : Usize) (L : List (Nd × List Nat)) (hq : List.Forall₂ (PosRep rp ra) queue.val L)
    (hinv : BInv kidsB wB root L next.val) :
    plan.scope_reasons.ann_positions_loop Lemma_irPlanReportsReportBuffer rp ra () queue next ⦃ result =>
      ∃ r, result = (.Ok r,()) ∧
      ∃ L', List.Forall₂ (PosRep rp ra) r.val L' ∧ BInv kidsB wB root L' L'.length ⦄ := by
  unfold plan.scope_reasons.ann_positions_loop plan.scope_reasons.ann_positions_loop.body
  have hmax := nodeLimit_room
  have hw := weigh_kidsB
  apply loop.spec_decr_nat
    (measure := fun (q : Unit × alloc.vec.Vec plan.scope_reasons.AnnPos × Usize) => wB root - q.2.2.val)
    (inv := fun q => ∃ L, List.Forall₂ (PosRep rp ra) q.2.1.val L ∧ BInv kidsB wB root L q.2.2.val)
  · rintro ⟨⟨⟩, q, nx⟩ ⟨L, hqL, hI⟩
    simp only at hqL hI ⊢
    have hlen : q.val.length = L.length := hqL.length_eq
    by_cases hlt : nx < alloc.vec.Vec.len q
    · simp only [hlt, ↓reduceIte,plan.scope_reasons.enqueue_children,Std.bind_assoc]
      have hnx : nx.val < L.length := by
        have := (vec_len_lt q nx).mp hlt
        omega
      obtain ⟨it, hit⟩ : ∃ it, L[nx.val]? = some it := ⟨L[nx.val], by simp [hnx]⟩
      obtain ⟨v, hv, hvrep⟩ := forall₂_getElem?' hqL hit
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx nx hv]
      simp only [bind_ok]
      have hsound := hI.sound it (List.mem_of_getElem? hit)
      have hsub : it.1.1.Sub root.1 := follow_sub _ _ _ hsound
      have hHE' : P.HasExpr it.1.1 := hasExpr_of_sub hHE hsub
      have hpl : it.1.1.parts.length ≤ Usize.max := hasExpr_parts_le hin.2.2.2.2.1 hHE'
      have hfw := follow_weight hw _ _ _ hsound
      have hroom := hI.room hw hit
      have hpos := hw.pos it.1
      obtain ⟨node,count,kids,atNode,hcount,_,hkrep,limit,view⟩ :=
        children_view (rp := rp) hin.2.2.2.1
        { expr := v.expr, in_body := v.in_body, ann := v.ann } it.1.1 it.1.2.1
        hvrep.1 hvrep.2.1 hpl
      simp only [vec_idx v.expr atNode,bind_ok,hcount]
      have hkrep' : List.Forall₂ (OccurrenceRep rp ra) kids.val
          (kidsOf it.1.2.2 it.1.2.1 it.1.1) := by
        rw [← hvrep.2.2.1]
        exact hkrep
      step with ann_inner_spec rp ra L it nx hit kids limit view hkrep' (by simp only [wB] at hroom hbig ⊢; omega)
        (by simp only [wB] at hfw hbig hpos; omega) q hqL as ⟨result,queue1,eq,hq1⟩
      simp only [eq,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨nx1, hnx1⟩
      have hstep := hI.step hw hit
      refine ⟨⟨L ++ kidItems kidsB it, hq1, by rw [hnx1]; exact hstep⟩, ?_⟩
      have hsz := hI.size
      have hdrop : L.drop nx.val = it :: L.drop (nx.val + 1) := by
        rw [List.drop_eq_getElem_cons hnx]
        have : L[nx.val] = it := (List.getElem?_eq_some_iff.mp hit).2
        rw [this]
      rw [hdrop] at hsz
      simp only [List.map_cons, List.sum_cons] at hsz
      rw [hnx1]
      omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hnx : nx.val = L.length := by
        have h1 : ¬ nx.val < q.val.length := fun h => hlt ((vec_len_lt q nx).mpr h)
        have := hI.le
        omega
      exact ⟨q,rfl,L, hqL, by rw [← hnx]; exact hI⟩
  · exact ⟨L, hq, hinv⟩

/-- `ann_positions`: the queue holds the nodes that the paths of the root lead to by the walk of the
evidence, each once with its path. -/
theorem ann_positions_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (e : Expr) (a : Ann)
    (hHE : P.HasExpr e) (expr : Usize) (ann : plan.AnnRef)
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (hA : AnnRefRep ra ann a) :
    plan.scope_reasons.ann_positions Lemma_irPlanReportsReportBuffer rp ra expr ann () ⦃ result =>
      ∃ r, result = (.Ok r,()) ∧
      ∃ L, List.Forall₂ (PosRep rp ra) r.val L ∧
        (∀ (x : Nd) (ns : List Nat), follow kidsB ns (e, a, false) = some x ↔ (x, ns) ∈ L) ∧
        L.Pairwise (fun p q => p.2 ≠ q.2) ∧ BInv kidsB wB (e,a,false) L L.length ∧ L.length ≤ annSize a ⦄ := by
  unfold plan.scope_reasons.ann_positions
  have hbig : wB (e, a, false) < nodeLimit := annSize_ref_lt hin.2.2.2.2.2.2 hin.2.2.2.1 hA
  simp only [Lemma_irPlanReportsReportBuffer.position]
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new plan.scope_reasons.AnnPos)
    ({ expr := expr, ann := ann, in_body := false, children_fit := true, path := (alloc.vec.Vec.new Usize) } :
      plan.scope_reasons.AnnPos) (by simp; scalar_tac) as ⟨queue, hqueue⟩
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  step with ann_outer_spec hin (e, a, false) hHE hbig queue 0#usize [((e, a, false), [])] (by
      rw [hqueue]
      refine List.Forall₂.cons ⟨hE, hA, rfl, ?_⟩ List.Forall₂.nil
      simp [IndexPathRep, alloc.vec.Vec.new]) (by simpa using BInv.init kidsB wB (e, a, false))
    as ⟨result,r,eq,L,hr,hI⟩
  exact ⟨r,eq,L,hr,hI.final.1, hI.final.2, hI, hI.final_length⟩

end Lemma.Link.SC
