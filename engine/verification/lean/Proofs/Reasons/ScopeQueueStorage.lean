module
public import Proofs.Reasons.ScopeLayout
public import Proofs.Reasons.ScopeMarks

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC

theorem position_lengths {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) {e : Expr} {a : Ann}
    (hHE : P.HasExpr e) {expr : Usize} {ann : plan.AnnRef}
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (hA : AnnRefRep ra ann a)
    {queue : alloc.vec.Vec plan.scope_reasons.AnnPos}
    (run : plan.scope_reasons.ann_positions directReports rp ra expr ann () = ok (.Ok queue,()))
    (fit : Bool) (prepared : alloc.vec.Vec plan.scope_reasons.AnnPos)
    (checked : (if fit then ok queue else plan.scope_reasons.mark_children rp ra queue) = ok prepared) :
    ∀ pos ∈ prepared.val, pos.path.val.length < nodeLimit := by
  obtain ⟨result,call,positions,eq,L,rep,reach,_,walk,_⟩ := Lemma.Proofs.spec_imp_exists
    (ann_positions_spec hin e a hHE expr ann hE hA)
  rw [run,ok.injEq,eq] at call
  cases call
  have ready : List.Forall₂ (PosRep rp ra) prepared.val L := by
    cases fit
    · obtain ⟨v,hv,related,_⟩ := Lemma.Proofs.spec_imp_exists (mark_children_spec hin hHE walk rep)
      simp only [Bool.false_eq_true,ite_false,hv,ok.injEq] at checked
      subst prepared
      exact related
    · simp only [ite_true,ok.injEq] at checked
      subst prepared
      exact rep
  have bound := annSize_ref_lt hin.2.2.2.2.2.2 hin.2.2.2.1 hA
  intro pos mem
  obtain ⟨⟨x,ns⟩,inside,related⟩ := forall₂_mem_left ready mem
  have weight := follow_weight weigh_kidsB ns _ x ((reach x ns).mpr inside)
  have positive := weigh_kidsB.pos x
  change ns.length + wB x ≤ annSize a at weight
  have length : pos.path.val.length = ns.length := related.2.2.2.length_eq
  change pos.path.val.length < nodeLimit
  omega

/-- Each prefix of the queue, including the last child of an ill-shaped
annotation, fits the signed byte limit. The queue visits only positions
with both an operand and evidence, so the annotation bounds both vectors. -/
theorem positions_layout {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) {e : Expr} {a : Ann}
    (hHE : P.HasExpr e) {expr : Usize} {ann : plan.AnnRef}
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (hA : AnnRefRep ra ann a)
    {queue : alloc.vec.Vec plan.scope_reasons.AnnPos}
    (run : plan.scope_reasons.ann_positions directReports rp ra expr ann () = ok (.Ok queue,()))
    {written : List plan.scope_reasons.AnnPos} (before : written.IsPrefix queue.val)
    (growth : Growth) {word stride : Nat} (small : word ≤ 8) (width : stride ≤ Usize.numBits) :
    Addressable Usize.numBits (positionEvents growth word stride 0 written) := by
  obtain ⟨result,call,positions,eq,L,rep,_,_,_,count⟩ := Lemma.Proofs.spec_imp_exists
    (ann_positions_spec hin e a hHE expr ann hE hA)
  rw [run,ok.injEq,eq] at call
  cases call
  have bound := annSize_ref_lt hin.2.2.2.2.2.2 hin.2.2.2.1 hA
  unfold positionEvents
  apply path_suffix_layout small
  · exact fun pos mem => position_lengths hin hHE hE hA run true queue rfl pos (before.subset mem)
  · rw [Nat.zero_add]
    have limit : written.length < nodeLimit :=
      before.length_le.trans_lt (rep.length_eq.trans_le count |>.trans_lt bound)
    have bits : Usize.numBits = 32 ∨ Usize.numBits = 64 := by
      rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
      exact System.Platform.numBits_eq
    rcases bits with narrow | wide
    · exact layout_of_room (by have := nodeLimit_room.1; omega) (by omega)
    rw [wide]
    have max := nodeLimit_room.2
    unfold nameLimit at max
    exact lt_of_le_of_lt (Nat.mul_le_mul_right stride limit.le)
      (lt_of_le_of_lt (Nat.mul_le_mul max (width.trans wide.le)) (by decide))

end Lemma.Link.SC
