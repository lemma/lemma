module
public import Proofs.Plan.PremisesAssemble
public import Proofs.Plan.PremisesFactor
public import Proofs.Plan.PremisesSize
public import Proofs.Plan.MeasuresDimDecide

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open SC.DiscoveryWriter

/-- Only a derived measure needs storage. Its dimension is representable
for every admitted program, so a successful check always gives a type. -/
theorem size_ty_checked (hDim : Decide.dim) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    (m : Usize) (ml : Nat) (hm : NatRep m ml) :
    ∃ t, LocalRead (fun inst state => plan.premises.try_size_ty inst state rp m) (some t) ∧
      TyRep t (P.sizeTy ml) := by
  obtain ⟨hP,_,_,_,hRep,_⟩ := id hI
  have hlen : rp.measures.val.length = P.measures.length := hP.2.1.length_eq
  by_cases hlt : m < alloc.vec.Vec.len rp.measures
  · have hs : m.val < rp.measures.val.length := hlt
    have read := List.getElem?_eq_getElem hs
    obtain ⟨dd,hdd,hdr⟩ := Tt_F2_get' hP.2.1 ml rp.measures.val[m.val] (by rw [← hm.1]; exact read)
    cases md : rp.measures.val[m.val] with
    | Own =>
      rw [md] at hdr read
      cases dd with
      | own =>
        refine ⟨.Elem .Number,Checks.constant _ ?_,by simp [Program.sizeTy,hdd,TyRep,ElemRep]⟩
        intro M inst state
        simp only [plan.premises.try_size_ty,hlt,↓reduceIte,alloc.vec.Vec.index_slice_index,
          vec_idx m read,bind_ok,Bool.false_eq_true]
      | derived _ => simp [MeasureDeclRep] at hdr
    | Derived fs =>
      rw [md] at hdr read
      cases dd with
      | own => simp [MeasureDeclRep] at hdr
      | derived fl =>
        obtain ⟨o,checked,_⟩ := Meas.dim_checked hP (Meas.rep_parts hRep).1 hRep.2 m
        obtain ⟨result,call,post⟩ := hDim rp ra P A m ml hI hm
        have direct := checked.1
        dsimp only [SC.directReports] at direct
        simp only [plan.measures.dim,direct,uncurry,bind_ok] at call
        obtain rfl := ok_injective call
        cases o with
        | none => exact absurd (hRep.2.2.2 ml) post
        | some v =>
          refine ⟨.Elem (.Measure (.Dimension v)),checked.thenCall (Checks.pure _) ?_ ?_,?_⟩
          · intro M inst state after okDim
            simp only [plan.premises.try_size_ty,hlt,↓reduceIte,alloc.vec.Vec.index_slice_index,
              vec_idx m read,bind_ok,okDim,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
          · intro M inst state reason after denied
            simp only [plan.premises.try_size_ty,hlt,↓reduceIte,alloc.vec.Vec.index_slice_index,
              vec_idx m read,bind_ok,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
            simp
          · simp [Program.sizeTy,hdd,TyRep,ElemRep,MeasRep]
            exact post
  · have hno : P.measures[ml]? = none := by
      apply List.getElem?_eq_none
      have : ¬ m.val < rp.measures.val.length := hlt
      have := hm.1
      omega
    refine ⟨.Elem .Number,Checks.constant _ ?_,by simp [Program.sizeTy,hno,TyRep,ElemRep]⟩
    intros
    simp only [plan.premises.try_size_ty,hlt,↓reduceIte]

theorem PremSizeTy_spec (hDim : Decide.dim) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    (m : Usize) (ml : Nat) (hm : NatRep m ml) :
    plan.premises.size_ty rp m ⦃ r => ∃ t, r = some t ∧ TyRep t (P.sizeTy ml) ⦄ := by
  obtain ⟨t,check,rep⟩ := size_ty_checked hDim hI m ml hm
  have direct := check.1
  simp only [plan.premises.size_ty,direct,bind_ok,uncurry,spec_ok]
  exact ⟨t,rfl,rep⟩

end Lemma.Link
