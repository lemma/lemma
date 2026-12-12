module
public import Proofs.Query.RoomLedgerFoldStep
public import Proofs.Query.RoomLedgerHelperSite

/-! Payment of ordinary strict folds at the original and lifted occurrence.
The planner counts raw positions. The search uses distinct places. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.AbsStep Lemma.Ir.Demand Lemma.Ir.BoundProof
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep
  Lemma.Link.QueryWorld Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {Cr Cost Ck Dx : Place → Nat}

theorem opType_arity {op : Op} {args : List (Elem × Option ℚ)} {t : Elem}
    (typed : opType op args = some t) : args.length ≤ 2 := by
  match args with
  | [] | [_] | [_,_] => simp
  | _ :: _ :: _ :: _ =>
    cases op <;> simp [opType,roundType] at typed

/-- Only the violation scan accepts an arbitrary number of operands. -/
theorem searched_arity (E : Demand.Env w A L) (good : GoodP w A π)
    (fold : Folded π.expr) (ns : ¬ π.expr.IsSizeOf) (run : foldViolate π.expr = false) :
    π.expr.parts.length ≤ 2 := by
  obtain ⟨Φ,x⟩ := π
  cases x <;> simp only [Folded,Expr.IsSizeOf,not_true_eq_false,foldViolate,reduceCtorEq] at fold ns run
  case prim op xs =>
    obtain ⟨d,Γ,nscope,a,site⟩ := good_placeTyW good
    obtain ⟨_,ty⟩ := infra.occTyped w.ctx A L d Γ nscope _ a E.hyp.setup site.1 ns
    obtain ⟨_,_,principal⟩ := Typed.principal ty
    cases principal with
    | prim len _ hop =>
      simpa only [Expr.parts,List.length_zip,List.length_map,← len,min_self] using opType_arity hop
  all_goals simp [Expr.parts]

theorem fold_distinct (w : World) (fold : Folded π.expr) (ns : ¬ π.expr.IsSizeOf) :
    asDem w π ≤ (foldParts π).dedup.length ∧ (foldParts π).dedup.length ≤ π.expr.parts.length := by
  have fo := (fold_parts w.ctx fold ns).1
  exact ⟨demand_distinct (fun _ => fold_demand fo),
    by simpa [foldParts] using (List.dedup_sublist (foldParts π)).length_le⟩

/-- For d distinct operands the scan reserves d reads and at most d given
places. A search adds at most (d+1)(21+4d), with d at most two. -/
theorem fold_step_le (E : Demand.Env w A L) (good : GoodP w A π)
    (fold : Folded π.expr) (ns : ¬ π.expr.IsSizeOf) :
    drAS w (foldCr Cr) (foldCost Cost) Dx Ck π ≤ 39 + 26 * π.expr.parts.length := by
  have eq : drAS w (foldCr Cr) (foldCost Cost) Dx Ck π =
      foldDr w π (foldCr Cr π) (foldCost Cost π) := by
    obtain ⟨Φ,x⟩ := π
    cases x <;> first | exact fold.elim | rfl
  obtain ⟨dem,parts⟩ := fold_distinct w fold ns
  rw [eq,foldDr,foldCr,foldCost,ite_eq_left (And.intro fold ns),ite_eq_left (And.intro fold ns)]
  cases run : foldViolate π.expr with
  | true => simp only [foldNodes,run,↓reduceIte,Nat.zero_mul]; omega
  | false =>
    have arity := searched_arity E good fold ns run
    have bill := Nat.mul_le_mul_left (asDem w π + 1)
      (show 16 + 4 * (foldParts π).dedup.length + 5 ≤ 29 by omega)
    simp only [foldNodes,run,Bool.false_eq_true,ns,↓reduceIte]
    omega

/-- The concrete allowance at the paired planner occurrence suffices even
for two accepting families. No abstract credit is needed at a mixed frame. -/
theorem fold_site (E : Demand.Env w A L) (good : GoodP w A π)
    {N families : Nat} {o : Occ} {M : Memo} {Φ : Frame}
    (count : families ≤ 2) (form : π.expr = o.e) (ns : ¬ π.expr.IsSizeOf) (fold : Folded π.expr) :
    families * drAS w (foldCr Cr) (foldCost Cost) Dx Ck π ≤
      Cm * siteCells w.ctx.prog A N M o π.frame Φ -
        families * helperAllowance w.ctx.prog A N M o π.frame Φ := by
  apply Nat.le_sub_of_add_le
  rw [← Nat.mul_add]
  apply LE.le.trans (Nat.mul_le_mul count (Nat.add_le_add_right
    (fold_step_le (Cr := Cr) (Cost := Cost) (Dx := Dx) (Ck := Ck) E good fold ns) _))
  apply LE.le.trans _ (Nat.mul_le_mul_left Cm (Nat.le_add_right (frameCells w.ctx.prog A N M o Φ) _))
  have read := Nat.mul_le_mul_right π.expr.parts.length
    (show 15 ≤ 3 * (5 + o.W.ops.length) by omega)
  obtain ⟨Ψ,x⟩ := π
  change x = o.e at form
  cases x <;> simp only [Folded,Expr.IsSizeOf,not_true_eq_false] at fold ns
  all_goals
    simp [helperAllowance,frameCells,← form,memberCells,cMember,findCharge,findKind,
      Expr.IsGiven,appParts,Λ,rd0,rd1,rd,rc,s0,shape,cKey,Cm] at read ⊢
    omega

end Lemma.Link.QueryTop
