module
public import Proofs.ExecutionUnitCost
public import Proofs.Apply.UnitRule

/-! A factor supplies one entry in each column. Each allocation is
requested at the host returned by the preceding column. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize}

theorem fresh_column (physical : FreshHost T host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (n : Usize) :
    let call := plan.premises.TableBuffer.Blanket.fresh T host state n
    let events := prior ++ freshEvents n.val stride.val
    ∃ next, (call = ok (.Ok (alloc.vec.Vec.new T),next) ∧ live next events ∧ Passed m events) ∨
      ∃ reason, call = ok (.Err reason,next) ∧ GrowthStop m events reason := by
  obtain ⟨mid,passed | ⟨reason,fail,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh physical width ⟨here,paid⟩ n
  · exact ⟨mid,.inl passed⟩
  · refine ⟨mid,.inr ⟨reason,fail,?_⟩⟩
    rcases denied with ⟨rfl,stop⟩ | ⟨rfl,stop⟩ <;> exact ⟨bytes,stop⟩

theorem StrictHost.unit_columns (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {fs : Slice ir.program.Factor} {cols}
    (ordinary : steps.unit_columns fs (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = ok cols) :
    ∃ writes, UnitColumnWrites fs.len.val 4 writes ∧ ∃ next,
      (steps.try_columns host state fs = ok (.Ok cols,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, steps.try_columns host state fs = ok (.Err reason,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨layout,fits,planner⟩ := b.dimension.planner
  obtain ⟨size,bytes,terms⟩ := planner.copies.dimensions
  have sw : layout.word.val ≤ 16 := fits.wordSize.trans (by decide)
  have st : size.val ≤ 16 := bytes.trans_le layout.copies.dimension
  have se : (8#usize).val ≤ 16 := by decide
  unfold steps.try_columns
  obtain ⟨s1,⟨c1,h1,p1⟩ | ⟨reason,c1,stop⟩⟩ := fresh_column planner.words width here paid fs.len
  case inr =>
    refine ⟨_,.column sw .none,s1,.inr ⟨reason,?_,by simpa using stop⟩⟩
    simp [c1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  simp only [c1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨s2,⟨c2,h2,p2⟩ | ⟨reason,c2,stop⟩⟩ := fresh_column planner.operandsCopy width h1 p1 fs.len
  case inr =>
    refine ⟨_,.column sw (.column fits.pairSize .none),s2,.inr ⟨reason,?_,by simpa using stop⟩⟩
    simp [c2,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  simp only [c2,uncurry,bind_ok]
  obtain ⟨s3,⟨c3,h3,p3⟩ | ⟨reason,c3,stop⟩⟩ := fresh_column b.exponents width h2 p2 fs.len
  case inr =>
    refine ⟨_,.column sw (.column fits.pairSize (.column se .none)),s3,
      .inr ⟨reason,?_,by simpa using stop⟩⟩
    simp [c3,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  simp only [c3,uncurry,bind_ok]
  obtain ⟨s4,⟨c4,h4,p4⟩ | ⟨reason,c4,stop⟩⟩ := fresh_column terms width h3 p3 fs.len
  all_goals refine ⟨_,.column sw (.column fits.pairSize (.column se (.column st .none))),s4,?_⟩
  · exact .inl ⟨by simp [c4,uncurry,ordinary],
      by simpa using h4,by simpa using p4⟩
  · refine .inr ⟨reason,?_,by simpa using stop⟩
    simp [c4,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Ir.Execution
