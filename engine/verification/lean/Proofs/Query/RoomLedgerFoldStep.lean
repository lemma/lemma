module
public import Proofs.Query.RoomLedgerSizeStep
import Proofs.Machine.ShapeCost

/-! Ordinary strict folds use one retained read per distinct operand place.
The typed fold facts apply to the values witnesses even at a partial node. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.Demand Lemma.Ir.OutcomeReach
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep Lemma.Link.QuerySearch

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {Cr Cost : Place → Nat}

def foldParts (p : Place) : List Place := p.expr.parts.map fun x => ⟨p.frame,x⟩

noncomputable def foldCr (f : Place → Nat) (p : Place) : Nat :=
  if Folded p.expr ∧ ¬ p.expr.IsSizeOf then (foldParts p).dedup.length else f p

noncomputable def foldCost (f : Place → Nat) (p : Place) : Nat :=
  if Folded p.expr ∧ ¬ p.expr.IsSizeOf then 16 + 4 * (foldParts p).dedup.length else f p

theorem fold_parts (c : Ctx) (fold : Folded π.expr) (ns : ¬ π.expr.IsSizeOf) :
    foldOperands c π = some (foldParts π) ∧ π.expr.operandCount = π.expr.parts.length ∧
    shapeCost π = 0 := by
  obtain ⟨Φ,x⟩ := π
  cases x <;> simp only [Folded,Expr.IsSizeOf,not_true_eq_false] at fold ns
  all_goals exact ⟨rfl,rfl,rfl⟩

/-- A values witness is itself a possible outcome. This does not require the
search gate, so the static side condition holds for every node it quantifies. -/
theorem fold_node_valid {R : Place → ARec} {gs rs : List Place} {fs : List LFrame}
    (rep : ∀ q ∈ gs, ARec.Rep w q (R q)) (hr : Reach (SK w.ctx R gs .values π) fs) :
    Valid w (Memo.ofEntries (nodeEntries [] fs)) rs := by
  obtain ⟨wit,dom⟩ := node_wit hr
  intro q mem o get
  have inside := dom q o get
  have choice := wit q inside o get
  obtain ⟨v,hv⟩ := values_wit choice
  obtain ⟨x,may,_,eq⟩ := witness_real (rep q inside) w.ctx .values choice
  exact eq v hv ▸ may

theorem fold_node_cost (E : Demand.Env w A L) (reach : Reached w A π)
    (ns : ¬ π.expr.IsSizeOf) (fo : foldOperands w.ctx π = some (foldParts π))
    {R : Place → ARec} {gs rs : List Place} {fs : List LFrame} {o : Outcome}
    (rep : ∀ q ∈ gs, ARec.Rep w q (R q)) (hr : Reach (SK w.ctx R gs .values π) fs)
    (step : Step w.ctx (Memo.ofEntries (nodeEntries [] fs)) π rs o) :
    rs = foldParts π ∧ o.listLen = 0 := by
  refine ⟨step_reads_fold fo step,?_⟩
  cases o with
  | violation => rfl
  | val v =>
    have size : ∀ m u, π.expr = .sizeOf m u → π.frame = π.frame.instance.sizeFrame :=
      fun _ _ h => (ns (by rw [h]; trivial)).elim
    obtain ⟨hk,_,_,_,_,_,rigid,_⟩ := foldFacts_of E.hyp (reached_good reach) size fo
    have valid := fold_node_valid (rs := rs) rep hr
    have depth := worldDepth _ _ _ _ reach (folded_notElement hk) (folded_bodyOp hk) step valid
    have rig := rigid _ _ _ (.step step (folded_notElement hk) (folded_bodyOp hk) depth) valid
    cases v <;> first | rfl | exact absurd rig (TS.not_rigid_of_asList rfl)

/-- A completed step uses only the node memo, even if its totality
witness supplied other entries. -/
theorem done_memo_step {c : Ctx} {es : List Entry} {rs : List Place} {o : Outcome}
    (done : stepRes c π es = .done rs o) : Step c (Memo.ofEntries es) π rs o := by
  obtain ⟨M,ext,st,_,missing⟩ := stepRes_done done
  refine Step.congr st ?_
  intro q mem
  obtain ⟨v,get⟩ := Option.ne_none_iff_exists'.mp (firstMissing_none missing q mem)
  rw [get,ext q v get]

theorem ordinary_fold_static (E : Demand.Env w A L) (reach : Reached w A π)
    (ns : ¬ π.expr.IsSizeOf) (fold : Folded π.expr) :
    FoldStatic w π (foldParts π) (foldCr Cr π) (foldCost Cost π) := by
  obtain ⟨fo,count,shape⟩ := fold_parts w.ctx fold ns
  obtain ⟨d,Γ,nscope,a,site⟩ := good_placeTyW (reached_good reach)
  have raw : (foldParts π).length ≤ largest := by
    rw [foldParts,List.length_map,← count]
    exact (Lemma.Machine.occ_small E.hyp.setup site.1 ns).1
  have retained := (List.dedup_sublist (foldParts π)).length_le.trans raw
  simp only [foldCr,foldCost,ite_eq_left (And.intro fold ns)]
  refine ⟨fo,le_rfl,fun _ _ h => (ns (by rw [h]; trivial)).elim,?_,
    Lemma.Machine.occ_hasExpr site.1,?_,?_,by rw [shape]; omega⟩
  · intro q h
    rw [h] at fold
    exact fold.elim
  · intro R gs rep dem fs hr rs o step
    obtain ⟨rfl,out⟩ := fold_node_cost E reach ns fo rep hr step
    exact ⟨retained.trans (by decide),out.le.trans (Nat.zero_le _)⟩
  · intro R gs rep dem fs rs o hr done
    have step := done_memo_step done
    obtain ⟨rfl,out⟩ := fold_node_cost E reach ns fo rep hr step
    simp [shape,out]

theorem fold_static (E : Demand.Env w A L)
    (other : ∀ p, Reached w A p → ¬ p.IsElement → ¬ p.expr.IsSizeOf → ¬ KeyRule p.expr →
      ¬ Folded p.expr → StepStatic w A L.rows Cr Cost (keyedCost w) p)
    (p : Place) (reach : Reached w A p) (ne : ¬ p.IsElement)
    (ns : ¬ p.expr.IsSizeOf) (nk : ¬ KeyRule p.expr) :
    StepStatic w A L.rows (foldCr Cr) (foldCost Cost) (keyedCost w) p := by
  by_cases fold : Folded p.expr
  · have bound := ordinary_fold_static (Cr := Cr) (Cost := Cost) E reach ns fold
    obtain ⟨Φ,x⟩ := p
    cases x <;> simp only [Folded] at fold
    all_goals exact ⟨_,bound⟩
  simpa only [StepStatic,foldCr,foldCost,fold,false_and,↓reduceIte] using other p reach ne ns nk fold

end Lemma.Link.QueryTop
