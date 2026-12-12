module
public import Proofs.Query.RoomLedgerFoldStep
public import Proofs.Query.RoomLedgerEw
public import Proofs.Query.QueryAStepCover3

/-! Static costs for list operators whose searches use Pass witnesses.
A map leaf can materialize only the pinned result of this very place. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.OutcomeReach
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep
  Lemma.Link.QuerySearch Lemma.Link.QueryLists Lemma.Link.RoomCount

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {Cr Cost : Place → Nat}
  {Φ : Ir.Frame} {l b : Expr} {R : Place → ARec} {gs rs : List Place} {fs : List LFrame}
  {o : Outcome}

def ListRule : Expr → Prop
  | .find .. | .any .. | .all .. | .first _ | .last _ | .map .. => True
  | _ => False

noncomputable def listCr (f : Place → Nat) (p : Place) : Nat :=
  match p.expr with
  | .map .. => 1
  | .first _ | .last _ => 2
  | _ => f p

noncomputable def listCost (w : World) (f : Place → Nat) (p : Place) : Nat :=
  match p.expr with
  | .map .. => 16 + 4 * max 1 (pinLen w p)
  | .first _ | .last _ => 7
  | _ => f p

theorem node_value {q : Place} {v : Value} {m : Mode}
    (rep : ∀ q ∈ gs, ARec.Rep w q (R q)) (hr : Reach (SK w.ctx R gs m π) fs)
    (get : Memo.ofEntries (nodeEntries [] fs) q = some (.val v)) :
    MayOut w q (.val v) ∧ (v.IsListLike → ¬ MayBePresent w q) := by
  obtain ⟨wit,dom⟩ := node_wit hr
  have inside := dom q _ get
  have choice := wit q inside _ get
  obtain ⟨x,may,_,eq⟩ := witness_real (rep q inside) w.ctx m choice
  exact ⟨eq v rfl ▸ may,TS.listLike_witness_notPresent (rep q inside) w.ctx m choice⟩

/-- The occurrence length applies at partial nodes too. A witness that is a
value is a real outcome, even when the search substitutes a violation elsewhere. -/
theorem pass_length {m : Mode} (H : TS.Hyp w A L) (good : GoodP w A π)
    (ne : ¬ π.IsElement) (ns : ¬ π.expr.IsSizeOf)
    (rep : ∀ q ∈ gs, ARec.Rep w q (R q)) (hr : Reach (SK w.ctx R gs m π) fs)
    (step : Step w.ctx (Memo.ofEntries (nodeEntries [] fs)) π rs o) : o.listLen ≤ longest := by
  obtain ⟨d,Γ,nscope,a,site⟩ := good_placeTyW good
  obtain ⟨T,ty⟩ := infra.occTyped w.ctx A L d Γ nscope _ a H.setup site.1 ns
  have typed := (TS.step_ok H step ne (by
    intro q mem y get v eq
    subst y
    exact TS.mayOut_ok H (node_value rep hr get).1 v rfl)).2
  have len {v : Value} {ts : List Thunk} (eq : o = .val v) (hv : v.asList? = some ts) :
      ts.length ≤ longest :=
    (TS.valTyW_elems (typed v eq (TS.not_rigid_of_asList hv) d Γ nscope a site T ty) hv).1.trans
      (TS.occ_longest H.setup site.1)
  cases o with
  | violation => exact Nat.zero_le _
  | val v =>
    cases v <;> first | exact Nat.zero_le _ | simpa [Outcome.listLen] using len rfl rfl

theorem map_pinned_length (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.map l b⟩)
    (rep : ∀ q ∈ gs, ARec.Rep w q (R q))
    (hr : Reach (SK w.ctx R gs .pass ⟨Φ,.map l b⟩) fs)
    (step : Step w.ctx (Memo.ofEntries (nodeEntries [] fs)) ⟨Φ,.map l b⟩ rs o) :
    o.listLen ≤ pinLen w ⟨Φ,.map l b⟩ := by
  cases step with
  | mapNone get bad =>
    cases o with
    | violation => exact Nat.zero_le _
    | val v => exact (bad v rfl).elim
  | map get ls =>
    obtain ⟨may,closed⟩ := node_value rep hr get
    have fixed := fun change => closed ⟨_,ls⟩ (F.changes _ change)
    have step := Step.map (c := w.ctx) (body := b) get ls
    have valid : Valid w (Memo.ofEntries (nodeEntries [] fs)) [⟨Φ,l⟩] := by
      intro q mem y h
      obtain rfl := List.mem_singleton.mp mem
      cases h.symm.trans get
      exact may
    have depth := worldDepth _ _ _ _ reach map_notElement (Decide.notChanges_of rfl fixed) step valid
    obtain ⟨run,real⟩ := map_run may ls fixed depth
    have out := MayOut.step run real
    have nt := map_not_top F (reached_good reach) fixed
    exact le_pinLen (fun y => ⟨fun h => pinned F (reached_good reach) nt h out,fun h => h.symm ▸ out⟩) rfl

theorem map_static (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.map l b⟩) :
    SearchStatic w ⟨Φ,.map l b⟩ 1 (16 + 4 * max 1 (pinLen w ⟨Φ,.map l b⟩)) := by
  have good := reached_good reach
  obtain ⟨_,_,_,_,site⟩ := good_placeTyW good
  refine ⟨(fun _ h => nomatch h),Lemma.Machine.occ_hasExpr site.1,?_,?_,
    needCost_of (by simp [shapeCost]),?_⟩
  · intro R gs rep dem fs hr rs o step
    exact ⟨by rw [map_read_eq step]; simp; decide,pass_length F.hyp good map_notElement
      (by simp [Expr.IsSizeOf]) rep hr step⟩
  · intro R gs rep dem ng fs rs o hr done
    have step := done_memo_step done
    have len := map_pinned_length F reach rep hr step
    rw [map_read_eq step]
    simp [searchStepCost,shapeCost]
    omega
  · intro R gs rep dem fs rs o hr leaf
    obtain ⟨_,_,_,step,_⟩ := leaf_done_sound hr leaf
    simp [map_read_eq step]

theorem end_reads_le {first : Bool} {c : Ctx} {M : Memo}
    (step : Step c M ⟨Φ,endX first l⟩ rs o) : rs.length ≤ 2 := by
  have eq : endX first l = Lists.endExpr first l := by cases first <;> rfl
  rw [eq] at step
  obtain ⟨tl,rfl,le⟩ := end_read_tail first step
  simpa using le

/-- The two-read Pass rules share the raw arity, longest check and seven-cell minimum. -/
theorem two_read_static (H : TS.Hyp w A L) (good : GoodP w A π)
    (ne : ¬ π.IsElement) (ns : ¬ π.expr.IsSizeOf) (mode : modeOf π.expr = .pass)
    (fits : ∀ q, π.expr = .number q → Fits q)
    (flat : ∀ k, searchStepCost π k ≤ 7)
    (reads : ∀ M rs o, Step w.ctx M π rs o → rs.length ≤ 2) :
    SearchStatic w π 2 7 := by
  obtain ⟨_,_,_,_,site⟩ := good_placeTyW good
  refine ⟨fits,Lemma.Machine.occ_hasExpr site.1,?_,
    fun _ _ _ _ _ _ _ _ _ _ => flat _,⟨fun _ => flat _,le_rfl⟩,?_⟩
  · intro R gs rep dem fs hr rs o step
    rw [mode] at hr
    exact ⟨rs.dedup_sublist.length_le.trans ((reads _ _ _ step).trans (by decide)),
      pass_length H good ne ns rep hr step⟩
  · intro R gs rep dem fs rs o hr leaf
    obtain ⟨_,_,_,step,_⟩ := leaf_done_sound hr leaf
    exact rs.dedup_sublist.length_le.trans (reads _ _ _ step)

theorem end_static (H : TS.Hyp w A L) {first : Bool} (good : GoodP w A ⟨Φ,endX first l⟩) :
    SearchStatic w ⟨Φ,endX first l⟩ 2 7 := by
  have flat (k : Nat) : searchStepCost ⟨Φ,endX first l⟩ k ≤ 7 := by
    cases first <;> exact (Nat.min_le_left 3 k).trans (by decide)
  exact two_read_static H good end_notElement (by cases first <;> simp [endX,Expr.IsSizeOf])
    (modeOf_end first l) (fun _ h => by cases first <;> cases h) flat
    (fun _ _ _ step => end_reads_le step)

theorem list_static (F : FamWorld w A L)
    (other : ∀ p, Reached w A p → ¬ p.IsElement → ¬ p.expr.IsSizeOf → ¬ KeyRule p.expr →
      ¬ Folded p.expr → ¬ ListRule p.expr → StepStatic w A L.rows Cr Cost (keyedCost w) p)
    (p : Place) (reach : Reached w A p) (ne : ¬ p.IsElement)
    (ns : ¬ p.expr.IsSizeOf) (nk : ¬ KeyRule p.expr) (nf : ¬ Folded p.expr) :
    StepStatic w A L.rows (listCr Cr) (listCost w Cost) (keyedCost w) p := by
  by_cases rule : ListRule p.expr
  · obtain ⟨Ψ,x⟩ := p
    cases x <;> simp only [ListRule] at rule
    case map => exact map_static F reach
    case first => exact end_static (first := true) F.hyp (reached_good reach)
    case last => exact end_static (first := false) F.hyp (reached_good reach)
    all_goals trivial
  have eq : listCr Cr p = Cr p ∧ listCost w Cost p = Cost p := by
    obtain ⟨Ψ,x⟩ := p
    cases x <;> first | exact ⟨rfl,rfl⟩ | exact (rule trivial).elim
  simpa only [StepStatic,eq.1,eq.2] using other p reach ne ns nk nf rule

end Lemma.Link.QueryTop
