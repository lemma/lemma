module

public import Proofs.WorksFinite
public import Proofs.QueryLateMade
public import Proofs.QueryFamilyBase
public import Proofs.QueryCutRounds
public import Proofs.TypeSound.F_Apply

/-! **The places of the two worlds that `query` and `required` follow are finitely many**
(`widening_finite`, `possible_finite`). An application makes an instance of an earlier definition
(`acyclic`), and a list that may not change has one value: in the world of the requests that widen a
request by `QueryDepthW.Family.pinned`, in that of the requests that a plan may accept because the first
round finds that value (`Late.Round.still`). -/

@[expose] public section

open Classical

namespace Lemma.Ir.Works

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family FrameHold

variable {w : World} {A : Annotations} {S : Start} {c : Ctx}

/-- An application at a good place is of an earlier definition. -/
theorem acyclic (hS : StructuralSetup w.ctx A) : Acyclic w A := by
  intro Φ f n args hg
  obtain ⟨Γ, ops, a, ho⟩ := good_occR hg
  have hd : Φ.instance.definition < w.ctx.prog.definitions.length := by
    obtain ⟨D, hD, -⟩ := occ_reach ho.toOcc (by simp [Expr.IsSizeOf])
    exact (List.getElem?_eq_some_iff.mp hD).1
  exact ⟨apply_lt hS ho.toOcc, w.ctx.prog.dnum_lt_length hS.scope hd⟩

/-! ## The requests that widen a request -/

theorem widening_lists (hS : Setup c A) : ListsFinite (c.widening A) A S := by
  intro Φ op l b hm hb hc
  have F := famW_widening hS
  have hg : Late.GoodP (c.widening A).whole A ⟨Φ, l⟩ :=
    (F.ranked.operand (Late.goodP_whole.mpr hm.1) (Or.inl (by simp [hb]))).1
  refine Set.Subsingleton.finite fun v hv u hu => ?_
  have := Family.pinned F hg (fun h => hc (Family.top_changes F hg h)) ((Late.mayOut_whole _).mpr hv)
    ((Late.mayOut_whole _).mpr hu)
  cases this
  rfl

/-- **A query of the requests that widen a request makes finitely many places.** -/
theorem widening_finite (hS : Setup c A) (Φ : Frame) :
    {π | MadeP (c.widening A) A Φ.start π}.Finite :=
  made_finite (widening_lists hS) (acyclic hS.structural) (start_finite _ Φ) hS.intake.finite

/-! ## The requests that a plan may accept -/

open Late (CleanF CleanI CleanT CleanV)

/-- The first round of `required`. -/
noncomputable abbrev first (c : Ctx) (n : Nat) : Late.World :=
  Late.round c n (fun _ _ => False) (fun _ _ => False)

theorem first_round (hS : Setup c c.ann) (n : Nat) : Late.Round (first c n) c.ann (chOfA c c.ann) :=
  (Late.table_empty c n).round hS

theorem first_good {Φ : Frame} {e : Expr} (hg : GoodP (c.possible c.ann) c.ann ⟨Φ, e⟩)
    (hc : CleanF c.prog c.ann Φ) : Late.GoodP (first c c.rowDepth) c.ann ⟨Φ, e⟩ :=
  ⟨Fix.good_with (w := (c.acceptingCh fun _ => False).deeper c.rowDepth)
    (Fix.good_of_with (w := (c.acceptingCh fun _ => False).deeper c.rowDepth)
      (Ch := chOfA c c.ann) hg), fun _ => hc⟩

/-- **The first round finds the value of a list that may not change.** -/
theorem first_list (hS : Setup c c.ann) {Φ : Frame} {op l b : Expr} {v : Value}
    (hg : GoodP (c.possible c.ann) c.ann ⟨Φ, op⟩) (hcl : CleanF c.prog c.ann Φ)
    (hb : op.bodyOp? = some (l, b)) (hc : ¬ (c.possible c.ann).Changes ⟨Φ, l⟩)
    (hv : MayOut (c.possible c.ann) ⟨Φ, l⟩ (.val v)) :
    Late.GoodP (first c c.rowDepth) c.ann ⟨Φ, l⟩ ∧ ¬ (first c c.rowDepth).Changes ⟨Φ, l⟩ ∧
      Late.MayOut (first c c.rowDepth) ⟨Φ, l⟩ (.val v) := by
  have R := first_round hS c.rowDepth
  have hgl := (R.ranked.operand (first_good hg hcl) (Or.inl (by simp [hb] : _ = some l))).1
  have hn : ¬ (first c c.rowDepth).Changes ⟨Φ, l⟩ := fun h => hc (R.ch h)
  refine ⟨hgl, hn, R.still hgl hn ?_⟩
  have h := ChangesMono.mono_mayOut (w := c.possible c.ann) (n := 0) (Ch := chOfA c c.ann)
    (Ch' := chOfA c c.ann) (fun _ => rfl) (fun _ h => h) hv
  refine h.resolve_right fun hp => hc ((R.fix hgl).mpr hp)

mutual

/-- **The frames that a query of the requests that a plan may accept makes are clean**, when those that
it starts with are. -/
theorem made_cleanI (hS : Setup c c.ann) (hi : ∀ i, S.inst i → CleanI c.prog c.ann i)
    (hf : ∀ Φ, S.frame Φ → CleanF c.prog c.ann Φ) {i : Instance} :
    MadeI (c.possible c.ann) c.ann S i → CleanI c.prog c.ann i
  | .start h => hi _ h
  | .root => .mk (by simp)
  | .pending _ => .mk (by simp)
  | .row parent _ _ _ _ => clean_row (made_cleanI hS hi hf parent) _ _ _
  | .apply h _ => .mk fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact .pending (made_cleanF hS hi hf h)

theorem made_cleanF (hS : Setup c c.ann) (hi : ∀ i, S.inst i → CleanI c.prog c.ann i)
    (hf : ∀ Φ, S.frame Φ → CleanF c.prog c.ann Φ) {Φ : Frame} :
    MadeF (c.possible c.ann) c.ann S Φ → CleanF c.prog c.ann Φ
  | .start h => hf _ h
  | .base h _ => (made_cleanI hS hi hf h).frameOf _
  | .unknown h _ _ _ => (made_cleanF hS hi hf h).extend (.pending (made_cleanF hS hi hf h))
      fun h => absurd rfl h
  | .element h hg hb hn hv hl hk => by
    have hc := made_cleanF hS hi hf h
    obtain ⟨hgl, hn', hv'⟩ := first_list hS hg hc hb hn hv
    have K := (first_round hS c.rowDepth).ranked
    refine hc.extend ((K.clean trivial hgl hv').elem hl (List.mem_of_getElem? hk))
      fun _ l' b' hb' dd hT => ?_
    rw [hb] at hb'
    cases hb'
    exact (K.row trivial hgl hv' fun _ => hn').2 dd hT _ hl _ (List.mem_of_getElem? hk)

end

theorem possible_lists (hS : Setup c c.ann) {Φ₀ : Frame} (h₀ : HoldF (cleanCheck c.prog c.ann) Φ₀) :
    ListsFinite (c.possible c.ann) c.ann Φ₀.start := by
  intro Φ op l b hm hb hc
  have h₀' : HoldB (cleanCheck c.prog c.ann) (.frame Φ₀) := h₀
  have hcl := made_cleanF hS
    (fun i h => (show HoldI (cleanCheck c.prog c.ann) i from HoldB.within (x := .inst i) h h₀').holds)
    (fun Ψ h => clean_of_hold (HoldB.within (x := .frame Ψ) h h₀')) hm.2
  have F := (first_round hS c.rowDepth).fam
  refine Set.Subsingleton.finite fun v hv u hu => ?_
  obtain ⟨hgl, hn, hv'⟩ := first_list hS hm.1 hcl hb hc hv
  obtain ⟨-, -, hu'⟩ := first_list hS hm.1 hcl hb hc hu
  have := Family.pinned F hgl (fun h => hn (Family.top_changes F hgl h)) hv' hu'
  cases this
  rfl

/-- **A query of the requests that a plan may accept makes finitely many places.** -/
theorem possible_finite (hS : Setup c c.ann) {Φ : Frame} (h : HoldF (cleanCheck c.prog c.ann) Φ) :
    {π | MadeP (c.possible c.ann) c.ann Φ.start π}.Finite :=
  made_finite (possible_lists hS h) (acyclic (w := c.possible c.ann) (TS.setup_none hS).structural) (start_finite _ Φ) (by
    refine Set.finite_empty.subset fun k h => h rfl)

end Lemma.Ir.Works
