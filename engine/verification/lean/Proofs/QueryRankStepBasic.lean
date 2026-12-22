module
public import Proofs.QueryRankStepBasicUnit

/-! The rules of a place of the basic group
(`RKB.stepR_*`): the leaves, an application, a unit, the size of a unit, the primitives, ranges and
their ends, `member`, `and`, `or`, `choose`, `violate`, a list, `append`, `top` and `lookup`. A good
place reads good places below it, and gives values below it (`RKStep`). The rules of `boolean`,
`number`, `text` and `self` need no hypothesis on the world. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-! ## Leaves -/

theorem RKB.stepR_boolean {M : Memo} {Φ : Frame} {b : Bool}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .boolean b⟩ rs o) : RKStep w A M ⟨Φ, .boolean b⟩ rs o := by
  intro _ _
  cases h with
  | boolean => exact ⟨fun r hr => by simp at hr, fun v hv => by cases hv; exact .bool⟩

theorem RKB.stepR_number {M : Memo} {Φ : Frame} {q : ℚ}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .number q⟩ rs o) : RKStep w A M ⟨Φ, .number q⟩ rs o := by
  intro _ _
  cases h with
  | number => exact ⟨fun r hr => by simp at hr, fun v hv => by cases hv; exact .num⟩

theorem RKB.stepR_text {M : Memo} {Φ : Frame} {s : List Nat}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .text s⟩ rs o) : RKStep w A M ⟨Φ, .text s⟩ rs o := by
  intro _ _
  cases h with
  | text => exact ⟨fun r hr => by simp at hr, fun v hv => by cases hv; exact .text⟩

theorem RKB.stepR_self {M : Memo} {Φ : Frame}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .self⟩ rs o) : RKStep w A M ⟨Φ, .self⟩ rs o := by
  intro hG _
  cases h with
  | self =>
    exact ⟨fun r hr => by simp at hr,
      fun v hv => by cases hv; exact .inst (Lemma.Ir.QueryDepthW.Rank.RKR.goodF_inst hG.inv.2)⟩

theorem RKB.stepR_list (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {es : List Expr} {ty : Elem}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .list es ty⟩ rs o) : RKStep w A M ⟨Φ, .list es ty⟩ rs o := by
  intro hG _
  cases h with
  | list =>
    refine ⟨fun r hr => by simp at hr, fun v hv => ?_⟩
    cases hv
    refine .list fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hg, hlt⟩ := RKB.part H (e := .list es ty) he rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h) hG
    exact .pending hg (le_of_lt hlt)

/-! ## Strict operators of their parts -/

theorem RKB.stepR_prim (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {op : Op} {es : List Expr}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .prim op es⟩ rs o) : RKStep w A M ⟨Φ, .prim op es⟩ rs o := by
  intro hG hm
  cases h with
  | prim hgs ho =>
    have hrd := RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
      (fun r hr => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        exact ⟨x, hx, rfl⟩)
    exact ⟨hrd, RKB.strict_out hgs (RKB.memo_out hm hrd) ho
      (fun _ _ v hv => goodV_rigid (TS.GivenP.primOut_rigid hv))⟩

theorem RKB.stepR_violate (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {g : Nat} {es : List Expr}
    {ty : Ty} {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .violate g es ty⟩ rs o) : RKStep w A M ⟨Φ, .violate g es ty⟩ rs o := by
  intro hG hm
  cases h with
  | violate hgs ho =>
    have hrd := RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
      (fun r hr => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        exact ⟨x, hx, rfl⟩)
    exact ⟨hrd, RKB.strict_out hgs (RKB.memo_out hm hrd) ho
      (fun _ _ v hv => by simp [Ctx.raise] at hv)⟩

/-- Two parts read in order. -/
theorem RKB.two_parts {Φ : Frame} {e x y : Expr} (hp : e.parts = [x, y]) :
    ∀ r ∈ [(⟨Φ, x⟩ : Place), ⟨Φ, y⟩], ∃ p ∈ e.parts, r = ⟨Φ, p⟩ := by
  intro r hr
  rw [hp]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨x, by simp, rfl⟩
  · exact ⟨y, by simp, rfl⟩

/-- One part read. -/
theorem RKB.one_part {Φ : Frame} {e x : Expr} (hp : e.parts = [x]) :
    ∀ r ∈ [(⟨Φ, x⟩ : Place)], ∃ p ∈ e.parts, r = ⟨Φ, p⟩ := by
  intro r hr
  rw [hp]
  simp only [List.mem_singleton] at hr
  exact ⟨x, by simp, hr⟩

theorem RKB.stepR_range (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {lo hi : Expr}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .range lo hi⟩ rs o) : RKStep w A M ⟨Φ, .range lo hi⟩ rs o := by
  intro hG hm
  cases h with
  | range hgs ho =>
    have hrd := RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h) (RKB.two_parts rfl)
    exact ⟨hrd, RKB.strict_out hgs (RKB.memo_out hm hrd) ho
      (fun _ hvs _ hv => RKB.rangeOut_good hvs hv)⟩

theorem RKB.stepR_isVeto (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {e : Expr}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .isVeto e⟩ rs o) : RKStep w A M ⟨Φ, .isVeto e⟩ rs o := by
  intro hG _
  cases h with
  | @isVeto _ _ operand _ =>
    have hrd := RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h) (RKB.one_part rfl)
    refine ⟨hrd, fun v hv => ?_⟩
    cases operand with
    | val => cases hv; exact .bool
    | violation =>
      simp only [Outcome.inspectVeto, Outcome.vetoStatus] at hv
      split at hv <;> cases hv
      exact .bool

theorem RKB.stepR_lower (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {e : Expr}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .lower e⟩ rs o) : RKStep w A M ⟨Φ, .lower e⟩ rs o := by
  intro hG hm
  cases h with
  | lower hgs ho =>
    have hrd := RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h) (RKB.one_part rfl)
    exact ⟨hrd, RKB.strict_out hgs (RKB.memo_out hm hrd) ho
      (fun _ hvs _ hv => RKB.endOut_good hvs hv)⟩

theorem RKB.stepR_upper (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {e : Expr}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .upper e⟩ rs o) : RKStep w A M ⟨Φ, .upper e⟩ rs o := by
  intro hG hm
  cases h with
  | upper hgs ho =>
    have hrd := RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h) (RKB.one_part rfl)
    exact ⟨hrd, RKB.strict_out hgs (RKB.memo_out hm hrd) ho
      (fun _ hvs _ hv => RKB.endOut_good hvs hv)⟩

theorem RKB.stepR_member (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {x r : Expr}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .member x r⟩ rs o) : RKStep w A M ⟨Φ, .member x r⟩ rs o := by
  intro hG hm
  cases h with
  | member hgs ho =>
    have hrd := RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h) (RKB.two_parts rfl)
    exact ⟨hrd, RKB.strict_out hgs (RKB.memo_out hm hrd) ho
      (fun _ _ _ hv => RKB.memberOut_good hv)⟩

theorem RKB.stepR_append (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {a b : Expr}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .append a b⟩ rs o) : RKStep w A M ⟨Φ, .append a b⟩ rs o := by
  intro hG hm
  cases h with
  | append hgs ho =>
    have hrd := RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h) (RKB.two_parts rfl)
    exact ⟨hrd, RKB.strict_out hgs (RKB.memo_out hm hrd) ho
      (fun _ hvs _ hv => RKB.appendOut_good hvs hv)⟩

theorem RKB.stepR_top (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l n : Expr}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .top l n⟩ rs o) : RKStep w A M ⟨Φ, .top l n⟩ rs o := by
  intro hG hm
  cases h with
  | top hgs ho =>
    have hrd := RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h) (RKB.two_parts rfl)
    exact ⟨hrd, RKB.strict_out hgs (RKB.memo_out hm hrd) ho
      (fun _ hvs _ hv => RKB.topOut_good hvs hv)⟩

theorem RKB.stepR_lookup (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {t : Expr} {ks : List Expr}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .lookup t ks⟩ rs o) : RKStep w A M ⟨Φ, .lookup t ks⟩ rs o := by
  intro hG hm
  cases h with
  | lookup hgs ho =>
    have hrd := RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
      (fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨t, List.mem_cons_self, rfl⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
          exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩)
    exact ⟨hrd, RKB.strict_out hgs (RKB.memo_out hm hrd) ho
      (fun _ hvs _ hv => RKB.lookupOut_good hvs hv)⟩

/-! ## `and`, `or`, `choose` -/

theorem RKB.stepR_and (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {es : List Expr}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .and es⟩ rs o) : RKStep w A M ⟨Φ, .and es⟩ rs o := by
  intro hG _
  cases h with
  | and hgj ho =>
    refine ⟨RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
      (fun r hr => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (Lemma.Ir.QueryDepthW.TS.seekGetJunction_sub hgj r hr)
        exact ⟨x, hx, rfl⟩), outRk_rigid (QuerySimStepList.junction_scalar ho)⟩

theorem RKB.stepR_or (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {es : List Expr}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .or es⟩ rs o) : RKStep w A M ⟨Φ, .or es⟩ rs o := by
  intro hG _
  cases h with
  | or hgj ho =>
    refine ⟨RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
      (fun r hr => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (Lemma.Ir.QueryDepthW.TS.seekGetJunction_sub hgj r hr)
        exact ⟨x, hx, rfl⟩), outRk_rigid (QuerySimStepList.junction_scalar ho)⟩

theorem RKB.stepR_choose (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {d : Expr}
    {bs : List (Expr × Expr)} {ty : Ty} {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .choose d bs ty⟩ rs o) : RKStep w A M ⟨Φ, .choose d bs ty⟩ rs o := by
  intro hG hm
  cases h with
  | choose hC =>
    have hrd := RKB.reads_parts H hG rfl (by simp [Expr.IsGiven])
      (fun _ _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
      (fun r hr => by
        obtain ⟨x, rfl, hx⟩ := TS.chooses_reads hC r hr
        refine ⟨x, ?_, rfl⟩
        simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
        rcases hx with rfl | ⟨y, hy | hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨(x, y), List.mem_reverse.mp hy, by simp⟩
        · exact Or.inr ⟨(y, x), List.mem_reverse.mp hy, by simp⟩)
    refine ⟨hrd, ?_⟩
    rcases TS.chooses_out hC with hnv | ⟨x, hx, hM, -⟩
    · exact outRk_noValue hnv
    · exact RKB.memo_out hm hrd _ hx _ hM

end Rank

end QueryDepthW

end Lemma.Ir
