module

public import Proofs.QueryCutOrigin
public import Proofs.QueryRankStepBasicUnit

/-! **The values of a rule at a good place of a world with late reads**: what the reads are, the values
are (`Origin.closed`): good (`loose_keeps`), below the place when the reads are below it (`below_keeps`),
and clean (`clean_keeps`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Late

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- A good value, below some place. -/
def LooseV (w : Ir.World) (A : Annotations) (v : Value) : Prop := ∃ κ, GoodV w A κ v

/-- A good thunk, below some place. -/
def LooseT (w : Ir.World) (A : Annotations) (t : Thunk) : Prop := ∃ κ, GoodT w A κ t

/-- Finitely many good thunks are below one place. -/
theorem looseT_all {w : Ir.World} : ∀ {ts : List Thunk}, Place → (∀ t ∈ ts, LooseT w A t) →
    ∃ κ, ∀ t ∈ ts, GoodT w A κ t
  | [], π, _ => ⟨π, by simp⟩
  | t :: ts, π, h => by
    obtain ⟨κ, hκ⟩ := looseT_all π fun t' h' => h t' (List.mem_cons_of_mem _ h')
    obtain ⟨κ', hκ'⟩ := h t List.mem_cons_self
    rcases le_total (μ w A κ) (μ w A κ') with hle | hle
    · refine ⟨κ', fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hκ'
      · exact (hκ x hx).mono hle
    · refine ⟨κ, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hκ'.mono hle
      · exact hκ x hx

/-- Finitely many good values are below one place. -/
theorem looseV_all {w : Ir.World} {vs : List Value} (π : Place) (h : ∀ v ∈ vs, LooseV w A v) :
    ∃ κ, ∀ v ∈ vs, GoodV w A κ v := by
  obtain ⟨κ, hκ⟩ := looseT_all (w := w) (A := A) (ts := vs.map .ready) π fun t ht => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact (h v hv).imp fun _ h => .ready h
  refine ⟨κ, fun v hv => ?_⟩
  cases hκ _ (List.mem_map.mpr ⟨v, hv, rfl⟩) with
  | ready h => exact h

theorem goodV_inst {w : Ir.World} {κ : Place} {i : Instance} : GoodV w A κ (.inst i) ↔ GoodI w A i :=
  ⟨RKR.goodI_of, .inst⟩

theorem cleanV_rigid {P : Program} {v : Value} (h : v.Rigid) : CleanV P A v :=
  .mk (fun i hi => by subst hi; cases h with | scalar h => simp [view] at h)
    fun ts hts => by rw [h.asList_none] at hts; cases hts

/-- The body of a list operator at a good place, at an element of its list, is good and below the place,
when the list does not change. -/
theorem body_good (H : TS.Hyp w A) {Φ : Frame} {e l b : Expr} (hg : GoodP w A ⟨Φ, e⟩)
    (hb : e.bodyOp? = some (l, b)) (hc : ¬ w.Changes ⟨Φ, l⟩) {u : Value} {ts : List Thunk} {t : Thunk}
    {j : Nat} (hmo : Fact w A ⟨Φ, l⟩ (.val u)) (hv : u.asList? = some ts) (ht : t ∈ ts) (hj : j ≠ 0) :
    GoodP w A ⟨Φ.extend e t j, b⟩ ∧ μ w A ⟨Φ.extend e t j, b⟩ < μ w A ⟨Φ, e⟩ := by
  have hgl : GoodP w A ⟨Φ, l⟩ := ⟨(ranked_operand H hg.1 (Or.inl (by simp [hb]))).1, hg.2⟩
  have htt : w.Tight ⟨Φ, l⟩ := fun _ => hc
  refine (RKI.body_pos H hg.1 hb (RKI.elems H hg.1 hb hmo.out (fun _ => hmo.rank hgl htt) hv _ ht)
    hj).imp_left fun h => ⟨h, fun hcut => (hg.2 hcut).extend
      ((hmo.clean hcut hgl _ rfl).elem hv ht) fun _ l' b' hb' dd hT => ?_⟩
  rw [hb] at hb'
  cases hb'
  exact (hmo.row hcut hgl htt _ rfl).2 dd hT ts hv _ ht

section Keeps

variable (H : TS.Hyp w A) {S : Place → Value → Prop} {π : Place} (hg : GoodP w A π)
  (hS : ∀ r x, S r x → Fact w A r (.val x))
  (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)

include H hg hS hc

theorem loose_keeps : Keeps S π (LooseV w A) (LooseT w A) (GoodI w A) where
  rigid h := ⟨π, goodV_rigid h⟩
  inst := ⟨fun ⟨_, h⟩ => RKR.goodI_of h, fun h => ⟨π, .inst h⟩⟩
  elems := fun ⟨κ, h⟩ hv ht => ⟨κ, RKR.goodT_asList h hv ht⟩
  list h := (looseT_all π h).imp fun _ h => .list h
  ready := fun ⟨κ, h⟩ => ⟨κ, by cases h with | ready h => exact h⟩
  keyed {rows} hi hk := by
    obtain ⟨κ, h⟩ := looseV_all (w := w) (A := A) (vs := rows.flatMap (·.2)) π fun x hx => by
      obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
      exact hk r hr x hx
    exact ⟨κ, .keyed hi fun r hr x hx => h x (List.mem_flatMap.mpr ⟨r, hr, hx⟩)⟩
  self := Lemma.Ir.QueryDepthW.Rank.RKR.goodF_inst hg.1.inv.2
  part {es ty} he e hm := by
    obtain ⟨Φ, x⟩ := π
    simp only at he
    subst he
    have h := RKB.part H (e := .list es ty) (by simpa [Expr.parts] using hm) rfl (by simp [Expr.IsGiven])
      (by simp) (by simp) hg.1
    exact ⟨_, .pending h.1 h.2.le⟩
  apply {f n args} he := by
    obtain ⟨Φ, x⟩ := π
    simp only at he
    subst he
    exact RKB.apply_inst H hg.1
  body he h hv ht hj := by
    obtain ⟨Φ, x⟩ := π
    simp only at he
    subst he
    have h := body_good H hg rfl (hc _ _ rfl) (hS _ _ h) hv ht hj
    exact ⟨_, .pending h.1.1 h.2.le⟩
  binder {k t} he ht := by
    obtain ⟨Φ, x⟩ := π
    simp only at he ht
    subst he
    obtain ⟨j, op, hb, -⟩ := TS.binders_getElem ht
    exact (RKR.binder_below H hg.1 hb).imp fun _ h => h.1

theorem below_keeps : Keeps S π (GoodV w A π) (GoodT w A π) (GoodI w A) where
  rigid h := goodV_rigid h
  inst := goodV_inst
  elems := RKR.goodT_asList
  list h := .list h
  ready h := by cases h with | ready h => exact h
  keyed hi hk := .keyed hi hk
  self := Lemma.Ir.QueryDepthW.Rank.RKR.goodF_inst hg.1.inv.2
  part {es ty} he e hm := by
    obtain ⟨Φ, x⟩ := π
    simp only at he
    subst he
    have h := RKB.part H (e := .list es ty) (by simpa [Expr.parts] using hm) rfl (by simp [Expr.IsGiven])
      (by simp) (by simp) hg.1
    exact .pending h.1 h.2.le
  apply := (loose_keeps H hg hS hc).apply
  body he h hv ht hj := by
    obtain ⟨Φ, x⟩ := π
    simp only at he
    subst he
    have h := body_good H hg rfl (hc _ _ rfl) (hS _ _ h) hv ht hj
    exact .pending h.1.1 h.2.le
  binder {k t} he ht := by
    obtain ⟨Φ, x⟩ := π
    simp only at he ht
    subst he
    obtain ⟨j, op, hb, -⟩ := TS.binders_getElem ht
    obtain ⟨κ, h, hlt⟩ := RKR.binder_below H hg.1 hb
    exact h.mono hlt.le

theorem clean_keeps (hcut : w.cut) : Keeps S π (CleanV w.ctx.prog A) (CleanT w.ctx.prog A)
    (CleanI w.ctx.prog A) where
  rigid h := cleanV_rigid h
  inst := ⟨fun h => h.inst, fun h => .mk (fun i hi => by cases hi; exact h) fun ts hts => by cases hts⟩
  elems h hv ht := h.elem hv ht
  list h := .mk (fun i hi => by cases hi) fun ts hts => by cases hts; exact h
  ready h := by cases h with | ready h => exact h
  keyed {rows} hi _ := .mk (fun i hi => by cases hi) fun ts hts t ht => by
    cases hts
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact .ready (.mk (fun i hi' => by cases hi'; exact hi r hr) fun ts hts => by cases hts)
  self := (hg.2 hcut).inst
  part _ _ _ := .pending (hg.2 hcut)
  apply _ := .mk fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact .pending (hg.2 hcut)
  body he h hv ht hj := by
    obtain ⟨Φ, x⟩ := π
    simp only at he
    subst he
    exact .pending ((body_good H hg rfl (hc _ _ rfl) (hS _ _ h) hv ht hj).1.2 hcut)
  binder _ ht := (hg.2 hcut).binder ht

end Keeps

end Late

end Lemma.Ir
