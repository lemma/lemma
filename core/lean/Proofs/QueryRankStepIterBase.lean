module
public import Proofs.QueryRankWorldBase

/-! Part R of the finite world (`sim_plan.md` section F), the rules of the list operators with a
body: the elements of the list of the operand of a good operator are good thunks below the operand,
typed as elements (`RKI.ElemOK`); the body at such an element, at a position other than `0`, is good
and below the operator (`RKI.body_pos`); forcing a good thunk reads good places and gives values below
a place above it (`RKI.forces`); and what `find` reads and gives (`RKI.finds`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations} {L : Limits}

/-- An element of the list of `⟨Φ, l⟩`: a good thunk below it, of the type of the elements of every
list type of `l`. -/
def RKI.ElemOK (w : World) (A : Annotations) (Φ : Frame) (l : Expr) (t : Thunk) : Prop :=
  GoodT w A ⟨Φ, l⟩ t ∧ ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (al : Ann) (E : Elem),
    PlaceTyW w.ctx.prog A ⟨Φ, l⟩ d Γ ns al → Typed w.ctx.prog Γ l (.list E) →
    ThunkTyW w.ctx.prog A Φ t (.elem E) 0

/-- The elements of a good value that is a list are good thunks below its place. -/
theorem RKI.goodV_elems {κ : Place} {v : Value} {ts : List Thunk} (h : GoodV w A κ v)
    (hv : v.asList? = some ts) : ∀ t ∈ ts, GoodT w A κ t := by
  cases h with
  | list h =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    exact h
  | keyed hi _ =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact .ready (.inst (hi r hr))
  | _ => simp [Value.asList?] at hv

/-- The elements of a list that the operand of a good list operator may have. -/
theorem RKI.elems (H : TS.Hyp w A L) {Φ : Frame} {e l b : Expr} {v : Value} {ts : List Thunk}
    (hg : GoodP w A ⟨Φ, e⟩) (hb : e.bodyOp? = some (l, b)) (hm : MayOut w ⟨Φ, l⟩ (.val v))
    (hR : RKOut w A ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, RKI.ElemOK w A Φ l t := by
  have hgl := (ranked_operand H hg (l := l) (Or.inl (by simp [hb]))).1
  have hok := TS.mayOut_ok H hm
  intro t ht
  exact ⟨RKI.goodV_elems (hR hgl v rfl) hv t ht,
    fun d Γ ns al E hP hT => (TS.operand_elems hok hv hP hT).2 t ht⟩

/-- The body of a good list operator, at an element of its list at a position other than `0`, is
good and below it. -/
theorem RKI.body_pos (H : TS.Hyp w A L) {Φ : Frame} {e l b : Expr} {t : Thunk} {j : Nat}
    (hg : GoodP w A ⟨Φ, e⟩) (hb : e.bodyOp? = some (l, b)) (ht : RKI.ElemOK w A Φ l t)
    (hj : j ≠ 0) :
    GoodP w A ⟨Φ.extend e t j, b⟩ ∧ μ w A ⟨Φ.extend e t j, b⟩ < μ w A ⟨Φ, e⟩ := by
  have hR := H.setup.planned.haccepted.hranked
  have hse := Expr.not_sizeOf_of_bodyOp hb
  obtain ⟨hne, hF⟩ := hg.inv
  have hnl : ¬ LeafW w ⟨Φ, e⟩ :=
    not_leaf (fun f n args h => by subst h; simp [Expr.bodyOp?] at hb)
      (by cases e <;> simp_all [Expr.bodyOp?, Expr.IsGiven])
  have hpt : ∀ r l', TiedW w A ⟨Φ, e⟩ r l' → ∃ pa : Ann,
      TiedW w A ⟨Φ.extend e t j, b⟩ pa.rank pa.layer ∧
      (pa.rank < r ∨ (pa.rank = r ∧ pa.layer < l')) := by
    intro r l' h
    obtain ⟨d, Γ, ns, ops, a, hd, hocc, hFT, h1, h2⟩ := tiedW_inv hse h
    have hr := hocc.ranked hR
    have hl := hr.length_eq
    rw [Expr.parts_of_bodyOp hb] at hl
    obtain ⟨al, ab, hp⟩ : ∃ al ab, a.parts = [al, ab] := by
      match hp : a.parts, hl with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    obtain ⟨-, hbb, E, T₀, hT, hty, hrb⟩ := hr.body_inv hb hp
    have hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a := ⟨hocc.toOcc, hFT⟩
    have hPl : PlaceTyW w.ctx.prog A ⟨Φ, l⟩ d Γ ns al := ⟨(OccR.operand hocc hb hp).toOcc, hFT⟩
    have hF' : FrameTyW w.ctx.prog A (Φ.extend e t j) (Γ.push (.elem E)) (0 :: ns) :=
      TS.frameW_extend_pos hFT (ht.2 d Γ ns al E hPl hT) (TS.elem_wf H hP hT) hj
    have hocc' : OccR w.ctx.prog A d (Γ.push (.elem E)) (0 :: ns) ((al.rank, al.layer) :: ops)
        (Φ.extend e t j).operators (Φ.extend e t j).owner b ab := by
      have h1 : (Φ.extend e t j).operators = e :: Φ.operators := by
        simp [Frame.extend, Frame.operators, Frame.bound]
      have h2 : (Φ.extend e t j).owner = Φ.owner := by
        simp [Frame.extend, Frame.owner]
      rw [h1, h2]
      exact OccR.body hocc hb hp hT hty hrb
    refine ⟨ab, tiedW_of (hocc.operand_not_sizeOf H.setup hb).2 hd hocc' hF', ?_⟩
    subst h1 h2
    exact hbb
  have hmu : μ w A ⟨Φ.extend e t j, b⟩ < μ w A ⟨Φ, e⟩ := by
    obtain ⟨r, l', h⟩ := hne
    refine mu_lt ⟨r, l', h⟩ hnl fun r l' h => ?_
    obtain ⟨pa, hpa, hb'⟩ := hpt r l' h
    refine ⟨_, _, hpa, ?_⟩
    rcases hb' with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl ⟨h1, rfl, h2⟩))
  have htied : ∃ r l', TiedW w A ⟨Φ.extend e t j, b⟩ r l' := by
    obtain ⟨r, l', h⟩ := hne
    obtain ⟨pa, hpa, -⟩ := hpt r l' h
    exact ⟨_, _, hpa⟩
  refine ⟨GoodP.mk htied ?_, hmu⟩
  rcases Φ with ⟨i, bs, ow⟩
  cases hF with
  | mk hi hbs =>
    show GoodF w A (.mk i (((t, j), e) :: bs) ow)
    refine GoodF.mk hi ?_
    intro k t' j' op hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
      exact GoodB.pos (i := i) (bs := ((t, j), e) :: bs) (ow := ow) (k := 0) hb hj ht.1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      exact GoodB.cons _ (hbs k t' j' op hk)

/-- The places of a body at the elements of the list of a good list operator are good and below
it. -/
theorem RKI.elementPlaces_good (H : TS.Hyp w A L) {Φ : Frame} {e l b : Expr} {ts : List Thunk}
    (hg : GoodP w A ⟨Φ, e⟩) (hb : e.bodyOp? = some (l, b))
    (hts : ∀ t ∈ ts, RKI.ElemOK w A Φ l t) :
    ∀ r ∈ elementPlaces e Φ ts b, GoodP w A r ∧ μ w A r < μ w A ⟨Φ, e⟩ := by
  intro r hr
  obtain ⟨t, ht, j, rfl⟩ := TS.mem_elementPlaces hr
  exact RKI.body_pos H hg hb (hts t ht) (Nat.succ_ne_zero j)

/-- Forcing a good thunk below `κ`, with `κ` below `π`: the place read is good and below `π`, and the
value is below `π`. -/
theorem RKI.forces {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome} {κ π : Place}
    (h : Forces M t rt o) (ht : GoodT w A κ t) (hlt : μ w A κ < μ w A π)
    (hM : ∀ r ∈ rt, ∀ o', M r = some o' → RKOut w A r o') :
    (∀ r ∈ rt, GoodP w A r ∧ μ w A r < μ w A π) ∧ OutRk w A π o := by
  cases h with
  | ready =>
    cases ht with
    | ready hv =>
      refine ⟨fun r hr => by simp at hr, fun v' hv' => ?_⟩
      cases hv'
      exact hv.mono (le_of_lt hlt)
  | pending hm =>
    cases ht with
    | pending hgp hle =>
      have hlt' := lt_of_le_of_lt hle hlt
      refine ⟨fun r hr => ?_, (hM _ (List.mem_singleton_self _) _ hm hgp).mono (le_of_lt hlt')⟩
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨hgp, hlt'⟩

/-- What `find` reads at the elements of its list, from a position of `1` or more, and gives. -/
theorem RKI.finds (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {l cond : Expr}
    (hg : GoodP w A ⟨Φ, .find l cond⟩) :
    ∀ {k : Nat} {ts : List Thunk} {rs : List Place} {o : Outcome},
      (∀ t ∈ ts, RKI.ElemOK w A Φ l t) → Finds w.ctx M (.find l cond) Φ cond k ts rs o → 1 ≤ k →
      (∀ r ∈ rs, ∀ o', M r = some o' → RKOut w A r o') →
      (∀ r ∈ rs, GoodP w A r ∧ μ w A r < μ w A ⟨Φ, .find l cond⟩) ∧
        OutRk w A ⟨Φ, .find l cond⟩ o := by
  have hlt := (ranked_operand H hg (l := l) (Or.inl rfl)).2
  have hbo : (Expr.find l cond).bodyOp? = some (l, cond) := rfl
  intro k ts
  induction ts generalizing k with
  | nil =>
    intro rs o hts h hk hM
    cases h
    exact ⟨fun r hr => by simp at hr, fun v hv => by cases hv⟩
  | cons t rest ih =>
    intro rs o hts h hk hM
    have hc := RKI.body_pos H hg hbo (hts t List.mem_cons_self) (j := k) (by omega)
    cases h with
    | isTrue hc' hf =>
      have hF := RKI.forces hf (hts t List.mem_cons_self).1 hlt
        (fun r hr o' hm => hM r (List.mem_cons_of_mem _ hr) o' hm)
      refine ⟨fun r hr => ?_, hF.2⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hc
      · exact hF.1 r hr
    | isFalse hc' hr =>
      have hI := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) hr (by omega)
        (fun r hr o' hm => hM r (List.mem_cons_of_mem _ hr) o' hm)
      refine ⟨fun r hr' => ?_, hI.2⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hc
      · exact hI.1 r hr'
    | other hc' hn =>
      refine ⟨fun r hr => ?_, outRk_noValue hn⟩
      simp only [List.mem_singleton] at hr
      subst hr
      exact hc

end Rank

end QueryDepthW

end Lemma.Ir
