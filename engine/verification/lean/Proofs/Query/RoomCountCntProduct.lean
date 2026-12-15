module
public import Proofs.Query.RoomCountCntMap

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 8b: **the scalar forms that pass families
on**: `range`, `lower`, `upper` and `product`.

Each has no instance and no element (a scalar), and a record of its place has its own place and the
families of the places it passes on (`Place.Flows`):
- `cntOK_range`: its two bounds (`k₀.fa + k₁.fa + 1`);
- `cntOK_bound`: `lower` and `upper`, their operand (`k.fa + 1`);
- `cntOK_product`: its body at the elements of its list. A list that does not change has no
  `present` source (`FamWorld.fix`), so one outcome (`pinned`): one list value, of at most `n`
  elements, read at the positions `j + 1`, and `1 ≤ k₀.v` when it is a list (`CntOK.pos`). A list
  that may change has no `AStepOwn.step`, and the body is read at the unknown element (position
  `0`) only. So `1 + max (k₀.v * (n + 1) * B.fa) BA.fa`. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo

variable {w : World} {A : Annotations} {L : Limits}

/-- A set of at most no element has none. -/
theorem AtMost.not_mem_zero {α : Type} {S : Set α} (h : AtMost S 0) (x : α) : x ∉ S := by
  obtain ⟨s, hs, hc⟩ := h
  intro hx
  have := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
  subst this
  simpa using hs x hx

/-- A frame is not its own extension. -/
theorem frame_ne_extend {Φ : Frame} {op : Expr} {t : Thunk} {j : Nat} : Φ ≠ Φ.extend op t j := by
  intro h
  have := congrArg (fun f : Frame => f.bound.length) h
  obtain ⟨i, bs, ow⟩ := Φ
  simp [Frame.extend, Frame.bound] at this

/-- A place of the body at an element of a list, by its index. -/
theorem mem_elementPlaces_idx {op : Expr} {Φ : Frame} {ts : List Thunk} {b : Expr} {r : Place}
    (h : r ∈ elementPlaces op Φ ts b) :
    ∃ j, ∃ hj : j < ts.length, r = ⟨Φ.extend op ts[j] (j + 1), b⟩ := by
  unfold elementPlaces at h
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp h
  exact ⟨i, hi, rfl⟩

/-! ## `range`, `lower`, `upper` -/

/-- **`range`**: a scalar; its own place and the families of its two bounds. -/
theorem cntOK_range (H : TS.Hyp w A L) {Φ : Frame} {lo hi : Expr}
    (hg : GoodP w A ⟨Φ, .range lo hi⟩) {k₀ k₁ : Cnt} (h₀ : CntOK w ⟨Φ, lo⟩ k₀)
    (h₁ : CntOK w ⟨Φ, hi⟩ k₁) : CntOK w ⟨Φ, .range lo hi⟩ ⟨1, 0, 0, k₀.fa + k₁.fa + 1, 0, 0⟩ := by
  refine ⟨cntB_scalar H hg trivial _, pending_empty (cntB_scalar H hg trivial Cnt.zero).el.not_mem_zero,
    fun _ _ _ => le_rfl, fun rec hR a ha => ?_,
    fun _ _ ρ hρ => absurd hρ ((cntB_scalar H hg trivial Cnt.zero).el.not_mem_zero ρ)⟩
  refine fams_le (G := {ρ | ρ ∈ {x : Place | x = ⟨Φ, lo⟩} ∨ ρ ∈ {x : Place | x = ⟨Φ, hi⟩}}) hR ha
    (fun ρ hρ => ?_) (fun f => famU_union (famU_one (h₀.fa rec hR)) (famU_one (h₁.fa rec hR)))
  exact (famStep_flows rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hρ).2

/-- **`lower` and `upper`**: a scalar; its own place and the families of its operand. -/
theorem cntOK_bound (H : TS.Hyp w A L) {Φ : Frame} {e x : Expr} (hg : GoodP w A ⟨Φ, e⟩)
    (hE : e = .lower x ∨ e = .upper x) {k : Cnt} (h : CntOK w ⟨Φ, x⟩ k) :
    CntOK w ⟨Φ, e⟩ ⟨1, 0, 0, k.fa + 1, 0, 0⟩ := by
  have hS : ScalarExpr e := by rcases hE with rfl | rfl <;> trivial
  refine ⟨cntB_scalar H hg hS _, pending_empty (cntB_scalar H hg hS Cnt.zero).el.not_mem_zero,
    fun _ _ _ => le_rfl, fun rec hR a ha => ?_,
    fun _ _ ρ hρ => absurd hρ ((cntB_scalar H hg hS Cnt.zero).el.not_mem_zero ρ)⟩
  refine fams_le (G := {y | y = ⟨Φ, x⟩}) hR ha (fun ρ hρ => ?_) (fun f => famU_one (h.fa rec hR))
  rcases hE with rfl | rfl
  · exact (famStep_flows rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hρ).2
  · exact (famStep_flows rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) hρ).2

/-! ## `product` -/

/-- What a `product` passes on: its body at an element of its list (`BodyFrame`). -/
theorem product_famStep {Φ : Frame} {l b : Expr} {ρ : Place} (h : FamStep w ⟨Φ, .product l b⟩ ρ) :
    MayReadOwn w ⟨Φ, .product l b⟩ ρ ∧
      ∃ t pos, BodyFrame w Φ l t pos ∧ ρ = ⟨Φ.extend (.product l b) t pos, b⟩ := by
  obtain ⟨hr, hf⟩ := famStep_flows rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) h
  refine ⟨hr, ?_⟩
  have hnl : ρ ≠ ⟨Φ, l⟩ := by
    rintro rfl
    obtain ⟨-, t, j, hfr⟩ := hf
    exact frame_ne_extend hfr
  cases hr with
  | step hA hM hρ =>
    cases hA with
    | step hs _ hc =>
      cases hs with
      | product hl hv _ _ =>
        rcases List.mem_cons.mp hρ with rfl | hρ
        · exact absurd rfl hnl
        · obtain ⟨j, hj, rfl⟩ := mem_elementPlaces_idx hρ
          exact ⟨_, _, Or.inr ⟨j, _, _, rfl, hc l b rfl, hM _ List.mem_cons_self _ hl, hv,
            List.getElem?_eq_getElem hj⟩, rfl⟩
      | productNone _ _ =>
        rw [List.mem_singleton] at hρ
        exact absurd hρ hnl
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  | listOf hb _ =>
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact absurd rfl hnl
  | body hb h₁ hp =>
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, _, Or.inl ⟨rfl, rfl, _, h₁, hp⟩, rfl⟩
  | pick hx => simp [Expr.picksFrom?] at hx
  | keyElem hx => rcases hx with h | h <;> cases h
  | keyPlace hx => rcases hx with h | h <;> cases h

/-- **`product`** with one count `B` of its body at the elements of a list that does not change
(positions `j + 1`) and one, `BA`, at the unknown element (position `0`): a scalar; its own place
and the families of the body places it reads, at most `k₀.v * (n + 1)` of count `B` when the list
does not change, one of count `BA` when it may. -/
theorem cntOK_product (F : FamWorld w A L) {Φ : Frame} {l b : Expr}
    (hg : GoodP w A ⟨Φ, .product l b⟩) {k₀ B BA : Cnt} {n : Nat} (h₀ : CntOK w ⟨Φ, l⟩ k₀)
    (hlen : ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts → ts.length ≤ n)
    (hBc : ∀ t j, BodyFrame w Φ l t (j + 1) →
      GoodP w A ⟨Φ.extend (.product l b) t (j + 1), b⟩ →
      CntOK w ⟨Φ.extend (.product l b) t (j + 1), b⟩ B)
    (hBAc : ∀ t, BodyFrame w Φ l t 0 → GoodP w A ⟨Φ.extend (.product l b) t 0, b⟩ →
      CntOK w ⟨Φ.extend (.product l b) t 0, b⟩ BA) :
    CntOK w ⟨Φ, .product l b⟩ ⟨1, 0, 0, 1 + max (k₀.v * (n + 1) * B.fa) BA.fa, 0, 0⟩ := by
  have hgl := (F.ranked.operand hg (Or.inl rfl)).1
  have hS : ScalarExpr (Expr.product l b) := trivial
  refine ⟨cntB_scalar F.hyp hg hS _, pending_empty (cntB_scalar F.hyp hg hS Cnt.zero).el.not_mem_zero,
    fun _ _ _ => le_rfl, fun rec hR a ha => ?_,
    fun _ _ ρ hρ => absurd hρ ((cntB_scalar F.hyp hg hS Cnt.zero).el.not_mem_zero ρ)⟩
  let G : Set Place := {x | GoodP w A x ∧
    ∃ t pos, BodyFrame w Φ l t pos ∧ x = ⟨Φ.extend (.product l b) t pos, b⟩}
  have hGd : ∀ ρ, FamStep w ⟨Φ, .product l b⟩ ρ → ρ ∈ G := by
    intro ρ hρ
    obtain ⟨hr, h⟩ := product_famStep hρ
    exact ⟨(F.ranked.read hg (Record.mayReadOwn_mayRead hr)).1, h⟩
  refine (fams_le hR ha hGd (n := max (k₀.v * (n + 1) * B.fa) BA.fa) (fun f => ?_)).mono
    (fun _ h => h) (Nat.add_comm _ _).le
  by_cases hch : w.Changes ⟨Φ, l⟩
  · have hG1 : AtMost G 1 := (AtMost.singleton
        (⟨Φ.extend (.product l b) (.pending l Φ) 0, b⟩ : Place)).mono (fun σ hσ => ?_) le_rfl
    · refine (famU_le (n := BA.fa) hG1 fun ρ hρ b' hb' => ?_).mono (fun _ h => h)
        (by rw [Nat.one_mul]; exact le_max_right _ _)
      obtain ⟨hgρ, t, pos, hbf, rfl⟩ := hρ
      rcases hbf with ⟨rfl, rfl, hm⟩ | ⟨j, v, ts, rfl, hc, -⟩
      · exact (hBAc _ (Or.inl ⟨rfl, rfl, hm⟩) hgρ).fa rec hR b' hb'
      · exact absurd hch hc
    · obtain ⟨-, t, pos, hbf, rfl⟩ := hσ
      rcases hbf with ⟨rfl, rfl, -⟩ | ⟨j, v, ts, rfl, hc, -⟩
      · rfl
      · exact absurd hch hc
  · have hnp : ¬ MayBePresent w ⟨Φ, l⟩ := fun hm => hch ((F.fix _ hgl).mpr hm)
    by_cases hex : ∃ v ts, MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts
    · obtain ⟨v₀, ts₀, h₀', hv₀⟩ := hex
      have hk1 : 1 ≤ k₀.v := h₀.pos v₀ h₀' ⟨ts₀, hv₀⟩
      have hG : AtMost G ts₀.length := by
        refine (AtMost.list (List.range ts₀.length)
          (fun j => {σ : Place | ∃ t, ts₀[j]? = some t ∧
            σ = ⟨Φ.extend (.product l b) t (j + 1), b⟩})
          (fun _ => 1) (fun j _ => AtMost.sub_one ?_)).mono (fun σ hσ => ?_) ?_
        · intro x hx y hy
          obtain ⟨t, ht, rfl⟩ := hx
          obtain ⟨t', ht', rfl⟩ := hy
          rw [ht] at ht'
          cases ht'
          rfl
        · obtain ⟨-, t, pos, hbf, rfl⟩ := hσ
          rcases hbf with ⟨-, -, hm⟩ | ⟨j, v, ts, rfl, -, hl, hv, hj⟩
          · exact absurd hm hnp
          · have := pinned F hgl hnp hl h₀'
            simp only [Outcome.val.injEq] at this
            subst this
            rw [hv] at hv₀
            cases hv₀
            obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hj
            exact ⟨j, List.mem_range.mpr hlt, t, hj, rfl⟩
        · simp
      refine (famU_le (n := B.fa) hG fun ρ hρ b' hb' => ?_).mono (fun _ h => h) ?_
      · obtain ⟨hgρ, t, pos, hbf, rfl⟩ := hρ
        rcases hbf with ⟨-, -, hm⟩ | ⟨j, v, ts, rfl, hc, hl, hv, hj⟩
        · exact absurd hm hnp
        · exact (hBc t j (Or.inr ⟨j, v, ts, rfl, hc, hl, hv, hj⟩) hgρ).fa rec hR b' hb'
      · have hl := hlen v₀ ts₀ h₀' hv₀
        have h1 : ts₀.length ≤ k₀.v * (n + 1) :=
          (Nat.le_succ_of_le hl).trans (Nat.le_mul_of_pos_left _ hk1)
        exact (Nat.mul_le_mul_right _ h1).trans (le_max_left _ _)
    · refine famU_none (fun ρ hρ => ?_) _
      obtain ⟨-, t, pos, hbf, -⟩ := hρ
      rcases hbf with ⟨-, -, hm⟩ | ⟨j, v, ts, -, -, hl, hv, -⟩
      · exact hnp hm
      · exact hex ⟨v, ts, hl, hv⟩

end Lemma.Link.RoomCount.CntS
