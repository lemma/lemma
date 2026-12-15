module
public import Proofs.Query.RoomCountCntGiven

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 8: **`map`**, counted abstractly.

The elements of `map l b` are its body in the frame of an element: at the position `j + 1` of the one
list value of `l` when `l` does not change (`l` is then pinned, so every element is of one list, at
most `n` of them when its lists are at most `n` long), or at the unknown element (the position `0`)
when it may (one element). So `el ≤ n + 1`, and the instances of the elements are at most
`(n + 1) * B.v` when the body has at most `B.v` instances in each such frame. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo

variable {w : World} {A : Annotations} {L : Limits}

/-- The frames of the body of a list operator `op` with list `l` that the world binds (`LegitBind`
with the operand found): the unknown element of a list that may change, or an element of the one
list value of a list that does not. -/
def BodyFrame (w : World) (Φ : Frame) (l : Expr) (t : Thunk) (pos : Nat) : Prop :=
  (pos = 0 ∧ t = .pending l Φ ∧ MayBePresent w ⟨Φ, l⟩) ∨
    ∃ j v ts, pos = j + 1 ∧ ¬ w.Changes ⟨Φ, l⟩ ∧ MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts ∧
      ts[j]? = some t

theorem map_elem (F : FamWorld w A L) {Φ : Frame} {l b : Expr} (hg : GoodP w A ⟨Φ, .map l b⟩)
    {t : Thunk} (h : ElemFrom w ⟨Φ, .map l b⟩ t) :
    (∃ t' pos, BodyFrame w Φ l t' pos ∧ t = .pending b (Φ.extend (.map l b) t' pos)) ∨
      SupScalar t := by
  rcases elem_cases F hg h with hs | ⟨v, ts, -, hG, -, -⟩ | ⟨_, _, _, _, h', -⟩ | hS | hL |
      ⟨Φ', l', b', o₁, h', h₁, hp, rfl⟩
  · cases hs with
    | pass _ hf _ => simp [Place.Flows] at hf
  · cases hG
  · cases h'
  · exact Or.inr hS
  · cases hL with
    | mapV hl hv hj hch => exact Or.inl ⟨_, _, Or.inr ⟨_, _, _, rfl, hch, hl, hv, hj⟩, rfl⟩
  · simp only [Place.mk.injEq, Expr.map.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact Or.inl ⟨_, _, Or.inl ⟨rfl, rfl, ⟨o₁, h₁, hp⟩⟩, rfl⟩

/-- **`map`** with one count `B` of its body at the elements of a list that does not change
(positions `j + 1`) and one, `BA`, at the unknown element (position `0`): no instance; at most
`n + 1` elements; their instances at most `(n + 1) * B.v` when the list does not change and `BA.v`
when it may; its own place; the places of its elements have the families of the body. -/
theorem cntOK_map2 (F : FamWorld w A L) {Φ : Frame} {l b : Expr} (hg : GoodP w A ⟨Φ, .map l b⟩)
    {B BA : Cnt} {n : Nat}
    (hlen : ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts → ts.length ≤ n)
    (hBc : ∀ t j, BodyFrame w Φ l t (j + 1) → GoodP w A ⟨Φ.extend (.map l b) t (j + 1), b⟩ →
      CntOK w ⟨Φ.extend (.map l b) t (j + 1), b⟩ B)
    (hBAc : ∀ t, BodyFrame w Φ l t 0 → GoodP w A ⟨Φ.extend (.map l b) t 0, b⟩ →
      CntOK w ⟨Φ.extend (.map l b) t 0, b⟩ BA) :
    CntOK w ⟨Φ, .map l b⟩ ⟨1, max ((n + 1) * B.v) BA.v, n + 1, 1, max B.v BA.v, max B.fa BA.fa⟩ := by
  have hB := fun t j hbf hgb => (hBc t j hbf hgb).v
  have hBA := fun t hbf hgb => (hBAc t hbf hgb).v
  have hgl := (F.ranked.operand hg (Or.inl rfl)).1
  have hEl : AtMost (ElemPl w ⟨Φ, .map l b⟩) (n + 1) := by
    by_cases hch : w.Changes ⟨Φ, l⟩
    · refine (AtMost.singleton (⟨Φ.extend (.map l b) (.pending l Φ) 0, b⟩ : Place)).mono
        (fun σ hσ => ?_) (by omega)
      rcases map_elem F hg hσ with ⟨t', pos, hbf, h1⟩ | ⟨x, h1, -⟩
      · rcases hbf with ⟨rfl, rfl, -⟩ | ⟨j, v, ts, -, hc, -⟩
        · obtain ⟨Ψ, e⟩ := σ
          simp only [Thunk.pending.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          rfl
        · exact absurd hch hc
      · cases h1
    · by_cases hex : ∃ v ts, MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts
      · obtain ⟨v₀, ts₀, h₀, hv₀⟩ := hex
        have hnp : ¬ MayBePresent w ⟨Φ, l⟩ := fun hm => hch ((F.fix _ hgl).mpr hm)
        refine (AtMost.list (List.range ts₀.length)
          (fun j => {σ : Place | ∃ t, ts₀[j]? = some t ∧ σ = ⟨Φ.extend (.map l b) t (j + 1), b⟩})
          (fun _ => 1) (fun j _ => AtMost.sub_one ?_)).mono (fun σ hσ => ?_) ?_
        · intro x hx y hy
          obtain ⟨t, ht, rfl⟩ := hx
          obtain ⟨t', ht', rfl⟩ := hy
          rw [ht] at ht'
          cases ht'
          rfl
        · rcases map_elem F hg hσ with ⟨t', pos, hbf, h1⟩ | ⟨x, h1, -⟩
          · rcases hbf with ⟨-, -, hm⟩ | ⟨j, v, ts, rfl, -, hl, hv, hj⟩
            · exact absurd hm hnp
            · have := pinned F hgl hnp hl h₀
              simp only [Outcome.val.injEq] at this
              subst this
              rw [hv] at hv₀
              cases hv₀
              obtain ⟨Ψ, e⟩ := σ
              simp only [Thunk.pending.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hj
              exact ⟨j, List.mem_range.mpr hlt, t', hj, rfl⟩
          · cases h1
        · simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, mul_one]
          have := hlen v₀ ts₀ h₀ hv₀
          omega
      · refine AtMost.none (fun σ hσ => ?_) _
        rcases map_elem F hg hσ with ⟨t', pos, hbf, -⟩ | ⟨x, h1, -⟩
        · rcases hbf with ⟨-, -, hm⟩ | ⟨j, v, ts, -, -, hl, hv, -⟩
          · exact hch ((F.fix _ hgl).mpr hm)
          · exact hex ⟨v, ts, hl, hv⟩
        · cases h1
  have hBoth : ∀ t pos, BodyFrame w Φ l t pos → GoodP w A ⟨Φ.extend (.map l b) t pos, b⟩ →
      AtMost (InstS w ⟨Φ.extend (.map l b) t pos, b⟩) (max B.v BA.v) := by
    intro t pos hbf hgb
    cases pos with
    | zero => exact (hBA t hbf hgb).mono (fun _ h => h) (le_max_right _ _)
    | succ j => exact (hB t j hbf hgb).mono (fun _ h => h) (le_max_left _ _)
  refine ⟨⟨AtMost.none (fun j hj => listExpr_noInst F.hyp hg trivial j hj) _, ?_, hEl, ?_⟩,
    ?_, fun _ _ _ => le_rfl, fun rec hR a ha => ?_, fun rec hR ρ hρ b' hb' => ?_⟩
  · by_cases hch : w.Changes ⟨Φ, l⟩
    · -- one element, at the unknown element
      have hgb : ∀ j, j ∈ ElemInst w ⟨Φ, .map l b⟩ →
          GoodP w A ⟨Φ.extend (.map l b) (.pending l Φ) 0, b⟩ ∧
            j ∈ InstS w ⟨Φ.extend (.map l b) (.pending l Φ) 0, b⟩ ∧
            BodyFrame w Φ l (.pending l Φ) 0 := by
        intro j hj
        obtain ⟨t, ht, hf⟩ := hj
        rcases map_elem F hg ht with ⟨t', pos, hbf, rfl⟩ | hS
        · rcases hbf with ⟨rfl, rfl, hm⟩ | ⟨j', v, ts, -, hc, -⟩
          · have hgt := elemR F.hyp ht hg
            cases hgt with
            | pending hgb' _ =>
              exact ⟨hgb', by rw [← tInst_pending]; exact hf, Or.inl ⟨rfl, rfl, hm⟩⟩
          · exact absurd hch hc
        · exact absurd hf (supScalar_tInst hS j)
      by_cases hex : ∃ j, j ∈ ElemInst w ⟨Φ, .map l b⟩
      · obtain ⟨j₀, hj₀⟩ := hex
        obtain ⟨hgb₀, -, hbf₀⟩ := hgb j₀ hj₀
        exact (hBA _ hbf₀ hgb₀).mono (fun j hj => (hgb j hj).2.1) (le_max_right _ _)
      · exact AtMost.none (fun j hj => hex ⟨j, hj⟩) _
    · have hPl : ∀ σ ∈ ElemPl w ⟨Φ, .map l b⟩, AtMost (InstS w σ) B.v := by
        intro σ hσ
        rcases map_elem F hg hσ with ⟨t', pos, hbf, h1⟩ | ⟨x, h1, -⟩
        · obtain ⟨Ψ, e⟩ := σ
          simp only [Thunk.pending.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          have hgt := elemR F.hyp hσ hg
          cases hgt with
          | pending hgb _ =>
            rcases hbf with ⟨-, -, hm⟩ | ⟨j, v, ts, rfl, hc, hl, hv, hj⟩
            · exact absurd ((F.fix _ hgl).mpr hm) hch
            · exact hB t' j (Or.inr ⟨j, v, ts, rfl, hc, hl, hv, hj⟩) hgb
        · cases h1
      refine (AtMost.biUnion hEl hPl).mono (fun j hj => ?_) (le_max_left _ _)
      obtain ⟨t, ht, hf⟩ := hj
      rcases map_elem F hg ht with ⟨t', pos, hbf, rfl⟩ | hS
      · exact ⟨⟨_, _⟩, ht, by rw [← tInst_pending]; exact hf⟩
      · exact absurd hf (supScalar_tInst hS j)
  · intro t ht
    rcases map_elem F hg ht with ⟨t', pos, hbf, rfl⟩ | hS
    · rw [tInst_pending]
      have hgt := elemR F.hyp ht hg
      cases hgt with
      | pending hgb _ => exact hBoth t' pos hbf hgb
    · exact AtMost.none (fun j hj => supScalar_tInst hS j hj) _
  · intro ts out
    obtain ⟨M,rs,step,valid⟩ := list_run out rfl (by simp) (by simp)
    have bound (len : ts.length ≤ n) (each : ∀ t ∈ ts, pendingVisits w t ≤ B.v) :
        (ts.map (pendingVisits w)).sum ≤ max ((n + 1) * B.v) BA.v := by
      apply le_max_of_le_left
      refine le_trans (b := (ts.map fun _ => B.v).sum) (List.sum_le_sum each) ?_
      simpa using Nat.mul_le_mul_right B.v (show ts.length ≤ n+1 by omega)
    cases step with
    | keys _ _ _ _ h => exact (no_keyed_list h).elim
    | step hs _ hc =>
      cases hs with
      | mapNone _ hn => exact absurd rfl (hn _)
      | map hl hvl =>
        have ho := valid _ List.mem_cons_self _ hl
        apply bound (by rw [List.length_mapIdx]; exact hlen _ _ ho hvl)
        intro t ht
        have good := elemR F.hyp (.list out rfl ht) hg
        obtain ⟨j,hj,rfl⟩ := List.mem_mapIdx.mp ht
        cases good with
        | pending gb _ =>
          exact (hB _ j (Or.inr ⟨j,_,_,rfl,hc _ _ rfl,ho,hvl,List.getElem?_eq_getElem hj⟩) gb).ncard
  · exact fams_self hR ha fun ρ => famStep_none (Φ := Φ) (e := .map l b) (fun _ h => h) rfl
      (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) ρ
  · rcases map_elem F hg hρ with ⟨t', pos, hbf, h1⟩ | ⟨x, h1, -⟩
    · have hgt := elemR F.hyp hρ hg
      obtain ⟨Ψ, e⟩ := ρ
      simp only [Thunk.pending.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases hgt with
      | pending hgb _ =>
        cases pos with
        | zero =>
          exact ((hBAc t' hbf hgb).fa rec hR b' hb').mono (fun _ h => h) (le_max_right _ _)
        | succ j =>
          exact ((hBc t' j hbf hgb).fa rec hR b' hb').mono (fun _ h => h) (le_max_left _ _)
    · cases h1

/-- **`map`**, abstractly: no instance; at most `n + 1` elements, each of at most `B.v` instances. -/
theorem cntOK_map (F : FamWorld w A L) {Φ : Frame} {l b : Expr} (hg : GoodP w A ⟨Φ, .map l b⟩)
    {B : Cnt} {n : Nat}
    (hlen : ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts → ts.length ≤ n)
    (hB : ∀ t pos, BodyFrame w Φ l t pos → GoodP w A ⟨Φ.extend (.map l b) t pos, b⟩ →
      CntOK w ⟨Φ.extend (.map l b) t pos, b⟩ B) :
    CntOK w ⟨Φ, .map l b⟩ ⟨1, max ((n + 1) * B.v) B.v, n + 1, 1, max B.v B.v, max B.fa B.fa⟩ :=
  cntOK_map2 F hg hlen (fun t j => hB t (j + 1)) (fun t => hB t 0)

end Lemma.Link.RoomCount.CntS
