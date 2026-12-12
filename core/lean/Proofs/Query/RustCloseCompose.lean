module
public import Proofs.Query.RustCloseInv

/-! Part C10a of goal 5, run 5: **the loop of `canonicalize` of a place below its innermost root
renames only that root.** A place whose keys are all below its innermost root `R` (the check of the
regions, `region_frame`) ends, after the loop, at the place with `R` replaced by a root `R'` on
each key (`loop_compose`): each step swaps a prefix of the current root, so the swaps compose to
one renaming of the prefix `R`. This gives the renaming of `ClosedCore.routed` (the entry of the
node of a read is the read with its innermost root swapped for the root of the node) and the
canonical place of a global read (`RustCloseGlobalDone.lean`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits}

/-- A root on a key ends in the position `0`. -/
theorem take_last_zero {k : Key} {n : Nat} (h : RootAt k n) :
    (k.take n).getLast? = some (.position 0) := by
  obtain ⟨h2, l, -, hp⟩ := h
  have hn : n ≤ k.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hp
    cases hp
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hn, List.getElem?_take]
  simp only [show n - 1 < n by omega, ↓reduceIte]
  exact hp

/-- A root of the world ends in the position `0`. -/
theorem isRoot_last {R : Key} {dd : Nat} (h : IsRoot w R dd) : R.getLast? = some (.position 0) := by
  obtain ⟨Φ, l, -, -, rfl, -⟩ := h
  simp

theorem drop_of_prefix {R k : Key} (h : R <+: k) {n : Nat} (hn : n ≤ R.length) :
    k.drop n = R.drop n ++ k.drop R.length := by
  obtain ⟨u, rfl⟩ := h
  rw [List.drop_append_of_le_length hn, List.drop_left]

/-- **The loop of `canonicalize` of a place below its innermost root `R` (or with no root) renames
only `R`**: it ends at the place with `R` replaced by a root `R'` on each key, and `R'` is the
innermost root of the end. -/
theorem loop_compose {T : List Key} (hG : GoodMet w T) {s s' : Nat} {π π' : Place}
    (h : Loop w T s π s' π') :
    ∀ {R : Key}, R <+: Place.path π → oP (fun k => R <+: k) π →
      (∀ n, RootAt (Place.path π) n → n ≤ R.length) →
      (R ≠ [] → RootAt (Place.path π) R.length) →
      ∃ R', π' = rP (fun k => R' ++ k.drop R.length) π ∧
        Place.path π' = R' ++ (Place.path π).drop R.length ∧
        (∀ n, RootAt (Place.path π') n → n ≤ R'.length) ∧
        (R ≠ [] → RootAt (Place.path π') R'.length) := by
  induction h with
  | @refl s0 π0 =>
    intro R hR hb hroots hlast
    refine ⟨R, ?_, ?_, hroots, hlast⟩
    · conv_lhs => rw [← rP_id π0]
      refine oP_congr (fun k hk => ?_) hb
      obtain ⟨u, rfl⟩ := hk
      simp
    · obtain ⟨u, hu⟩ := hR
      rw [← hu]
      simp
  | @step s0 n s1 π0 π1 hf _ hin _ _ ih =>
    intro R hR hb hroots hlast
    set X := (Place.path π0).take n with hX
    set Y := firstMet w T X with hY
    have hnR : n ≤ R.length := hroots n hf.1
    have hn2 : 2 ≤ n := hf.1.1
    have hnp : n ≤ (Place.path π0).length := hf.1.le_length
    have hXl : X.length = n := by rw [hX, List.length_take]; omega
    have hXR : X <+: R := by
      rw [hX, ElemProvP.take_pre hR hnR]
      exact List.take_prefix n R
    by_cases he : Y = X
    · have hn' : next (firstMet w T) X π0 = π0 := next_self he
      rw [hn'] at ih
      exact ih hR hb hroots hlast
    · have hn' : next (firstMet w T) X π0 = rP (swapK X Y) π0 := next_swap he
      rw [hn'] at ih
      have hYT : Y ∈ T := List.mem_of_find?_eq_some (firstMet_met hin)
      obtain ⟨⟨dd, hYr⟩, -, -⟩ := hG Y hYT
      have hYl : Y.getLast? = some (.position 0) := isRoot_last hYr
      have hXlast : X.getLast? = some (.position 0) := take_last_zero hf.1
      have hXp : X <+: Place.path π0 := List.take_prefix n _
      set R1 := Y ++ R.drop n with hR1
      have hpath1 : Place.path (rP (swapK X Y) π0) = Y ++ (Place.path π0).drop n := by
        rw [path_rP, swap_one hXp, hXl]
      have hsw : ∀ k, R <+: k → swapK X Y k = R1 ++ k.drop R.length := by
        intro k hk
        rw [swap_one (hXR.trans hk), hXl, drop_of_prefix hk hnR, hR1, List.append_assoc]
      have hpath0 : X ++ (Place.path π0).drop n = Place.path π0 := by
        rw [hX]; exact List.take_append_drop n _
      have hR1p : R1 <+: Place.path (rP (swapK X Y) π0) := by
        rw [hpath1, drop_of_prefix hR hnR, hR1, ← List.append_assoc]
        exact List.prefix_append _ _
      have hb1 : oP (fun k => R1 <+: k) (rP (swapK X Y) π0) :=
        oP_rP (fun k hk => by rw [hsw k hk]; exact List.prefix_append _ _) hb
      have hroots1 : ∀ m, RootAt (Place.path (rP (swapK X Y) π0)) m → m ≤ R1.length := by
        intro m hm
        rw [hpath1] at hm
        have hR1l : R1.length = Y.length + (R.length - n) := by rw [hR1]; simp
        by_cases hmY : m ≤ Y.length
        · omega
        · obtain ⟨-, hm'⟩ := rootAt_shift (R := X) hYl (by omega) hm
          rw [hpath0] at hm'
          have := hroots _ hm'
          omega
      have hlast1 : R1 ≠ [] → RootAt (Place.path (rP (swapK X Y) π0)) R1.length := by
        intro _
        rw [hpath1]
        by_cases hRn : R.length = n
        · have hd : R.drop n = [] := List.drop_eq_nil_of_le (by omega)
          rw [hR1, hd, List.append_nil]
          exact (rootAt_of_prefix hYr (List.prefix_append _ _)).1
        · have hRr : RootAt (Place.path π0) R.length :=
            hlast (fun e => by rw [e] at hnR; simp at hnR; omega)
          rw [← hpath0] at hRr
          obtain ⟨-, hr⟩ := rootAt_shift (R := Y) hXlast (by omega) hRr
          have e : R.length - X.length + Y.length = R1.length := by rw [hR1, hXl]; simp; omega
          rw [e] at hr
          exact hr
      have hY0 : Y ≠ [] := by intro e; rw [e] at hYl; simp at hYl
      obtain ⟨R', h1, h2, h3, h4⟩ := ih hR1p hb1 hroots1 hlast1
      refine ⟨R', ?_, ?_, h3, fun _ => h4 (by simp [hR1, hY0])⟩
      · rw [h1, rP_comp]
        refine oP_congr (fun k hk => ?_) hb
        rw [hsw k hk, List.drop_left]
      · rw [h2, hpath1, drop_of_prefix hR hnR, hR1, ← List.append_assoc, List.drop_left]

end Lemma.Link.QueryClose
