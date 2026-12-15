module
public import Proofs.Query.RustCloseCompose
public import Proofs.Query.RustWorldGlobalExact

/-! Part C10a of goal 5, run 8: **the root a read is routed by and the root of the node it enters
are of one class** (`loop_class`, `done_route`).

The loop of `canonicalize` of a place of a region below its innermost root `R` swaps, at each step,
a prefix `X` of the current root for its first root of the table `Y`, of one class with `X`
(`oneClass_iff`: the table is keyed by `SameKey`); the current root `X ++ rest` and `Y ++ rest` are
then of one class too (`oneClass_shift`). So the root `R'` the loop ends at is of the class of `R`
(`loop_class`). For a read `ρ` with innermost root `R = ρ.path.take len` (`len > 0`) whose canonical
place `π'` has the innermost root `B` (the root of the node of `π'`): `ρ` is below `R`, `π'` is `ρ`
with `R` swapped for `B`, and `R` is a root of the class of `B` (`done_route`). This is the edge
`(n, path, t)` of `route` (`edgeRoot`), the entry of its node (`edgeWhy`) and a read routed deeper
(`routed`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Link.QueryWorld
  Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits}

/-- **The loop of `canonicalize` of a place of a region below its innermost root `R` ends at a root
of the class of `R`**: the root `R'` of the end, with `Place.path π' = R' ++ rest`. -/
theorem loop_class (E : Env w A L) {T : List Key} (hG : GoodMet w T) {s s' : Nat}
    {π π' : Place} (h : Loop w T s π s' π') :
    HoldF (Region w) π.frame → FixedIn w T s (Place.path π) →
      ∀ {R : Key}, R <+: Place.path π → (∀ n, RootAt (Place.path π) n → n ≤ R.length) →
        R ≠ [] → RootAt (Place.path π) R.length →
        ∀ R', Place.path π' = R' ++ (Place.path π).drop R.length → ∃ dd, OneClass w R R' dd := by
  induction h with
  | @refl s0 π0 =>
    intro hF _ R hR _ _ hlast R' hp
    have hRe : R = (Place.path π0).take R.length := List.prefix_iff_eq_take.mp hR
    have e1 : R ++ (Place.path π0).drop R.length = Place.path π0 := by
      obtain ⟨u, hu⟩ := hR
      rw [← hu]
      simp
    have hRR : R' = R := by
      have h2 : R' ++ (Place.path π0).drop R.length = R ++ (Place.path π0).drop R.length := by
        rw [← hp, e1]
      exact List.append_cancel_right h2
    subst hRR
    obtain ⟨dd, hd⟩ := (region_inst hF.instance').2.1 _ hlast
    rw [← hRe] at hd
    exact ⟨dd, oneClass_refl hd⟩
  | @step s0 n s1 π0 π1 hf hs hin hb _ ih =>
    intro hF hfx R hR hroots hR0 hlast R' hp
    have hch := firstMet_choice E (goodMet_roots hG)
    have hg := first_good hF hf (fixedIn_to hfx)
    have hF1 := region_next E hG hch hg hb hF
    have hfx1 := fixedIn_next hG hf hfx hin
    set X := (Place.path π0).take n with hX
    set Y := firstMet w T X with hY
    have hnR : n ≤ R.length := hroots n hf.1
    have hnp : n ≤ (Place.path π0).length := hf.1.le_length
    have hXl : X.length = n := by rw [hX, List.length_take]; omega
    have hXR : X <+: R := by
      rw [hX, ElemProvP.take_pre hR hnR]
      exact List.take_prefix n R
    by_cases he : Y = X
    · have hn' : next (firstMet w T) X π0 = π0 := next_self he
      rw [hn'] at ih hF1 hfx1
      exact ih hF1 hfx1 hR hroots hR0 hlast R' hp
    · have hn' : next (firstMet w T) X π0 = rP (swapK X Y) π0 := next_swap he
      rw [hn'] at ih hF1 hfx1
      have hYT : Y ∈ T := List.mem_of_find?_eq_some (firstMet_met hin)
      obtain ⟨⟨ddY, hYr⟩, -, -⟩ := hG Y hYT
      have hYl : Y.getLast? = some (.position 0) := isRoot_last hYr
      have hXlast : X.getLast? = some (.position 0) := take_last_zero hf.1
      have hXp : X <+: Place.path π0 := List.take_prefix n _
      set R1 := Y ++ R.drop n with hR1
      have hpath1 : Place.path (rP (swapK X Y) π0) = Y ++ (Place.path π0).drop n := by
        rw [path_rP, swap_one hXp, hXl]
      have hpath0 : X ++ (Place.path π0).drop n = Place.path π0 := by
        rw [hX]; exact List.take_append_drop n _
      have hR1p : R1 <+: Place.path (rP (swapK X Y) π0) := by
        rw [hpath1, drop_of_prefix hR hnR, hR1, ← List.append_assoc]
        exact List.prefix_append _ _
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
      have hY0 : Y ≠ [] := by intro e; rw [e] at hYl; simp at hYl
      have hR10 : R1 ≠ [] := by simp [hR1, hY0]
      have hlast1 : RootAt (Place.path (rP (swapK X Y) π0)) R1.length := by
        rw [hpath1]
        by_cases hRn : R.length = n
        · have hd : R.drop n = [] := List.drop_eq_nil_of_le (by omega)
          rw [hR1, hd, List.append_nil]
          exact (rootAt_of_prefix hYr (List.prefix_append _ _)).1
        · rw [← hpath0] at hlast
          obtain ⟨-, hr⟩ := rootAt_shift (R := Y) hXlast (by omega) hlast
          have e : R.length - X.length + Y.length = R1.length := by rw [hR1, hXl]; simp; omega
          rw [e] at hr
          exact hr
      have hdrop : (Place.path (rP (swapK X Y) π0)).drop R1.length =
          (Place.path π0).drop R.length := by
        have hl1 : R1.length = Y.length + (R.length - n) := by rw [hR1]; simp
        rw [hpath1, hl1, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          List.drop_drop]
        congr 1
        omega
      obtain ⟨dd1, hc1⟩ := ih hF1 hfx1 hR1p hroots1 hR10 hlast1 R' (by rw [hdrop]; exact hp)
      obtain ⟨ddX, hXr⟩ := hg.1
      have hk0 := List.find?_some (firstMet_met hin)
      have hsk : SameKey w X Y := of_decide_eq_true hk0
      have hXY : OneClass w X Y ddX := (oneClass_iff E hXr hYr).mpr hsk
      have hXt : X = R.take n := by
        have := List.prefix_iff_eq_take.mp hXR
        rw [hXl] at this
        exact this
      have hRe : R = X ++ R.drop n := by rw [hXt, List.take_append_drop]
      have hRR1 : ∃ dd, OneClass w R R1 dd := by
        by_cases hRn : R.length = n
        · have hd : R.drop n = [] := List.drop_eq_nil_of_le (by omega)
          have hRX : R = X := by rw [hRe, hd, List.append_nil]
          refine ⟨ddX, ?_⟩
          rw [hR1, hd, List.append_nil, hRX]
          exact hXY
        · obtain ⟨ddR, hRr⟩ : ∃ dd, IsRoot w R dd := by
            obtain ⟨dd, hd⟩ := (region_inst hF.instance').2.1 _ hlast
            rw [← List.prefix_iff_eq_take.mp hR] at hd
            exact ⟨dd, hd⟩
          have hs := oneClass_shift E hXY.symm (rel := R.drop n) (by rw [← hRe]; exact hRr)
          refine ⟨ddR, ?_⟩
          rw [← hRe] at hs
          exact hs.symm
      obtain ⟨dd0, h0⟩ := hRR1
      exact ⟨dd0, oneClass_trans E h0 hc1⟩

/-- **A read routed deeper**: a place `ρ` of a region whose innermost root `R = ρ.path.take len`
(`len > 0`) is not that of its node, and its canonical place `π'` with the innermost root `B` (a
prefix of its path, the root of the node of `π'`): `ρ` is below `R`, `π'` is `ρ` with `R` swapped
for `B`, and `R` is a root of the class of `B`. -/
theorem done_route (E : Env w A L) {T : List Key} (hG : GoodMet w T) {ρ π' : Place}
    (hd : Done w T ρ π') (hF : HoldF (Region w) ρ.frame) {len : Nat}
    (hinn : Innermost (Place.path ρ) len) (hlen : 0 < len) {B : Key}
    (hiB : Innermost (Place.path π') B.length) (hB : B <+: Place.path π') :
    oP (Below ((Place.path ρ).take len) ((Place.path ρ).take len)) ρ ∧
      π' = rP (swapK ((Place.path ρ).take len) B) ρ ∧
      ∃ dd, IsRoot w ((Place.path ρ).take len) dd ∧
        OneClass w ((Place.path ρ).take len) B dd := by
  have hroot : RootAt (Place.path ρ) len := by
    rcases hinn with ⟨h0, -⟩ | ⟨hr, -⟩
    · omega
    · exact hr
  have hmax : ∀ n, RootAt (Place.path ρ) n → n ≤ len := by
    rcases hinn with ⟨h0, -⟩ | ⟨-, hm⟩
    · omega
    · exact hm
  set R := (Place.path ρ).take len with hRd
  have hll : len ≤ (Place.path ρ).length := hroot.le_length
  have hRl : R.length = len := by rw [hRd, List.length_take]; omega
  have hbelow : oP (Below R R) ρ := region_frame hF hroot
  have hRp : R <+: Place.path ρ := List.take_prefix _ _
  have hbR : oP (fun k => R <+: k) ρ := oF_mono (fun _ hk => hk.elim id id) hbelow
  have hroots : ∀ n, RootAt (Place.path ρ) n → n ≤ R.length := by
    rw [hRl]; exact hmax
  have hlast : RootAt (Place.path ρ) R.length := by rw [hRl]; exact hroot
  have hR0 : R ≠ [] := by
    intro e
    rw [e] at hRl
    simp at hRl
    omega
  obtain ⟨s, hl, -⟩ := hd
  obtain ⟨R', h1, h2, h3, h4⟩ := loop_compose hG hl hRp hbR hroots (fun _ => hlast)
  have hiR' : Innermost (Place.path π') R'.length := Or.inr ⟨h4 hR0, h3⟩
  have hlB : B.length = R'.length := innermost_unique hiB hiR'
  have hBR : B = R' := by
    rw [List.prefix_iff_eq_take.mp hB, h2, hlB, List.take_left]
  subst hBR
  obtain ⟨dd, hc⟩ := loop_class E hG hl hF (fixedIn_zero T _) hRp hroots hR0 hlast B h2
  refine ⟨hbelow, ?_, dd, hc.root1, hc⟩
  rw [h1]
  refine oP_congr (fun k hk => ?_) hbR
  rw [swap_one hk]

end Lemma.Link.QueryClose
