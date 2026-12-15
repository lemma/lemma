module
public import Specification.Link.ReasonsLengths
public import Proofs.Reasons.LengthsWalk

/-! The paths where the lengths fail are paths of the evidence, and the paths of the evidence are as
many as its nodes. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

open Classical

/-- The path is a path of the evidence: each index is a part. -/
def AnnPath : Ann → List Nat → Prop
  | _, [] => True
  | x, i :: ns => ∃ y, x.parts[i]? = some y ∧ AnnPath y ns

theorem walk_annPath (ns : List Nat) :
    ∀ (c0 : Nat × Bool × List Nat) (n0 : Expr × Ann) (c : Nat × Bool × List Nat) (n : Expr × Ann),
      Walk Expr.LongStep ns c0 n0 c n → AnnPath n0.2 ns := by
  induction ns with
  | nil => intros; trivial
  | cons i ns ih =>
    intro c0 n0 c n h
    obtain ⟨c1, n1, hs, hw⟩ := h
    exact ⟨n1.2, hs.2.1, ih c1 n1 c n hw⟩

theorem failsAt_annPath (P : Program) (A : Annotations) (N d : Nat) (e : Expr) (x : Ann)
    (ns : List Nat) (h : Long.FailsAt P A N d e x ns) : AnnPath x ns := by
  obtain ⟨-, c, n, hw, -⟩ := h
  exact walk_annPath ns _ _ c n hw

/-- The tails of the paths that begin with `i`. -/
def tailsOf (L : List (List Nat)) (i : Nat) : List (List Nat) :=
  L.filterMap fun ns => match ns with
    | j :: t => if j = i then some t else none
    | [] => none

theorem length_split (m : Nat) (L : List (List Nat))
    (h : ∀ ns ∈ L, ns = [] ∨ ∃ j t, ns = j :: t ∧ j < m) :
    L.length = (L.filter (·.isEmpty)).length +
      ∑ i ∈ Finset.range m, (tailsOf L i).length := by
  induction L with
  | nil => simp [tailsOf]
  | cons a L ih =>
    have ih' := ih (fun ns hn => h ns (List.mem_cons_of_mem _ hn))
    rcases h a List.mem_cons_self with rfl | ⟨j, t, rfl, hj⟩
    · simp only [tailsOf, List.filterMap_cons] at ih' ⊢
      simp only [List.filter_cons, List.isEmpty_nil, ite_true, List.length_cons]
      omega
    · have hs : ∀ i, (tailsOf ((j :: t) :: L) i).length =
          (tailsOf L i).length + if i = j then 1 else 0 := by
        intro i
        by_cases hij : i = j
        · subst hij; simp [tailsOf]
        · simp [tailsOf, hij, Ne.symm hij]
      simp only [hs, Finset.sum_add_distrib, List.filter_cons, List.isEmpty_cons,
        List.length_cons]
      simp only [Finset.sum_ite_eq', Finset.mem_range, hj, ite_true]
      simp
      omega

theorem sum_range_annSize (ps : List Ann) :
    ∑ i ∈ Finset.range ps.length, ((ps[i]?).map annSize).getD 0 = (ps.map annSize).sum := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, ih, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some, List.map_cons, List.sum_cons]
    omega

theorem annPath_card : ∀ (n : Nat) (x : Ann), annSize x ≤ n → ∀ L : List (List Nat), L.Nodup →
    (∀ ns ∈ L, AnnPath x ns) → L.length ≤ annSize x := by
  intro n
  induction n with
  | zero => intro x hx; have := annSize_pos x; omega
  | succ n ih =>
    intro x hx L hnd hL
    have hsp := length_split x.parts.length L (by
      intro ns hn
      cases ns with
      | nil => exact Or.inl rfl
      | cons j t =>
        obtain ⟨y, hy, -⟩ := hL _ hn
        exact Or.inr ⟨j, t, rfl, (List.getElem?_eq_some_iff.mp hy).1⟩)
    have h0 : (L.filter (·.isEmpty)).length ≤ 1 := by
      have hsub : L.filter (·.isEmpty) ⊆ [[]] := by
        intro a ha
        have ha' := List.mem_filter.mp ha
        have : a = [] := List.isEmpty_iff.mp ha'.2
        simp [this]
      exact (List.Nodup.subperm (hnd.filter _) hsub).length_le
    have h1 : ∑ i ∈ Finset.range x.parts.length, (tailsOf L i).length ≤
        ∑ i ∈ Finset.range x.parts.length, ((x.parts[i]?).map annSize).getD 0 := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨y, hy⟩ : ∃ y, x.parts[i]? = some y := ⟨x.parts[i], by simp [hi']⟩
      rw [hy]
      simp only [Option.map_some, Option.getD_some]
      have hym : y ∈ x.parts := List.mem_of_getElem? hy
      have hc := annSize_child hym
      refine ih y (by omega) (tailsOf L i) ?_ ?_
      · unfold tailsOf
        apply List.Nodup.filterMap _ hnd
        intro a b c hc1 hc2
        cases a with
        | nil => simp at hc1
        | cons ja ta =>
          cases b with
          | nil => simp at hc2
          | cons jb tb =>
            simp only [] at hc1 hc2
            split at hc1 <;> split at hc2 <;> simp_all
      · intro ns hns
        unfold tailsOf at hns
        obtain ⟨a, ha, hh⟩ := List.mem_filterMap.mp hns
        cases a with
        | nil => simp at hh
        | cons j t =>
          simp only [] at hh
          split at hh
          · rename_i hji
            cases hh
            obtain ⟨y', hy', hp⟩ := hL _ ha
            rw [hji] at hy'
            rw [hy] at hy'
            cases hy'
            exact hp
          · simp at hh
    rw [sum_range_annSize] at h1
    have := annSize_eq x
    omega

end Lemma.Link
