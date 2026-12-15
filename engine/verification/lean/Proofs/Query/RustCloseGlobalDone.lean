module
public import Proofs.Query.RustCloseCompose
public import Proofs.Query.RustWorldGlobalExact
public import Proofs.Query.RustWorldGlobalComplete

/-! Part C10a of goal 5, run 5: **the canonical place of a global read is the place of its
`Globals`** (`Done w T τ x`, the premise `hx` of `Asked.global`).

A place `x` of a `Globals` is at the first root `R` of its class (its innermost root); a global read
is `τ = rP (swapK R C) x` for a root `C` that the edges spell for `R`
(`C = rel₁ ++ ... ++ relₖ` along edges `([], rel₁, F₁), ..., (Fₖ₋₁, relₖ, R)`). The loop of
`canonicalize` of `τ` meets the roots of `C` in order: at the state `Fᵢ₋₁ ++ relᵢ ++ ...` the first
root after `Fᵢ₋₁` is `Fᵢ₋₁ ++ relᵢ`, of the class of `Fᵢ`, and `Fᵢ` is the first root of the
table with its key, so it is swapped for `Fᵢ` (`spells_loop`). It ends at `x` (`global_done`).

That needs two facts of the edges of a walk that `EdgesWf` does not state (`EdgesFirst`, a named
premise): the root `F'` an edge goes to is the first root of the table `T` with its key (the Rust:
`canonical_child` takes `rep = class_root(root)`, the first root met of the class), and the path of
an edge has a root only at its end after `F` (`rel = segs[pb..cb]` between the innermost roots of
the parent and the child, which is one part longer). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits}

/-- **The edges of a `Globals` under the roots met `T`** (named premise, for C9d): the root each
edge goes to is the first root of `T` with its key, and the path of an edge has a root after its
start only at its end. -/
def EdgesFirst (w : World) (T : List Key) (Es : List (Key × Key × Key)) : Prop :=
  ∀ F rel F', (F, rel, F') ∈ Es →
    T.find? (fun y => decide (SameKey w F' y)) = some F' ∧
    ∀ m, RootAt (F ++ rel) m → F.length < m → m = (F ++ rel).length

/-- **The loop of `canonicalize` along the roots that the edges spell**: from a place whose keys are
all below a root `C` that the edges spell for `F`, the loop runs from `0` to `|F|`, at the place
with `C` replaced by `F`. -/
theorem spells_loop (E : Env w A L) {T : List Key} {Es : List (Key × Key × Key)}
    (hEW : EdgesWf w Es) (hEF : EdgesFirst w T Es) {F C : Key} (hs : Spells Es F C) :
    ∀ π : Place, oP (fun k => C <+: k) π →
      Loop w T 0 π F.length (rP (fun k => F ++ k.drop C.length) π) := by
  induction hs with
  | nil =>
    intro π _
    have e : rP (fun k => ([] : Key) ++ k.drop ([] : Key).length) π = π := by
      simpa using rP_id π
    rw [e]
    exact .refl
  | @edge F0 rel F' C0 _ he ih =>
    intro π hb
    have hb0 : oP (fun k => C0 <+: k) π :=
      oF_mono (fun k (hk : C0 ++ rel <+: k) => (List.prefix_append C0 rel).trans hk) hb
    have h1 := ih π hb0
    obtain ⟨hF0, dd, hoc⟩ := hEW.1 F0 rel F' he
    have hrel : rel ≠ [] := hEW.2 _ he
    obtain ⟨hfind, hnoroot⟩ := hEF F0 rel F' he
    have e1 : ∀ u : Key, ((C0 ++ rel) ++ u).drop C0.length = rel ++ u := fun u => by
      rw [List.append_assoc, List.drop_left]
    have e2 : ∀ u : Key, ((C0 ++ rel) ++ u).drop (C0 ++ rel).length = u := fun u => List.drop_left
    -- the keys of the place after the first part of the loop are below `F0 ++ rel`
    have hmap : ∀ k, C0 ++ rel <+: k → F0 ++ rel <+: F0 ++ k.drop C0.length := by
      intro k hk
      obtain ⟨u, rfl⟩ := hk
      rw [e1, ← List.append_assoc]
      exact List.prefix_append _ _
    have hb1 : oP (fun k => F0 ++ rel <+: k) (rP (fun k => F0 ++ k.drop C0.length) π) :=
      oP_rP hmap hb
    have hp1 := oP_path hb1
    have hXr : IsRoot w (F0 ++ rel) dd := hoc.root1
    obtain ⟨hrX, htX⟩ := rootAt_of_prefix hXr hp1
    have hrl : 0 < rel.length := List.length_pos_iff.mpr hrel
    have hfr : FirstRoot (Place.path (rP (fun k => F0 ++ k.drop C0.length) π)) F0.length
        (F0 ++ rel).length := by
      refine ⟨hrX, by simp; omega, fun n' hn' hlt => ?_⟩
      by_contra hc
      have hle : n' ≤ (F0 ++ rel).length := by omega
      have hr' : RootAt (F0 ++ rel) n' := (ElemProvP.rootAt_pre hp1 hle).1 hn'
      have := hnoroot n' hr' hlt
      omega
    have hsk : SameKey w (F0 ++ rel) F' := (oneClass_iff E hXr hoc.root2).mp hoc
    have hfirst : firstMet w T (F0 ++ rel) = F' := by
      apply firstMet_find
      rw [sameKey_pred hsk]
      exact hfind
    have hin : InT w T (F0 ++ rel) := ⟨F', List.mem_of_find?_eq_some hfind, hsk⟩
    have hstep : Loop w T F0.length (rP (fun k => F0 ++ k.drop C0.length) π) F'.length
        (next (firstMet w T) (F0 ++ rel) (rP (fun k => F0 ++ k.drop C0.length) π)) := by
      refine .step hfr ?_ ?_ ?_ ?_
      · rw [htX]; exact sited_iff.mpr ⟨dd, isRoot_site E hXr⟩
      · rw [htX]; exact hin
      · intro _
        rw [htX]
        exact oF_mono (fun k (hk : F0 ++ rel <+: k) => (Or.inl hk : Below (F0 ++ rel) (F0 ++ rel) k)) hb1
      · rw [htX, hfirst]
        exact .refl
    have hend : next (firstMet w T) (F0 ++ rel) (rP (fun k => F0 ++ k.drop C0.length) π) =
        rP (fun k => F' ++ k.drop (C0 ++ rel).length) π := by
      by_cases hee : firstMet w T (F0 ++ rel) = F0 ++ rel
      · rw [next_self hee]
        rw [hfirst] at hee
        refine oP_congr (fun k hk => ?_) hb
        obtain ⟨u, rfl⟩ := hk
        rw [e1, e2, hee, List.append_assoc]
      · rw [next_swap hee, rP_comp, hfirst]
        refine oP_congr (fun k hk => ?_) hb
        obtain ⟨u, rfl⟩ := hk
        rw [e1, e2, ← List.append_assoc, swap_one (List.prefix_append _ _), List.drop_left]
    rw [← hend]
    exact ElemProvP.loop_trans h1 hstep

/-- **The canonical place of a global read is the place of its `Globals`**: a place `x` whose roots
are the first of the table with their keys, with its innermost root `R` (length `n`) spelled as `C`
by the edges, and its global read `τ = rP (swapK R C) x` below `C`: `canonicalize` of `τ` ends at
`x`. -/
theorem global_done (E : Env w A L) {T : List Key} {Es : List (Key × Key × Key)}
    (hEW : EdgesWf w Es) (hEF : EdgesFirst w T Es) {x : Place} {n : Nat} {C : Key}
    (hinn : Innermost (Place.path x) n) (hsp : Spells Es ((Place.path x).take n) C)
    (hτ : oP (fun k => C <+: k) (rP (swapK ((Place.path x).take n) C) x)) :
    Done w T (rP (swapK ((Place.path x).take n) C) x) x := by
  set R := (Place.path x).take n with hR
  have hnl : n ≤ (Place.path x).length := by
    rcases hinn with ⟨h0, -⟩ | ⟨hr, -⟩
    · omega
    · exact hr.le_length
  have hRl : R.length = n := by rw [hR, List.length_take]; omega
  have hRp : R <+: Place.path x := List.take_prefix n _
  -- the keys of `x` are below `R`
  have hinc : QueryCanon.Incomparable R C := by
    rcases spells_class E hEW.1 hsp with ⟨h1, h2⟩ | ⟨dd, hc⟩
    · exact Or.inl (h1.trans h2.symm)
    · rcases incomparable hc with he | ⟨h1, h2⟩
      · exact Or.inl he.symm
      · exact Or.inr ⟨h2, h1⟩
  have hxR : oP (fun k => R <+: k) x := by
    have h := oP_rP (K := fun k => C <+: k) (K' := fun k => R <+: k) (fk := swapK R C)
      (fun k hk => ?_) hτ
    · rwa [rP_comp, show (fun k => swapK R C (swapK R C k)) = fun k => k from
        funext (swapK_invol hinc), rP_id] at h
    · by_cases hRk : R <+: k
      · rw [swap_one hRk]
        rcases hinc with he | ⟨h1, h2⟩
        · rw [he]; exact List.prefix_append _ _
        · exfalso
          rcases prefix_cases hRk hk with h | h
          · exact h1 h
          · exact h2 h
      · rw [swap_two hRk hk]
        exact List.prefix_append _ _
  have hl := spells_loop E hEW hEF hsp _ hτ
  have hend : rP (fun k => R ++ k.drop C.length) (rP (swapK R C) x) = x := by
    rw [rP_comp]
    conv_rhs => rw [← rP_id x]
    refine oP_congr (fun k hk => ?_) hxR
    rw [swap_one hk, List.drop_left]
    exact List.prefix_iff_eq_append.mp hk
  rw [hend] at hl
  refine ⟨R.length, hl, fun m hm => ?_⟩
  rw [hRl]
  rcases hinn with ⟨-, h0⟩ | ⟨-, hmax⟩
  · exact absurd hm (h0 m)
  · exact hmax m hm

end Lemma.Link.QueryClose
