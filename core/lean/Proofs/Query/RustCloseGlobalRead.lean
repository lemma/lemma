module
public import Proofs.Query.RustCloseMet
public import Proofs.Query.RustWorldGlobalFirst
public import Proofs.Query.RustWorldGlobalReads

/-! Part C10a of goal 5, run 6: **the places of a `Globals` read by a visited `given`.**

A place `σ` of the `Globals` of an open `given` `π` (ids `P`, edges `Es`, after `global_reads`) with
its innermost root `R` spelled as `C` stands for the global read `τ = rP (swapK R C) σ` of `π`
(`GlobalsHold`, `openRead_iff_global`). Then:
- `global_hx`: `canonicalize` of `τ` ends at `σ` (`Done w T τ σ`; `global_done` with
  `EdgesFirst` from `global_reads_spec`, and `τ` below `C` from the check of the regions, which a
  read keeps);
- `globals_asked`: `σ` is asked for (`Asked.global`), and is the canonical place of the global read
  `τ`, which is asked for (`read_asked`), at every table after the call;
- `follows_global`: the closure follows `τ` exactly when it follows `σ` (`mayBePresent_iff`, the
  swap of two roots of one class). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Link.QueryWorld
  Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits}

/-- The innermost root of a key is empty when its prefix of that length is. -/
theorem innermost_nil {k : Key} {n : Nat} (hinn : Innermost k n) (hR : k.take n = []) :
    ∀ m, ¬ RootAt k m := by
  intro m hm
  rcases hinn with ⟨-, h0⟩ | ⟨hr, hmax⟩
  · exact h0 m hm
  · rcases List.take_eq_nil_iff.mp hR with h | h
    · subst h
      have := hmax m hm
      have := hm.1
      omega
    · rw [h] at hm
      exact no_root_nil hm

/-- **The canonical place of a global read is its place of the `Globals`**, with `τ` below `C` from
the check of the regions. -/
theorem global_hx (E : Demand.Env w A L) {T : List Key} {Es : List (Key × Key × Key)}
    (hEW : EdgesWf w Es) (hEF : EdgesFirst w T Es) {x : Place} {n : Nat} {C : Key}
    (hinn : Innermost (Place.path x) n) (hsp : Spells Es ((Place.path x).take n) C)
    (hF : HoldF (Region w) (rP (swapK ((Place.path x).take n) C) x).frame) :
    Done w T (rP (swapK ((Place.path x).take n) C) x) x := by
  rcases spells_class E hEW.1 hsp with ⟨hR, rfl⟩ | ⟨dd, hoc⟩
  · rw [hR]
    have e : swapK ([] : Key) [] = fun k => k := funext swapK_nil
    rw [e, rP_id]
    exact ⟨0, .refl, fun m hm => absurd hm (innermost_nil hinn hR m)⟩
  · apply global_done E hEW hEF hinn hsp
    have hRp : (Place.path x).take n <+: Place.path x := List.take_prefix n _
    have hCp : C <+: Place.path (rP (swapK ((Place.path x).take n) C) x) := by
      rw [path_rP, swap_one hRp]
      exact List.prefix_append _ _
    obtain ⟨hroot, htake⟩ := rootAt_of_prefix hoc.root1 hCp
    have hb := region_frame hF hroot
    rw [htake] at hb
    exact oF_mono (fun k (hk : Below C C k) => hk.elim id id) hb

/-- **A read keeps the check of the regions** (the global read of a good place of a region). -/
theorem region_openRead (E : Demand.Env w A L) {π τ : Place} (hg : GoodP w A π)
    (hF : HoldF (Region w) π.frame) (hq : OpenRead w π τ) : HoldF (Region w) τ.frame :=
  hold_mayRead (worldCheck_region E) E.ranked (openRead_mayRead hq) hg hF

/-- **The places of the `Globals` of an open `given` are asked for**: the visited `given` `π` is the
canonical place of a place asked for, each place `σ` of the `Globals` is the canonical place of a
global read of `π` (`global_hx`), so `Asked.global`, at every table after the call. -/
theorem globals_asked (E : Demand.Env w A L) {T3 T' : List Key} {π₀ ρ π : Place}
    (hρ : Asked w T3 π₀ ρ) (hd : Done w T3 ρ π) (hgP : GoodP w A π)
    (hF : HoldF (Region w) π.frame) (hog : OpenGiven w π) {Φ : Frame} {l : Nat}
    {fb : Option Expr} (hπ : π = ⟨Φ, .given l fb⟩) (hT : T3 <+: T') {ps' : List Place}
    {P : List Nat} {Es : List (Key × Key × Key)} (hEW : EdgesWf w Es)
    (hPW : PlacesWf w ps' T' P Es) (hEF : EdgesFirstMet w T' Es)
    (hiff : ∀ τ, GlobalRead w Φ.instance.definition l τ ↔ GlobalsHold ps' P Es τ) :
    ∀ x ∈ P, ∀ σ, ps'[x]? = some σ → ∀ T'', T' <+: T'' → Asked w T'' π₀ σ ∧
      ∃ τ, Asked w T'' π₀ τ ∧ Done w T'' τ σ := by
  intro x hx σ hσ T'' hT''
  obtain ⟨σ', n, C, hσ', -, hinn, hsp⟩ := hPW x hx
  rw [hσ] at hσ'
  cases hσ'
  have hq : OpenRead w π (rP (swapK ((Place.path σ).take n) C) σ) := by
    subst hπ
    exact (openRead_iff_global w Φ l fb _).mpr
      ⟨hog, (hiff _).mpr ⟨x, hx, σ, n, C, hσ, hinn, hsp, rfl⟩⟩
  have hx' := global_hx E hEW (edgesFirst_of_met (edgesFirstMet_mono hT'' hEF)) hinn hsp
    (region_openRead E hgP hF hq)
  have hp := hT.trans hT''
  exact ⟨.global (asked_prefix hp hρ) (done_prefix hp hd) hq hx',
    _, read_asked (asked_prefix hp hρ) (done_prefix hp hd) (openRead_mayRead hq), hx'⟩

/-- **The closure follows a global read exactly when it follows its place of the `Globals`**: the
read is the place with its innermost root `R` swapped for a root `C` of its class, and the place
holds only keys below `R`. -/
theorem follows_global (E : Demand.Env w A L) {Es : List (Key × Key × Key)} (hEW : EdgesWf w Es)
    {σ : Place} {n : Nat} {C : Key} (hinn : Innermost (Place.path σ) n)
    (hsp : Spells Es ((Place.path σ).take n) C) (hF : HoldF (Region w) σ.frame)
    (kind : ClosureKind) :
    Follows w kind σ ↔ Follows w kind (rP (swapK ((Place.path σ).take n) C) σ) := by
  rcases spells_class E hEW.1 hsp with ⟨hR, rfl⟩ | ⟨dd, hoc⟩
  · rw [hR]
    have e : swapK ([] : Key) [] = fun k => k := funext swapK_nil
    rw [e, rP_id]
  · cases kind with
    | reaches => exact Iff.rfl
    | pending =>
      have hr : RootAt (Place.path σ) n := by
        rcases hinn with ⟨rfl, -⟩ | ⟨hr, -⟩
        · simp only [List.take_zero] at hoc
          exact (no_root_nil (rootAt_of_prefix hoc.root2 List.nil_prefix).1).elim
        · exact hr
      have hb := region_frame hF hr
      exact mayBePresent_iff (E.wlaws hoc.symm)
        (oF_mono (fun k (hk : Below _ _ k) => hk.elim Or.inl Or.inl) hb)

end Lemma.Link.QueryClose
