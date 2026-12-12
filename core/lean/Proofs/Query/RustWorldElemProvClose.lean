module
public import Proofs.Query.RustWorldElemProvLoop
public import Proofs.QueryRenameRead
public import Proofs.QueryOutcomeChainClosure

/-! Part EV of goal 5, run 1: **the canonical place of a read is computed when that of the reader
is** (toward `ElemProv`).

Fix a table `T` and the places asked for `Ask`, closed under what the canonical place of a place
asked for demands. A place is computed (`Comp`) when it is the canonical place of a place asked for;
`SP x`: when canonicalizing `x` ends, it ends at a computed place.

The reads that the swaps of the loop rename (`RRead`): a read of a rule that is not `openReads`
(`OwnRead`), or a read that is no global read (`¬ OpenRead`). A swap of a root for one of its class
keeps them (`rread_swap`: `Ren.aStep_ren'`, `Ren.mayRead_ren`, `Ren.openRead_iff`), and the read is
below every root on the path of the reader (`rread_id`, the swap of a root with itself,
`OutcomeChain.wlaws_self`).

**`close_read`**: `SP` goes from a place of a region to what it reads (`RRead`). Canonicalizing the
read meets the roots of the reader first, in the same order (the read is below each of them), so the
loop of the reader runs alongside (`close_loop`, by induction on the loop of the read): it ends at a
computed place `x'`, which reads the read renamed `y'` (asked for), and the loop of the read passes
`y'` with its roots up to the state fixed, so `y'` ends where the read ends. -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

namespace ElemProvP

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Computed places -/

/-- A computed place: the canonical place of a place asked for. -/
def Comp (w : World) (T : List Key) (Ask : Place → Prop) (c : Place) : Prop :=
  ∃ a, Ask a ∧ Done w T a c

/-- Canonicalizing the place, when it ends, ends at a computed place. -/
def SP (w : World) (T : List Key) (Ask : Place → Prop) (x : Place) : Prop :=
  ∀ c, Done w T x c → Comp w T Ask c

/-! ## Reads that the swaps rename -/

/-- A read of a rule that is not `openReads`. -/
def OwnRead (w : World) (x y : Place) : Prop :=
  ∃ M rs o, AStepOwn w M x rs o ∧ (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') ∧ y ∈ rs

/-- A read that the swaps rename: of a rule that is not `openReads`, or no global read. -/
def RRead (w : World) (x y : Place) : Prop :=
  OwnRead w x y ∨ (MayRead' w x y ∧ ¬ OpenRead w x y)

theorem rread_mayRead {x y : Place} (h : RRead w x y) : MayRead' w x y := by
  rcases h with ⟨M, rs, o, hA, hr, hy⟩ | ⟨h, -⟩
  · exact .step (aStepOwn_aStep hA) hr hy
  · exact h

theorem ownRead_ren {fk : Key → Key} {K : Key → Prop} (hW : WLaws w fk K) {x y : Place}
    (h : OwnRead w x y) (hx : oP K x) : oP K y ∧ OwnRead w (rP fk x) (rP fk y) := by
  obtain ⟨M, rs, o, hA, hr, hy⟩ := h
  obtain ⟨-, M', rs', -, hr', -, hown⟩ := aStep_ren' hW (aStepOwn_aStep hA) hx hr
    (fun r hr0 hp o' hm => mayOut_ren hW (hr r hr0 o' hm) hp)
  obtain ⟨hA', hall⟩ := hown hA
  obtain ⟨hpy, hmem⟩ := hall y hy
  exact ⟨hpy, M', rs', _, hA', hr', hmem⟩

/-- A read that the swaps rename is in every region of the reader. -/
theorem rread_K {fk : Key → Key} {K : Key → Prop} (hW : WLaws w fk K) {x y : Place}
    (h : RRead w x y) (hx : oP K x) : oP K y := by
  rcases h with h | ⟨h, hn⟩
  · exact (ownRead_ren hW h hx).1
  · rcases mayRead_ren hW h hx with ⟨hp, -⟩ | ⟨hop, -⟩
    · exact hp
    · exact absurd hop hn

theorem isRoot_shape {R : Key} {dd : Nat} (h : IsRoot w R dd) :
    ∃ q l, R = q ++ [.label l, .position 0] := by
  obtain ⟨Φ, l, -, -, rfl, -⟩ := h
  exact ⟨Φ.instance.path, l, by simp [Frame.keyOf]⟩

/-- **A read that the swaps rename is below every root below which the reader is.** -/
theorem rread_id (E : Demand.Env w A L) {x y : Place} (h : RRead w x y) {R : Key} {dd : Nat}
    (hR : IsRoot w R dd) (hx : oP (Below R R) x) : oP (Below R R) y :=
  rread_K (OutcomeChain.wlaws_self E.hyp.setup.intake (isRoot_shape hR)) h hx

/-- **The swap of a root for one of its class keeps a read that the swaps rename.** -/
theorem rread_swap (E : Demand.Env w A L) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    {R R' : Key} {dd : Nat} (hc : OneClass w R R' dd) {x y : Place} (h : RRead w x y)
    (hx : oP (Below R R') x) : RRead w (rP (swapK R R') x) (rP (swapK R R') y) := by
  have hW := E.wlaws hc
  rcases h with h | ⟨h, hn⟩
  · exact Or.inl (ownRead_ren hW h hx).2
  · rcases mayRead_ren hW h hx with ⟨-, h'⟩ | ⟨hop, -⟩
    · exact Or.inr ⟨h', fun hop => hn ((openRead_iff E.hyp hW hc hO hx y).2 hop)⟩
    · exact absurd hop hn

/-! ## Keys below a root -/

theorem oP_path {K : Key → Prop} {π : Place} (h : oP K π) : K (Place.path π) :=
  oI_path K (oF_instance K h)

theorem fixedIn_pre' {T : List Key} {s : Nat} {p k : Key} (hfx : FixedIn w T s p)
    (hs : s ≤ p.length) (hk : p.take s <+: k) : FixedIn w T s k := by
  have hlen : (p.take s).length = s := by simp only [List.length_take]; omega
  intro m hm hle
  have hm' : m ≤ (p.take s).length := by omega
  have hR := (rootAt_pre hk hm').1 hm
  have hp := (rootAt_pre (List.take_prefix s p) hm').2 hR
  rw [take_pre hk hm', ← take_pre (List.take_prefix s p) hm']
  exact hfx m hp hle

/-! ## The loop of the reader alongside the loop of the read -/

variable {T : List Key} {Ask : Place → Prop}

/-- The end: the reader has no root after the state, so it ends there, at a computed place that
reads the read, asked for; the read ends where its loop from the state ends. -/
theorem close_end (E : Demand.Env w A L) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T))
    (hD : ∀ a c σ, Ask a → Done w T a c → Demands w c σ → Ask σ) {x x' y cy : Place}
    {s se : Nat} (hlx : Loop w T 0 x s x') (hFx : HoldF (Region w) x.frame)
    (hs : s = 0 ∨ RootAt (Place.path x') s) (hr : RRead w x' y) (hP : SP w T Ask x)
    (hno : ∀ m, RootAt (Place.path x') m → m ≤ s) (hly : Loop w T s y se cy)
    (hn : ∀ m, RootAt (Place.path cy) m → m ≤ se) : Comp w T Ask cy := by
  obtain ⟨hF', hfx', -, -⟩ := loop_inv E hG hch hlx hFx (fixedIn_zero T _)
  obtain ⟨a, ha, hda⟩ := hP x' ⟨s, hlx, hno⟩
  have hay : Ask y := hD a x' y ha hda (.read (rread_mayRead hr))
  have hfy : FixedIn w T s (Place.path y) ∧ (s = 0 ∨ RootAt (Place.path y) s) := by
    rcases hs with rfl | hs
    · exact ⟨fixedIn_zero T _, Or.inl rfl⟩
    · obtain ⟨dd, hR⟩ := (region_inst hF'.instance').2.1 s hs
      have hy := oP_path (rread_id E hr hR (region_frame hF' hs))
      have hpre : (Place.path x').take s <+: Place.path y := hy.elim id id
      have hsl := hs.le_length
      have hlen : ((Place.path x').take s).length = s := by
        simp only [List.length_take]; omega
      refine ⟨fixedIn_pre' hfx' hsl hpre, Or.inr ?_⟩
      exact (rootAt_pre hpre (le_of_eq hlen.symm)).2
        ((rootAt_pre (List.take_prefix s _) (le_of_eq hlen.symm)).1 hs)
  exact ⟨y, hay, loop_from_fixed E hG hfy.1 hfy.2 hly hn⟩

/-- **The loop of the reader runs alongside the loop of the read.** -/
theorem close_loop (E : Demand.Env w A L) (hG : GoodMet w T)
    (hch : ClassChoice w (firstMet w T))
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    (hD : ∀ a c σ, Ask a → Done w T a c → Demands w c σ → Ask σ) {s se : Nat} {y cy : Place}
    (hly : Loop w T s y se cy) (hn : ∀ m, RootAt (Place.path cy) m → m ≤ se) :
    ∀ {x x' : Place}, Loop w T 0 x s x' → HoldF (Region w) x.frame →
      (s = 0 ∨ RootAt (Place.path x') s) → RRead w x' y → SP w T Ask x → Comp w T Ask cy := by
  induction hly with
  | refl =>
    intro x x' hlx hFx hs hr hP
    refine close_end E hG hch hD hlx hFx hs hr hP (fun m hm => ?_) .refl hn
    obtain ⟨hF', -, -, -⟩ := loop_inv E hG hch hlx hFx (fixedIn_zero T _)
    obtain ⟨dd, hR⟩ := (region_inst hF'.instance').2.1 m hm
    have hy := oP_path (rread_id E hr hR (region_frame hF' hm))
    have hpre : (Place.path x').take m <+: Place.path _ := hy.elim id id
    have hml := hm.le_length
    have hlen : ((Place.path x').take m).length = m := by simp only [List.length_take]; omega
    exact hn m ((rootAt_pre hpre (le_of_eq hlen.symm)).2
      ((rootAt_pre (List.take_prefix m _) (le_of_eq hlen.symm)).1 hm))
  | @step s n s' y y' hf hs hin hb hrest ih =>
    intro x x' hlx hFx hs0 hr hP
    by_cases hex : ∃ m, RootAt (Place.path x') m ∧ s < m
    · obtain ⟨hF', hfx', -, -⟩ := loop_inv E hG hch hlx hFx (fixedIn_zero T _)
      obtain ⟨n0, hm0, hfx⟩ : ∃ n0, (RootAt (Place.path x') n0 ∧ s < n0) ∧
          FirstRoot (Place.path x') s n0 :=
        ⟨_, Nat.find_spec hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
          fun n' h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
      obtain ⟨dd, hR⟩ := (region_inst hF'.instance').2.1 _ hm0.1
      have hBx := region_frame hF' hm0.1
      have hy := oP_path (rread_id E hr hR hBx)
      have hpre : (Place.path x').take n0 <+: Place.path y := hy.elim id id
      have hfy := firstRoot_pre hfx hpre
      have e := FirstRoot.unique hf hfy
      subst e
      have he : (Place.path y).take n = (Place.path x').take n :=
        take_eq_of_pre hm0.1.le_length hpre
      rw [he] at hs hin hb hrest ih
      have hl' := loop_snoc hlx hfx hs hin (fun _ => hBx)
      obtain ⟨-, hroot⟩ := next_path_pre hG hin (List.take_prefix n _)
      refine ih hn hl' hFx (Or.inr hroot) ?_ hP
      by_cases hfe : firstMet w T ((Place.path x').take n) = (Place.path x').take n
      · rw [next_self hfe, next_self hfe]
        exact hr
      · rw [next_swap hfe, next_swap hfe]
        exact rread_swap E hO (hch.rep _ dd hR) hr
          (oF_mono (fun k hk => hk.elim Or.inl Or.inl) hBx)
    · exact close_end E hG hch hD hlx hFx hs0 hr hP
        (fun m hm => by by_contra hc; exact hex ⟨m, hm, by omega⟩)
        (.step hf hs hin hb hrest) hn

/-- **`SP` goes from a place of a region to what it reads** (`RRead`). -/
theorem close_read (E : Demand.Env w A L) (hG : GoodMet w T) (hch : ClassChoice w (firstMet w T))
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    (hD : ∀ a c σ, Ask a → Done w T a c → Demands w c σ → Ask σ) {x y : Place}
    (hFx : HoldF (Region w) x.frame) (hr : RRead w x y) (hP : SP w T Ask x) : SP w T Ask y := by
  intro cy hd
  obtain ⟨se, hly, hn⟩ := hd
  exact close_loop E hG hch hO hD hly hn .refl hFx (Or.inl rfl) hr hP

end ElemProvP

end Lemma.Link.QueryWorld
