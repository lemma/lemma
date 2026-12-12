module

public import Proofs.Query.RustWorldModel

/-! Part EV of goal 5, run 1: **the loop of `canonicalize` along a meeting of a root** (toward
`ElemProv`).

- `loop_trans`, `loop_split`: runs of the loop compose, and a run that ends (`Done`) passes every
  state of a run from the same state (`FirstRoot.unique`).
- `loop_fixed`: from a place whose roots up to `s` are the first of the table with their keys
  (`FixedIn`), the loop runs, each root its own representative, to the last root up to `s`.
- `loop_from_fixed`: such a place, with `s = 0` or a root at `s`, ends where a run of the loop from
  `s` ends.
- **`done_next_back`**: at a state of a loop (the roots up to `start` fixed, the first root after it
  met), a place `z` below the root met, in the region of the root when it is swapped, ends where the
  place after the meeting ends: `Done (next R z) c → Done z c`.
- `loop_expr`, `done_expr`: the loop depends on the frame only. -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

namespace ElemProvP

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Runs of the loop -/

theorem loop_trans {T : List Key} {a b c : Nat} {x y z : Place} (h1 : Loop w T a x b y)
    (h2 : Loop w T b y c z) : Loop w T a x c z := by
  induction h1 with
  | refl => exact h2
  | step hf hs hin hb _ ih => exact .step hf hs hin hb (ih h2)

/-- A run that ends passes every state of a run from the same state. -/
theorem loop_split {T : List Key} {a b s : Nat} {x y c : Place} (h1 : Loop w T a x b y)
    (h2 : Loop w T a x s c) (hn : ∀ n, RootAt (Place.path c) n → n ≤ s) : Loop w T b y s c := by
  induction h1 with
  | refl => exact h2
  | step hf _ _ _ _ ih =>
    cases h2 with
    | refl =>
      have := hn _ hf.1
      have := hf.2.1
      omega
    | step hf' _ _ _ h2' =>
      have e := FirstRoot.unique hf hf'
      subst e
      exact ih h2'

/-- From a place whose roots up to `s` are the first of the table with their keys, the loop from
`t` runs, each root its own representative, to a state `t'` with no root in `(t', s]`. -/
theorem loop_fixed (E : Demand.Env w A L) {T : List Key} (hG : GoodMet w T) {z : Place} {s : Nat}
    (hfx : FixedIn w T s (Place.path z)) :
    ∀ m t, s - t ≤ m → t ≤ s → ∃ t', t ≤ t' ∧ t' ≤ s ∧ Loop w T t z t' z ∧
      ∀ n, RootAt (Place.path z) n → t' < n → s < n := by
  intro m
  induction m with
  | zero =>
    intro t ht hts
    exact ⟨t, le_rfl, hts, .refl, fun n _ hlt => by omega⟩
  | succ m ih =>
    intro t ht hts
    by_cases hex : ∃ n, RootAt (Place.path z) n ∧ t < n ∧ n ≤ s
    · have hex' : ∃ n, RootAt (Place.path z) n ∧ t < n :=
        let ⟨n, h1, h2, _⟩ := hex; ⟨n, h1, h2⟩
      have hn : RootAt (Place.path z) (Nat.find hex') ∧ t < Nat.find hex' := Nat.find_spec hex'
      have hf : FirstRoot (Place.path z) t (Nat.find hex') :=
        ⟨hn.1, hn.2, fun n' h1 h2 => Nat.find_min' hex' ⟨h1, h2⟩⟩
      have hns : Nat.find hex' ≤ s := by
        obtain ⟨n0, h1, h2, h3⟩ := hex
        exact le_trans (Nat.find_min' hex' ⟨h1, h2⟩) h3
      have hle := hn.1.le_length
      have hfind := hfx _ hn.1 hns
      have hmem := List.mem_of_find?_eq_some hfind
      have hk0 := List.find?_some hfind
      have hsame : SameKey w ((Place.path z).take (Nat.find hex'))
          ((Place.path z).take (Nat.find hex')) := of_decide_eq_true hk0
      have hin : InT w T ((Place.path z).take (Nat.find hex')) := ⟨_, hmem, hsame⟩
      have he : firstMet w T ((Place.path z).take (Nat.find hex')) =
          (Place.path z).take (Nat.find hex') := firstMet_find hfind
      obtain ⟨⟨dd, hR⟩, -, -⟩ := hG _ hmem
      have hs : Sited w ((Place.path z).take (Nat.find hex')) :=
        sited_iff.mpr ⟨dd, isRoot_site E hR⟩
      have hlen : ((Place.path z).take (Nat.find hex')).length = Nat.find hex' := by
        simp only [List.length_take]
        omega
      obtain ⟨t', h1, h2, hl, hr⟩ := ih (Nat.find hex') (by omega) hns
      refine ⟨t', by omega, h2, .step hf hs hin (fun h => absurd he h) ?_, hr⟩
      rw [next_self he, he, hlen]
      exact hl
    · refine ⟨t, le_rfl, hts, .refl, fun n hn hlt => ?_⟩
      by_contra hc
      exact hex ⟨n, hn, hlt, by omega⟩

theorem firstRoot_shift {k : Key} {s t n : Nat} (hf : FirstRoot k s n) (hts : t ≤ s)
    (hr : ∀ m, RootAt k m → t < m → s < m) : FirstRoot k t n :=
  ⟨hf.1, by have := hf.2.1; omega, fun n' h1 h2 => hf.2.2 n' h1 (hr n' h1 h2)⟩

theorem fixedIn_mono {T : List Key} {s t : Nat} {k : Key} (h : FixedIn w T s k) (hts : t ≤ s) :
    FixedIn w T t k :=
  fun n hn hle => h n hn (le_trans hle hts)

/-- **A place whose roots up to `s` are fixed, with `s = 0` or a root at `s`, ends where a run of the
loop from `s` ends.** -/
theorem loop_from_fixed (E : Demand.Env w A L) {T : List Key} (hG : GoodMet w T) {z c : Place}
    {s se : Nat} (hfx : FixedIn w T s (Place.path z)) (hs : s = 0 ∨ RootAt (Place.path z) s)
    (hl : Loop w T s z se c) (hn : ∀ n, RootAt (Place.path c) n → n ≤ se) : Done w T z c := by
  obtain ⟨t', -, h2, hl0, hr⟩ := loop_fixed E hG hfx s 0 (by omega) (Nat.zero_le _)
  have ht : t' = s := by
    rcases hs with rfl | hs
    · omega
    · by_contra hne
      have := hr s hs (by omega)
      omega
  subst ht
  exact ⟨se, loop_trans hl0 hl, hn⟩

/-! ## Keys below a root -/

theorem rootAt_pre {R k : Key} (h : R <+: k) {m : Nat} (hm : m ≤ R.length) :
    RootAt k m ↔ RootAt R m := by
  obtain ⟨x, rfl⟩ := h
  exact rootAt_append hm

theorem take_pre {R k : Key} (h : R <+: k) {m : Nat} (hm : m ≤ R.length) :
    k.take m = R.take m := by
  obtain ⟨x, rfl⟩ := h
  exact List.take_append_of_le_length hm

/-- The roots up to `s` of a key below the first root after `s` of a key are those of the key. -/
theorem fixedIn_pre {T : List Key} {s n : Nat} {p k : Key} (hfx : FixedIn w T s p)
    (hf : FirstRoot p s n) (hk : p.take n <+: k) : FixedIn w T s k := by
  have hn := hf.1.le_length
  have hlen : (p.take n).length = n := by simp only [List.length_take]; omega
  intro m hm hle
  have hmn : m ≤ (p.take n).length := by have := hf.2.1; omega
  have hR := (rootAt_pre hk hmn).1 hm
  have hp := (rootAt_pre (List.take_prefix n p) hmn).2 hR
  rw [take_pre hk hmn, ← take_pre (List.take_prefix n p) hmn]
  exact hfx m hp hle

theorem firstRoot_pre {s n : Nat} {p k : Key} (hf : FirstRoot p s n) (hk : p.take n <+: k) :
    FirstRoot k s n := by
  have hn := hf.1.le_length
  have hlen : (p.take n).length = n := by simp only [List.length_take]; omega
  refine ⟨(rootAt_pre hk (le_of_eq hlen.symm)).2
    ((rootAt_pre (List.take_prefix n p) (le_of_eq hlen.symm)).1 hf.1), hf.2.1, fun n' h1 h2 => ?_⟩
  by_contra hlt
  have hle : n' ≤ (p.take n).length := by omega
  have := hf.2.2 n' ((rootAt_pre (List.take_prefix n p) hle).2 ((rootAt_pre hk hle).1 h1)) h2
  omega

theorem take_eq_of_pre {n : Nat} {p k : Key} (hn : n ≤ p.length) (hk : p.take n <+: k) :
    k.take n = p.take n := by
  have hlen : (p.take n).length = n := by simp only [List.length_take]; omega
  have := take_pre hk (le_of_eq hlen.symm)
  rw [this, List.take_take, min_self]

/-- A root of the world is a root at its own length. -/
theorem isRoot_rootAt {R : Key} {dd : Nat} (h : IsRoot w R dd) : RootAt R R.length := by
  obtain ⟨Φ, l, -, -, rfl, -⟩ := h
  refine ⟨by simp [Frame.keyOf], l, ?_, ?_⟩ <;> simp [Frame.keyOf]

/-- The path after meeting a root in the table starts with its representative, a root. -/
theorem next_path_pre {T : List Key} (hG : GoodMet w T) {R : Key} (hin : InT w T R) {z : Place}
    (hz : R <+: Place.path z) :
    firstMet w T R <+: Place.path (next (firstMet w T) R z) ∧
      RootAt (Place.path (next (firstMet w T) R z)) (firstMet w T R).length := by
  have hfind := firstMet_met hin
  obtain ⟨⟨dd, hR⟩, -, -⟩ := hG _ (List.mem_of_find?_eq_some hfind)
  have hpre : firstMet w T R <+: Place.path (next (firstMet w T) R z) := by
    by_cases he : firstMet w T R = R
    · rw [next_self he, he]
      exact hz
    · rw [next_swap he, path_rP, swap_one hz]
      exact List.prefix_append _ _
  exact ⟨hpre, (rootAt_pre hpre le_rfl).2 (isRoot_rootAt hR)⟩

/-! ## Meeting a root -/

/-- **A place below the root met at a state of the loop ends where the place after the meeting
ends.** The state: the roots of `p` up to `s` are fixed, the first root after `s` has the length
`n`, at a site, of a class in the table. The place `z` is below the root, and in its region when the
root is swapped. -/
theorem done_next_back (E : Demand.Env w A L) {T : List Key} (hG : GoodMet w T) {s n : Nat}
    {p : Key} (hfx : FixedIn w T s p) (hf : FirstRoot p s n) (hs : Sited w (p.take n))
    (hin : InT w T (p.take n)) {z : Place} (hz : p.take n <+: Place.path z)
    (hb : firstMet w T (p.take n) ≠ p.take n → oP (Below (p.take n) (p.take n)) z) {c : Place}
    (hd : Done w T (next (firstMet w T) (p.take n) z) c) : Done w T z c := by
  have hnl := hf.1.le_length
  have hfz := fixedIn_pre hfx hf hz
  have hfz' := firstRoot_pre hf hz
  have he : (Place.path z).take n = p.take n := take_eq_of_pre hnl hz
  obtain ⟨t', -, h2, hl0, hr⟩ := loop_fixed E hG hfz s 0 (by omega) (Nat.zero_le _)
  have hf2 := firstRoot_shift hfz' h2 hr
  rw [← he] at hs hin hb
  have hl1 := loop_snoc hl0 hf2 hs hin hb
  obtain ⟨hpre, hroot⟩ := next_path_pre hG hin (List.take_prefix n _)
  have hfz2 := fixedIn_next hG hf2 (fixedIn_mono hfz h2) hin
  obtain ⟨t'', -, h3, hl2, hr2⟩ := loop_fixed E hG hfz2 (firstMet w T ((Place.path z).take n)).length 0 (by omega) (Nat.zero_le _)
  have ht : t'' = (firstMet w T ((Place.path z).take n)).length := by
    by_contra hne
    have := hr2 _ hroot (lt_of_le_of_ne h3 hne)
    omega
  rw [ht] at hl2
  rw [← he] at hd
  obtain ⟨s2, hl3, hn3⟩ := hd
  exact ⟨s2, loop_trans hl1 (loop_split hl2 hl3 hn3), hn3⟩

/-! ## The loop depends on the frame only -/

theorem next_expr' (ch : Key → Key) (R : Key) (π : Place) (e : Expr) :
    next ch R ⟨π.frame, e⟩ = ⟨(next ch R π).frame, e⟩ := by
  unfold next
  split
  · rfl
  · rfl

theorem loop_expr {T : List Key} {s s' : Nat} {π π' : Place} (h : Loop w T s π s' π') (e : Expr) :
    Loop w T s ⟨π.frame, e⟩ s' ⟨π'.frame, e⟩ := by
  induction h with
  | refl => exact .refl
  | @step s n s' π π' hf hs hin hb _ ih =>
    refine .step hf hs hin hb ?_
    rw [next_expr']
    exact ih

theorem done_expr {T : List Key} {π c : Place} (h : Done w T π c) (e : Expr) :
    Done w T ⟨π.frame, e⟩ ⟨c.frame, e⟩ := by
  obtain ⟨s, hl, hn⟩ := h
  exact ⟨s, loop_expr hl e, hn⟩

end ElemProvP

end Lemma.Link.QueryWorld
