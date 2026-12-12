module
public import Proofs.Query.RoomCountPlaces

/-! Layer 9 of the room (route B), the field `sup` of `PlaceCounts` (`3 * Rreq`), its first factor:
**the units the request names are at most `factors`** (`reqCap / 24`).

`Rreq = factors * ((rhoU + 2) * (Kd rhoU + 1))` (when the program has an amount `given`) counts,
per factor a request value names, the places the walk of its unit reads (`unit_reads_of`,
`wild`). A factor `(k, m, u, e)` of an amount costs `8 * (k.length + 3) ≥ 24` cells of the request
(`ReqVal.cost`), and the request is at most `2^40` cells together (`Ctx.RequestRepresentable`,
sixth clause), so it names at most `2^40 / 24` factors. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room

/-- The factors of a list of values, by the factors of each. -/
theorem names_cover_list (items : List ReqVal)
    (ih : ∀ x ∈ items, ∃ L : List (Key × Nat × Nat × Int),
      (∀ f, x.Names f → f ∈ L) ∧ 24 * L.length ≤ x.cost) :
    ∃ L : List (Key × Nat × Nat × Int),
      (∀ x ∈ items, ∀ f, x.Names f → f ∈ L) ∧ 24 * L.length ≤ ReqVal.costs items := by
  induction items with
  | nil => exact ⟨[], fun x hx => absurd hx (List.not_mem_nil), by simp [ReqVal.costs]⟩
  | cons x xs ihs =>
    obtain ⟨Lx, hx, hxc⟩ := ih x List.mem_cons_self
    obtain ⟨Ls, hs, hsc⟩ := ihs (fun y hy => ih y (List.mem_cons_of_mem x hy))
    refine ⟨Lx ++ Ls, fun y hy f hf => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_append_left Ls (hx f hf)
      · exact List.mem_append_right Lx (hs y hy f hf)
    · simp only [ReqVal.costs, List.length_append]
      omega

/-- **The factors a value names are held by a list of at most `cost / 24` factors.** -/
theorem names_cover : ∀ rv : ReqVal, ∃ L : List (Key × Nat × Nat × Int),
    (∀ f, rv.Names f → f ∈ L) ∧ 24 * L.length ≤ rv.cost
  | .bool _ => by
    refine ⟨[], ⟨fun f h => ?_, by simp⟩⟩
    cases h
  | .num _ => by
    refine ⟨[], ⟨fun f h => ?_, by simp⟩⟩
    cases h
  | .text _ => by
    refine ⟨[], ⟨fun f h => ?_, by simp⟩⟩
    cases h
  | .ratio _ _ => by
    refine ⟨[], ⟨fun f h => ?_, by simp⟩⟩
    cases h
  | .rows _ => by
    refine ⟨[], ⟨fun f h => ?_, by simp⟩⟩
    cases h
  | .amount n fs => by
    refine ⟨fs, fun f h => ?_, ?_⟩
    · cases h with
      | amount hf => exact hf
    · simp only [ReqVal.cost]
      have : ∀ gs : List (Key × Nat × Nat × Int),
          24 * gs.length ≤ (gs.map fun f => 8 * (f.1.length + 3)).sum := by
        intro gs
        induction gs with
        | nil => simp
        | cons g gs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          omega
      have := this fs
      omega
  | .range a b => by
    obtain ⟨La, ha, hac⟩ := names_cover a
    obtain ⟨Lb, hb, hbc⟩ := names_cover b
    refine ⟨La ++ Lb, fun f h => ?_, ?_⟩
    · cases h with
      | rangeLo h => exact List.mem_append_left Lb (ha f h)
      | rangeHi h => exact List.mem_append_right La (hb f h)
    · simp only [ReqVal.cost, List.length_append]
      omega
  | .list items => by
    obtain ⟨L, hL, hLc⟩ := names_cover_list items (fun x _ => names_cover x)
    refine ⟨L, fun f h => ?_, ?_⟩
    · cases h with
      | item hx h => exact hL _ hx f h
    · simp only [ReqVal.cost]
      omega

/-- The factors of the values of the keys `ks`, each value at most `cost / 24`. -/
theorem names_cover_keys (c : Ctx) (ks : List Key) :
    ∃ L : List (Key × Nat × Nat × Int),
      (∀ k ∈ ks, ∀ rv, c.req k = some rv → ∀ f, rv.Names f → f ∈ L) ∧
      24 * L.length ≤ (ks.map fun k => ((c.req k).map ReqVal.cost).getD 0).sum := by
  induction ks with
  | nil => exact ⟨[], fun k hk => absurd hk List.not_mem_nil, by simp⟩
  | cons k ks ih =>
    obtain ⟨Ls, hs, hsc⟩ := ih
    rcases hk : c.req k with _ | rv
    · refine ⟨Ls, fun k' hk' rv' hr f hf => ?_, ?_⟩
      · rcases List.mem_cons.mp hk' with rfl | hk'
        · rw [hk] at hr
          cases hr
        · exact hs k' hk' rv' hr f hf
      · simp only [List.map_cons, List.sum_cons, hk, Option.map_none, Option.getD_none]
        omega
    · obtain ⟨Lr, hr, hrc⟩ := names_cover rv
      refine ⟨Lr ++ Ls, fun k' hk' rv' hr' f hf => ?_, ?_⟩
      · rcases List.mem_cons.mp hk' with rfl | hk'
        · rw [hk] at hr'
          cases hr'
          exact List.mem_append_left Ls (hr f hf)
        · exact List.mem_append_right Lr (hs k' hk' rv' hr' f hf)
      · simp only [List.map_cons, List.sum_cons, hk, Option.map_some, Option.getD_some,
          List.length_append]
        omega

/-- **The units the request names are at most `factors`**: a finset of at most `reqCap / 24`
factors holds every factor of every value of the request. -/
theorem reqFactors_le {c : Ctx} (h : c.RequestRepresentable) :
    ∃ s : Finset (Key × Nat × Nat × Int), (∀ f, ReqFactor c f → f ∈ s) ∧ s.card ≤ factors := by
  obtain ⟨ks, hks, hsum⟩ := h.2.2.2.2.2.1
  obtain ⟨L, hL, hLc⟩ := names_cover_keys c ks
  refine ⟨L.toFinset, fun f ⟨k, rv, hk, hf⟩ => ?_, ?_⟩
  · exact List.mem_toFinset.mpr (hL k (hks k (by rw [hk]; exact Option.some_ne_none rv)) rv hk f hf)
  · have h1 := L.toFinset_card_le
    simp only [factors, reqCap]
    omega


/-! ## The keys a walk of a unit passes

A walk of the unit at the key `f.1` (`unit_reads_of`, `wild`) passes the keys `κ` that match a
prefix `q` of `f.1` (`ToUnit`): a position `0` of `κ` matches a position `j ≥ 1` of `q`, every other
part itself. Below a position `0` a request gives no row (`Ctx.Intake`), so the keys the walk can
reach have no position but `0` after a position `0` (`ZeroTail`). Such keys of one prefix are told
by where their first position `0` is: at most one more than the positions of the prefix. -/

/-- After a position `0`, every position of the key is `0`. -/
def ZeroTail (κ : Key) : Prop :=
  ∀ a b : Key, κ = a ++ b → Segment.position 0 ∈ a → ∀ j, Segment.position j ∈ b → j = 0

/-- The positions of a key. -/
def posCount : Key → Nat
  | [] => 0
  | .position _ :: q => posCount q + 1
  | _ :: q => posCount q

/-- Every position of a key made `0`. -/
def zeroPos : Segment → Segment
  | .position _ => .position 0
  | s => s

theorem zeroTail_tail {a : Segment} {κ : Key} (h : ZeroTail (a :: κ)) : ZeroTail κ := by
  intro x y hxy hx j hj
  exact h (a :: x) y (by rw [hxy]; rfl) (List.mem_cons_of_mem a hx) j hj

theorem zeroTail_zero {κ : Key} (h : ZeroTail (.position 0 :: κ)) :
    ∀ j, Segment.position j ∈ κ → j = 0 :=
  h [.position 0] κ rfl List.mem_cons_self

/-- A part that is not the position `0` matches only itself. -/
theorem seg_matches_eq {a s : Segment} (h : Segment.Matches a s) (ha : a ≠ .position 0) : a = s := by
  match a, h with
  | .label _, h => exact h
  | .application _, h => exact h
  | .position (_ + 1), h => exact h
  | .position 0, _ => exact absurd rfl ha

/-- A key whose positions are all `0` that matches `q` is `q` with its positions made `0`. -/
theorem matches_zeros {κ q : Key} (h : Key.Matches κ q) (hz : ∀ j, Segment.position j ∈ κ → j = 0) :
    κ = q.map zeroPos := by
  induction h with
  | nil => rfl
  | @cons a s κ' q' hs _ ih =>
    have ih' := ih (fun j hj => hz j (List.mem_cons_of_mem a hj))
    rw [List.map_cons, ← ih']
    congr 1
    match a, hs with
    | .label _, hs => rw [show s = _ from hs.symm]; rfl
    | .application _, hs => rw [show s = _ from hs.symm]; rfl
    | .position (j + 1), _ => exact absurd (hz (j + 1) List.mem_cons_self) (by omega)
    | .position 0, hs =>
      obtain ⟨j, rfl, -⟩ := hs
      rfl

/-- **The keys with no position but `0` after a position `0` that match `q`** are at most one more
than the positions of `q`. -/
theorem matches_card (q : Key) :
    ∃ s : Finset Key, (∀ κ, Key.Matches κ q → ZeroTail κ → κ ∈ s) ∧ s.card ≤ posCount q + 1 := by
  induction q with
  | nil =>
    refine ⟨{[]}, fun κ h _ => ?_, by simp⟩
    cases h
    exact Finset.mem_singleton_self _
  | cons s q ih =>
    obtain ⟨t, ht, htc⟩ := ih
    by_cases hs : ∃ j, s = .position j
    · obtain ⟨j, rfl⟩ := hs
      refine ⟨insert ((Segment.position j :: q).map zeroPos) (t.image (Segment.position j :: ·)),
        fun κ h hz => ?_, ?_⟩
      · cases h with
        | @cons a _ κ' _ ha hκ =>
          by_cases ha0 : a = .position 0
          · subst ha0
            exact Finset.mem_insert.mpr (Or.inl (matches_zeros (.cons ha hκ) (fun j' hj' => by
              rcases List.mem_cons.mp hj' with h' | h'
              · cases h'
                rfl
              · exact zeroTail_zero hz j' h')))
          · rw [seg_matches_eq ha ha0]
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
              ⟨κ', ht κ' hκ (zeroTail_tail hz), rfl⟩))
      · calc _ ≤ (t.image (Segment.position j :: ·)).card + 1 := Finset.card_insert_le _ _
          _ ≤ t.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ posCount (.position j :: q) + 1 := by simp only [posCount]; omega
    · refine ⟨t.image (s :: ·), fun κ h hz => ?_, ?_⟩
      · cases h with
        | @cons a _ κ' _ ha hκ =>
          have ha0 : a ≠ .position 0 := by
            rintro rfl
            obtain ⟨j, rfl, -⟩ := ha
            exact hs ⟨j, rfl⟩
          rw [seg_matches_eq ha ha0]
          exact Finset.mem_image.mpr ⟨κ', ht κ' hκ (zeroTail_tail hz), rfl⟩
      · have hp : posCount (s :: q) = posCount q := by
          match s, hs with
          | .label _, _ => rfl
          | .application _, _ => rfl
          | .position j, hs => exact absurd ⟨j, rfl⟩ hs
        rw [hp]
        exact (Finset.card_image_le).trans htc

theorem posCount_append (a b : Key) : posCount (a ++ b) = posCount a + posCount b := by
  induction a with
  | nil => simp [posCount]
  | cons s a ih =>
    match s with
    | .label _ => simp only [List.cons_append, posCount, ih]
    | .application _ => simp only [List.cons_append, posCount, ih]
    | .position _ => simp only [List.cons_append, posCount, ih]; omega

/-- **The keys a walk of the unit at `f` passes** (`ToUnit f`) with no position but `0` after a
position `0`: at most `(f.length + 1) * (posCount f + 1)`, one set per prefix of `f`. -/
theorem toUnit_card (f : Key) :
    ∃ s : Finset Key, (∀ κ, Demand.ToUnit f κ → ZeroTail κ → κ ∈ s) ∧
      s.card ≤ (f.length + 1) * (posCount f + 1) := by
  have hq : ∀ q ∈ f.inits, ∃ s : Finset Key,
      (∀ κ, Key.Matches κ q → ZeroTail κ → κ ∈ s) ∧ s.card ≤ posCount f + 1 := by
    intro q hq
    obtain ⟨s, hs, hsc⟩ := matches_card q
    obtain ⟨r, rfl⟩ := List.mem_inits _ _ |>.mp hq
    exact ⟨s, hs, hsc.trans (by rw [posCount_append]; omega)⟩
  choose! S hS hSc using hq
  refine ⟨f.inits.toFinset.biUnion S, fun κ ⟨q, hqf, hm⟩ hz => ?_, ?_⟩
  · have hq : q ∈ f.inits := (List.mem_inits _ _).mpr hqf
    exact Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hS q hq κ hm hz⟩
  · calc _ ≤ ∑ q ∈ f.inits.toFinset, (S q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ f.inits.toFinset, (posCount f + 1) :=
          Finset.sum_le_sum (fun q hq => hSc q (List.mem_toFinset.mp hq))
      _ = f.inits.toFinset.card * (posCount f + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (f.length + 1) * (posCount f + 1) := by
          apply Nat.mul_le_mul_right
          exact (List.toFinset_card_le _).trans (by simp)

end Lemma.Link.RoomCount
