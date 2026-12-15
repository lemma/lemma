module
public import Proofs.Query.RoomCountSup
public import Proofs.Query.RoomCountPath

/-! Layer 9 of the room (route B), the field `sup` of `PlaceCounts`, its second factor: **the keys
of the instances a walk of a unit reaches.**

An instance that `AInstanceAt` reaches is at a key made of applications and rows
(`[label l, position k]`), so every position of the key follows a label (`RowPos`). At a sited key
it holds the check of the paths (`KC`, `aInst_hold`): a row at a position `j + 1` is one the request
gives (`PathOK.req`), and a key of the request has no position `0` (`ReqPos`, clause 2 of
`Ctx.Intake`). So after a position `0` the key has only positions `0` (`ZeroTail`), and the keys a
walk of the unit at `f` reaches (`ToUnit f`) are at most `(f.length + 1) * (posCount f + 1)`
(`toUnit_card`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal}

/-- Every position of the key follows a label: the key is made of applications and rows. -/
def RowPos (κ : Key) : Prop :=
  ∀ x j y, κ = x ++ Segment.position j :: y → ∃ x' l, x = x' ++ [.label l]

theorem rowPos_app {p : Key} {n : Nat} (h : RowPos p) : RowPos (p ++ [.application n]) := by
  intro x j y hxy
  rcases List.eq_nil_or_concat y with rfl | ⟨y', b, rfl⟩
  · have := (List.append_inj' hxy rfl).2
    cases this
  · have hh : p ++ [Segment.application n] = (x ++ Segment.position j :: y') ++ [b] := by
      rw [hxy]; simp
    exact h x j y' (List.append_inj' hh rfl).1

theorem rowPos_row {p : Key} {l k : Nat} (h : RowPos p) :
    RowPos (p ++ [.label l, .position k]) := by
  intro x j y hxy
  have e1 : p ++ [Segment.label l, .position k] = (p ++ [.label l]) ++ [.position k] := by simp
  rw [e1] at hxy
  rcases List.eq_nil_or_concat y with rfl | ⟨y', b, rfl⟩
  · exact ⟨p, l, ((List.append_inj' hxy rfl).1).symm⟩
  · have hh : (p ++ [Segment.label l]) ++ [Segment.position k] =
        (x ++ Segment.position j :: y') ++ [b] := by rw [hxy]; simp
    have h2 := (List.append_inj' hh rfl).1
    rcases List.eq_nil_or_concat y' with rfl | ⟨y'', c, rfl⟩
    · have := (List.append_inj' h2 rfl).2
      cases this
    · have hh2 : p ++ [Segment.label l] = (x ++ Segment.position j :: y'') ++ [c] := by
        rw [h2]; simp
      exact h x j y'' (List.append_inj' hh2 rfl).1

/-- **The key of an instance a walk reaches is made of applications and rows.** -/
theorem aInst_rowPos {κ : Key} {i : Instance} {rs : List Place} (h : AInstanceAt w κ i rs) :
    RowPos κ := by
  suffices H : ∀ n, ∀ (κ : Key) (i : Instance) (rs : List Place), κ.length ≤ n →
      AInstanceAt w κ i rs → RowPos κ from H κ.length κ i rs le_rfl h
  intro n
  induction n with
  | zero =>
    intro κ i rs hl h
    cases h with
    | root =>
      intro x j y hxy
      exact absurd hxy.symm (by simp)
    | app => simp at hl
    | row => simp at hl
  | succ n ih =>
    intro κ i rs hl h
    cases h with
    | root =>
      intro x j y hxy
      exact absurd hxy.symm (by simp)
    | app hi => exact rowPos_app (ih _ _ _ (by simp at hl; omega) hi)
    | row hi => exact rowPos_row (ih _ _ _ (by simp at hl; omega) hi)

/-- **A key made of applications and rows whose rows at a position `j + 1` the request gives has
no position but `0` after a position `0`**: a key of the request has no position `0`. -/
theorem zeroTail_of_pathOK (hI2 : ReqPos r) {κ : Key} (hrp : RowPos κ) (hp : PathOK w A r κ) :
    ZeroTail κ := by
  intro a b hab ha j hj
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · exact h0
  exfalso
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨b1, b2, rfl⟩ := List.append_of_mem hj
  have hκ : κ = (a ++ b1) ++ Segment.position (j' + 1) :: b2 := by rw [hab]; simp
  obtain ⟨x', l, hx'⟩ := hrp _ _ _ hκ
  obtain ⟨n, hn, -⟩ := hp.req x' l j' ⟨b2, by rw [hκ, hx']; simp⟩
  have h0x : Segment.position 0 ∈ x' := by
    have : Segment.position 0 ∈ x' ++ [.label l] := by
      rw [← hx']
      exact List.mem_append_left b1 ha
    rcases List.mem_append.mp this with h | h
    · exact h
    · simp at h
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h0x
  have hκ2 : κ = u ++ Segment.position 0 ::
      (v ++ [.label l] ++ Segment.position (j' + 1) :: b2) := by rw [hκ, hx']; simp
  obtain ⟨u', l0, rfl⟩ := hrp _ _ _ hκ2
  obtain ⟨n', -, h1, -⟩ := hI2 ((u' ++ [.label l0]) ++ Segment.position 0 :: v ++ [.label l]) u' l0 0
    (v ++ [.label l]) (by rw [hn]; simp) (by simp)
  omega

/-- **The key of an instance a walk reaches at a sited key has no position but `0` after a
position `0`** (in a world whose request rows are those of `r`, with `ReqPos r`). -/
theorem aInst_zeroTail (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hI2 : ReqPos r) {κ : Key} {i : Instance} {rs : List Place} (hi : AInstanceAt w κ i rs)
    (hs : Sited w κ) : ZeroTail κ := by
  have hI := (aInst_hold E (worldCheck_kc E hrq) hi hs).1
  have hp : PathOK w A r i.path := hI.holds.2.2
  rw [aInst_path hi] at hp
  exact zeroTail_of_pathOK hI2 (aInst_rowPos hi) hp

/-- **The keys at which a walk of the unit at `f` reaches an instance are at most
`(f.length + 1) * (posCount f + 1)`.** -/
theorem walk_keys_card (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hI2 : ReqPos r) (f : Key) :
    ∃ s : Finset Key, (∀ κ i rs, AInstanceAt w κ i rs → Sited w κ → ToUnit f κ → κ ∈ s) ∧
      s.card ≤ (f.length + 1) * (posCount f + 1) := by
  obtain ⟨s, hs, hsc⟩ := toUnit_card f
  exact ⟨s, fun κ i rs hi hsi ht => hs κ ht (aInst_zeroTail E hrq hI2 hi hsi), hsc⟩

end Lemma.Link.RoomCount
