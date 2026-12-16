module
public import Proofs.Room.Q14Kids

/-! `plan::room` (`query_room`), the walk of a region (`Room.occWF` with `reg`): the expressions,
frames and producer flags of its occurrences do not depend on the environments, and the frames are
linear in the frames of the root; with no frames every occurrence has no cells and no frames. And
the walk has as many occurrences as `Expr.occFuel`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

/-- Two occurrences of a region walk with the same expression, evidence and flag, the frames of the
first `c` times those of the second. -/
def ScaleRel (c : Nat) (x y : Occ) : Prop :=
  x.e = y.e ∧ x.a = y.a ∧ x.prod = y.prod ∧ x.F = c * y.F

theorem forall₂_flatMap {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → List γ} {g : β → List δ} (hfg : ∀ x y, R x y → List.Forall₂ S (f x) (g y)) :
    ∀ {L : List α} {L' : List β}, List.Forall₂ R L L' → List.Forall₂ S (L.flatMap f) (L'.flatMap g)
  | _, _, .nil => List.Forall₂.nil
  | _, _, .cons hxy h => by
    simp only [List.flatMap_cons]
    exact List.rel_append (hfg _ _ hxy) (forall₂_flatMap hfg h)

theorem forall₂_sum {α β : Type} {R : α → β → Prop} {f : α → Nat} {g : β → Nat}
    (hfg : ∀ x y, R x y → f x = g y) :
    ∀ {L : List α} {L' : List β}, List.Forall₂ R L L' → (L.map f).sum = (L'.map g).sum
  | _, _, .nil => rfl
  | _, _, .cons hxy h => by
    simp only [List.map_cons, List.sum_cons, hfg _ _ hxy, forall₂_sum hfg h]

theorem kidOccs_scale (c : Nat) (o o' : Occ) (h : ScaleRel c o o') :
    List.Forall₂ (ScaleRel c) (kidOccs P A N true o) (kidOccs P A N true o') := by
  obtain ⟨he, ha, hp, hF⟩ := h
  cases hpl : pushesL o.e o.a
  · have hpl' : pushesL o'.e o'.a = false := by rw [← he, ← ha]; exact hpl
    rw [kidOccs_plain' P A N true o hpl, kidOccs_plain' P A N true o' hpl', he, ha]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro x _
    exact ⟨rfl, rfl, rfl, hF⟩
  · obtain ⟨l, b, al, ab, h1, h2, h3⟩ := pushesL_body hpl
    rw [kidOccs_body P A N true o h1 h2 h3]
    rw [he] at h1 h2
    rw [ha] at h3
    rw [kidOccs_body P A N true o' h1 h2 h3]
    refine List.Forall₂.cons ⟨rfl, rfl, rfl, hF⟩ (List.Forall₂.cons ⟨rfl, rfl, by rw [he], ?_⟩
      List.Forall₂.nil)
    simp only [↓reduceIte, hF]
    ring

theorem occK_scale (c : Nat) : ∀ (k : Nat) (o o' : Occ), ScaleRel c o o' →
    List.Forall₂ (ScaleRel c) (occK P A N true k o) (occK P A N true k o') := by
  intro k
  induction k with
  | zero => intro o o' _; exact List.Forall₂.nil
  | succ k ih =>
    intro o o' h
    rw [occK_succ, occK_succ]
    exact List.Forall₂.cons h (forall₂_flatMap ih (kidOccs_scale P A N c o o' h))

/-- The expression, frames and flag of an occurrence. -/
def efp (o : Occ) : Expr × Nat × Bool := (o.e, o.F, o.prod)

theorem scale_map (c : Nat) {L L' : List Occ} (h : List.Forall₂ (ScaleRel c) L L') :
    L.map efp = L'.map fun y => (y.e, c * y.F, y.prod) := by
  induction h with
  | nil => rfl
  | cons hxy _ ih =>
    obtain ⟨he, -, hp, hF⟩ := hxy
    simp [efp, he, hp, hF, ih]

/-- The occurrences of a region with frames `F` at the root are those with one frame, their frames
times `F`. -/
theorem occO_scale (F : Nat) (o o' : Occ) (h : ScaleRel F o o') :
    (occO P A N true o).map efp = (occO P A N true o').map fun y => (y.e, F * y.F, y.prod) := by
  unfold occO
  have hs : SizeOf.sizeOf o.e = SizeOf.sizeOf o'.e := by rw [h.1]
  rw [hs]
  exact scale_map F (occK_scale P A N F _ o o' h)

/-! ## No frames -/

/-- An occurrence with no frames: none at the places at the position `0` of an operator either. -/
def NoFrames (o : Occ) : Prop := o.F = 0 ∧ ∀ x ∈ o.abs, x.a = 0

theorem kidOccs_noFrames (o : Occ) (h : NoFrames o) : ∀ c ∈ kidOccs P A N true o, NoFrames c := by
  obtain ⟨hF, ha⟩ := h
  intro c hc
  cases hpl : pushesL o.e o.a
  · rw [kidOccs_plain' P A N true o hpl] at hc
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨hF, ha⟩
  · obtain ⟨l, b, al, ab, h1, h2, h3⟩ := pushesL_body hpl
    rw [kidOccs_body P A N true o h1 h2 h3] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hF, ha⟩
    · refine ⟨by simp [hF], ?_⟩
      intro x hx
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · exact hF
      · simp [ha y hy]

theorem occK_noFrames : ∀ (k : Nat) (o : Occ), NoFrames o → ∀ c ∈ occK P A N true k o, NoFrames c := by
  intro k
  induction k with
  | zero => intro o _ c hc; simp [occK, occWF] at hc
  | succ k ih =>
    intro o h c hc
    rw [occK_succ] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h
    · obtain ⟨y, hy, hc⟩ := List.mem_flatMap.mp hc
      exact ih y (kidOccs_noFrames P A N o h y hy) c hc

theorem sa_noFrames (o : Occ) (h : NoFrames o) : o.sa = 0 := by
  unfold Occ.sa
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h.2 y hy

/-- An occurrence of a region with no frames has no cells. -/
theorem cells_noFrames [ReadPolicy P] (o : Occ) (h : NoFrames o) : o.cells P A N true = 0 := by
  have hs := sa_noFrames o h
  have hF := h.1
  unfold Occ.cells Occ.rcC Occ.rdC Occ.R Occ.L Occ.keyFrames
  simp only [hs, hF, ↓reduceIte, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  split <;> simp

/-! ## The number of occurrences -/

/-- An occurrence and an entry of `Expr.occFuel` with the same expression and evidence. -/
def SameEA (c : Occ) (x : Expr × Ann × Nat × Bool) : Prop := c.e = x.1 ∧ c.a = x.2.1

theorem kidOccs_children (reg : Bool) (o : Occ) (F : Nat) (b : Bool) :
    List.Forall₂ SameEA (kidOccs P A N reg o) (Expr.children F b o.a o.e) := by
  cases hpl : pushesL o.e o.a
  · rw [kidOccs_plain' P A N reg o hpl]
    have hch : Expr.children F b o.a o.e = (o.e.parts.zip o.a.parts).map fun p => (p.1, p.2, F, b) := by
      unfold Expr.children
      cases hb : o.e.bodyOp? with
      | none => rfl
      | some v =>
        simp only
        split
        · rename_i l body al ab hp ha
          exact absurd hpl (by simp [pushesL, hb, ha])
        · rfl
    rw [hch, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro x _
    exact ⟨rfl, rfl⟩
  · obtain ⟨l, bd, al, ab, h1, h2, h3⟩ := pushesL_body hpl
    rw [kidOccs_body P A N reg o h1 h2 h3]
    unfold Expr.children
    rw [h1, h2, h3]
    exact List.Forall₂.cons ⟨rfl, rfl⟩ (List.Forall₂.cons ⟨rfl, rfl⟩ List.Forall₂.nil)

theorem occK_length (reg : Bool) : ∀ (k : Nat) (o : Occ) (F : Nat) (b : Bool),
    (occK P A N reg k o).length = (Expr.occFuel k F b o.a o.e).length := by
  intro k
  induction k with
  | zero => intro o F b; simp [occK, occWF, Expr.occFuel]
  | succ k ih =>
    intro o F b
    rw [occK_succ]
    simp only [Expr.occFuel, List.length_cons, List.length_flatMap]
    congr 1
    exact forall₂_sum (fun c x hcx => by rw [ih c x.2.2.1 x.2.2.2, hcx.1, hcx.2])
      (kidOccs_children P A N reg o F b)

theorem occO_length (reg : Bool) (o : Occ) (F : Nat) :
    (occO P A N reg o).length = (Expr.occ F o.a o.e).length := by
  unfold occO Expr.occ
  exact occK_length P A N reg _ o F false

end Lemma.Link.RoomQ
