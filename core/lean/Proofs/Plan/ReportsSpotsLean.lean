module
public import Specification.Link.Plan
public import Proofs.Plan.ReportsLean

/-! The spots of a program as lists: the members by first label, and the sizes by measure and name,
each once, in the order that `plan::spots` pushes them. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

/-! ## The members -/

/-- The spot of the member at the place `i` of a definition: the spot of its label when it is the
first with that label. -/
def memberStep (d : Nat) (D : Definition) (i : Nat) : Option Spot :=
  (D.members[i]?).bind fun x =>
    if D.members.findIdx? (fun y => decide (y.label = x.label)) = some i then
      some (Spot.member d x.label)
    else none

/-- The spots of the members of the first `m` places of a definition. -/
def memberSpotsL (d : Nat) (D : Definition) (m : Nat) : List Spot :=
  (List.range m).filterMap (memberStep d D)

theorem memberSpotsL_succ (d : Nat) (D : Definition) (m : Nat) :
    memberSpotsL d D (m + 1) = memberSpotsL d D m ++ (memberStep d D m).toList := by
  unfold memberSpotsL
  rw [List.range_succ, List.filterMap_append]
  cases h : memberStep d D m <;> simp [List.filterMap, h]

theorem memberSpotsL_nodup (d : Nat) (D : Definition) (m : Nat) :
    (memberSpotsL d D m).Nodup := by
  unfold memberSpotsL
  apply List.Nodup.filterMap _ (List.nodup_range)
  intro a a' b ha ha'
  rw [Option.mem_def] at ha ha'
  unfold memberStep at ha ha'
  simp only [Option.bind_eq_some_iff] at ha ha'
  obtain ⟨x, hx, hb⟩ := ha
  obtain ⟨x', hx', hb'⟩ := ha'
  split at hb <;> simp at hb
  split at hb' <;> simp at hb'
  rename_i h1 h2
  have : x.label = x'.label := by
    rw [← hb'] at hb
    simpa using hb
  rw [← this] at h2
  rw [h1] at h2
  exact Option.some.inj h2

theorem memberSpotsL_mem (d : Nat) (D : Definition) (l : Nat) :
    Spot.member d l ∈ memberSpotsL d D D.members.length ↔ ∃ x ∈ D.members, x.label = l := by
  unfold memberSpotsL
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, -, h⟩
    unfold memberStep at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h <;> simp at h
    exact ⟨x, List.mem_of_getElem? hx, h⟩
  · rintro ⟨x, hx, rfl⟩
    have hf : (D.members.findIdx? (fun y => decide (y.label = x.label))).isSome := by
      rw [List.findIdx?_isSome]
      exact List.any_eq_true.mpr ⟨x, hx, by simp⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hf
    obtain ⟨hjl, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    refine ⟨j, List.mem_range.mpr hjl, ?_⟩
    unfold memberStep
    have hxj : D.members[j]? = some D.members[j] := List.getElem?_eq_getElem hjl
    have hl : D.members[j].label = x.label := by simpa using hp
    simp only [hxj, Option.bind_some, hl]
    simp [hj]

/-! ## The sizes -/

/-- The measure and the name of every unit of a table. -/
def tablePairs (t : Table) : List (Nat × Nat) := t.rows.map fun r => (t.measure, r.name)

/-- A pair is kept the first time it is seen. -/
def ddStep (seen : List (Nat × Nat)) (x : Nat × Nat) : List (Nat × Nat) :=
  if x ∈ seen then seen else seen ++ [x]

theorem ddFold_nodup (l seen : List (Nat × Nat)) (h : seen.Nodup) :
    (l.foldl ddStep seen).Nodup := by
  induction l generalizing seen with
  | nil => exact h
  | cons x l ih =>
    apply ih
    unfold ddStep
    split
    · exact h
    · rename_i hx
      exact List.nodup_append.mpr ⟨h, List.nodup_singleton _, fun a ha b hb hab => by
        rw [List.mem_singleton] at hb; subst hb; subst hab; exact hx ha⟩

theorem ddFold_mem (l seen : List (Nat × Nat)) (y : Nat × Nat) :
    y ∈ l.foldl ddStep seen ↔ y ∈ seen ∨ y ∈ l := by
  induction l generalizing seen with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, ddStep, List.mem_cons]
    by_cases hx : x ∈ seen
    · simp only [hx, ↓reduceIte]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inl (h ▸ hx)
        · exact Or.inr h
    · simp only [hx, ↓reduceIte, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem ddFold_length_le (l seen : List (Nat × Nat)) :
    (l.foldl ddStep seen).length ≤ seen.length + l.length := by
  induction l generalizing seen with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih _).trans ?_
    unfold ddStep
    split <;> simp
    omega

/-- The pairs of measure and name of the units of the tables, each once, in order. -/
def sizePairs (ts : List Table) : List (Nat × Nat) := (ts.flatMap tablePairs).foldl ddStep []

theorem sizePairs_nodup (ts : List Table) : (sizePairs ts).Nodup :=
  ddFold_nodup _ _ List.nodup_nil

theorem sizePairs_mem (ts : List Table) (m u : Nat) :
    (m, u) ∈ sizePairs ts ↔ ∃ t ∈ ts, t.measure = m ∧ ∃ r ∈ t.rows, r.name = u := by
  unfold sizePairs
  rw [ddFold_mem]
  simp only [List.not_mem_nil, false_or, List.mem_flatMap, tablePairs, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, r, hr, h1, h2⟩
    exact ⟨t, ht, h1, r, hr, h2⟩
  · rintro ⟨t, ht, h1, r, hr, h2⟩
    exact ⟨t, ht, r, hr, h1, h2⟩

end Lemma.Link
