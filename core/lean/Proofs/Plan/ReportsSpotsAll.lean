module
public import Specification.Link.Plan
public import Proofs.Plan.ReportsSpots

/-! All the spots of a program, as a list: each once, in the order that `plan::spots` pushes them. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

/-- The spots of a definition: itself, its members and its sizes. -/
def defSpots (d : Nat) (D : Definition) : List Spot :=
  [Spot.definition d] ++ memberSpotsL d D D.members.length ++ sizeSpotsOf d (sizePairs D.tables)

/-- What a definition adds to the number of spots, at most. -/
def spotCount (D : Definition) : Nat := 1 + D.members.length + (D.tables.flatMap tablePairs).length

def defSpotsAt (P : Program) (d : Nat) : List Spot :=
  (P.definitions[d]?).elim [] (defSpots d)

def spotCountAt (P : Program) (d : Nat) : Nat :=
  (P.definitions[d]?).elim 0 spotCount

def defsSpotsL (P : Program) (n : Nat) : List Spot := (List.range n).flatMap (defSpotsAt P)

/-- Every spot of a program, each once. -/
def spotsL (P : Program) : List Spot :=
  [Spot.program] ++ (List.range P.measures.length).map Spot.measure ++
    defsSpotsL P P.definitions.length

theorem defsSpotsL_succ (P : Program) (n : Nat) :
    defsSpotsL P (n + 1) = defsSpotsL P n ++ defSpotsAt P n := by
  unfold defsSpotsL
  rw [List.range_succ, List.flatMap_append]
  simp

theorem memberSpotsL_length_le (d : Nat) (D : Definition) (m : Nat) :
    (memberSpotsL d D m).length ≤ m := by
  unfold memberSpotsL
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem defSpots_length_le (d : Nat) (D : Definition) : (defSpots d D).length ≤ spotCount D := by
  unfold defSpots spotCount sizeSpotsOf
  have h1 := memberSpotsL_length_le d D D.members.length
  have h2 : (sizePairs D.tables).length ≤ (D.tables.flatMap tablePairs).length := by
    have := ddFold_length_le (D.tables.flatMap tablePairs) []
    simpa [sizePairs] using this
  simp only [List.length_append, List.length_singleton, List.length_map]
  omega

theorem defsSpotsL_length_le (P : Program) (n : Nat) :
    (defsSpotsL P n).length ≤ ((List.range n).map (spotCountAt P)).sum := by
  induction n with
  | zero => simp [defsSpotsL]
  | succ n ih =>
    rw [defsSpotsL_succ, List.length_append, List.range_succ, List.map_append, List.sum_append]
    have : (defSpotsAt P n).length ≤ spotCountAt P n := by
      unfold defSpotsAt spotCountAt
      cases P.definitions[n]? with
      | none => simp
      | some D => exact defSpots_length_le n D
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- The definition that a spot is of. -/
def spotDef : Spot → Option Nat
  | .definition d => some d
  | .member d _ => some d
  | .size d _ _ => some d
  | _ => none

theorem defSpots_defOf (d : Nat) (D : Definition) : ∀ s ∈ defSpots d D, spotDef s = some d := by
  intro s hs
  unfold defSpots sizeSpotsOf at hs
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at hs
  rcases hs with (rfl | hs) | ⟨p, -, rfl⟩
  · rfl
  · unfold memberSpotsL at hs
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hs
    unfold memberStep at hi
    simp only [Option.bind_eq_some_iff] at hi
    obtain ⟨x, -, hx⟩ := hi
    split at hx <;> simp at hx
    subst hx; rfl
  · rfl

theorem defSpots_nodup (d : Nat) (D : Definition) : (defSpots d D).Nodup := by
  unfold defSpots sizeSpotsOf
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_singleton _,
    memberSpotsL_nodup d D _, ?_⟩, ?_, ?_⟩
  · intro a ha b hb hab
    subst hab
    rw [List.mem_singleton] at ha
    subst ha
    unfold memberSpotsL at hb
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hb
    unfold memberStep at hi
    simp only [Option.bind_eq_some_iff] at hi
    obtain ⟨x, -, hx⟩ := hi
    split at hx <;> simp at hx
  · refine (List.Nodup.map_on ?_ (sizePairs_nodup D.tables))
    intro p _ q _ h
    simp only [Spot.size.injEq, true_and] at h
    exact Prod.ext h.1 h.2
  · intro a ha b hb hab
    subst hab
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hb
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · rw [List.mem_singleton] at ha; cases ha
    · unfold memberSpotsL at ha
      obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp ha
      unfold memberStep at hi
      simp only [Option.bind_eq_some_iff] at hi
      obtain ⟨x, -, hx⟩ := hi
      split at hx <;> simp at hx

theorem memberSpotsL_defOf (d : Nat) (D : Definition) (m : Nat) :
    ∀ s ∈ memberSpotsL d D m, ∃ l, s = Spot.member d l := by
  intro s hs
  unfold memberSpotsL at hs
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hs
  unfold memberStep at hi
  simp only [Option.bind_eq_some_iff] at hi
  obtain ⟨x, -, hx⟩ := hi
  split at hx <;> simp at hx
  exact ⟨x.label, hx.symm⟩

theorem defSpots_mem_definition (d e : Nat) (D : Definition) :
    Spot.definition e ∈ defSpots d D ↔ e = d := by
  unfold defSpots sizeSpotsOf
  simp only [List.mem_append, List.mem_singleton, Spot.definition.injEq, List.mem_map]
  constructor
  · rintro ((h | h) | ⟨p, -, h⟩)
    · exact h
    · obtain ⟨l, hl⟩ := memberSpotsL_defOf d D _ _ h; cases hl
    · cases h
  · intro h; exact Or.inl (Or.inl h)

theorem defSpots_mem_member (d e l : Nat) (D : Definition) :
    Spot.member e l ∈ defSpots d D ↔ e = d ∧ ∃ x ∈ D.members, x.label = l := by
  unfold defSpots sizeSpotsOf
  simp only [List.mem_append, List.mem_singleton, List.mem_map]
  constructor
  · rintro ((h | h) | ⟨p, -, h⟩)
    · cases h
    · obtain ⟨l', hl⟩ := memberSpotsL_defOf d D _ _ h
      simp only [Spot.member.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨rfl, (memberSpotsL_mem e D l).mp h⟩
    · cases h
  · rintro ⟨rfl, h⟩
    exact Or.inl (Or.inr ((memberSpotsL_mem e D l).mpr h))

theorem defSpots_mem_size (d e m u : Nat) (D : Definition) :
    Spot.size e m u ∈ defSpots d D ↔ e = d ∧ ∃ t ∈ D.tables, t.measure = m ∧
      ∃ r ∈ t.rows, r.name = u := by
  unfold defSpots sizeSpotsOf
  simp only [List.mem_append, List.mem_singleton, List.mem_map]
  constructor
  · rintro ((h | h) | ⟨p, hp, h⟩)
    · cases h
    · obtain ⟨l', hl⟩ := memberSpotsL_defOf d D _ _ h; cases hl
    · simp only [Spot.size.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, (sizePairs_mem D.tables p.1 p.2).mp hp⟩
  · rintro ⟨rfl, h⟩
    exact Or.inr ⟨(m, u), (sizePairs_mem D.tables m u).mpr h, rfl⟩

theorem mem_defsSpotsL (P : Program) (n : Nat) (s : Spot) :
    s ∈ defsSpotsL P n ↔ ∃ q < n, ∃ D, P.definitions[q]? = some D ∧ s ∈ defSpots q D := by
  unfold defsSpotsL
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨q, hq, h⟩
    unfold defSpotsAt at h
    cases hD : P.definitions[q]? with
    | none => simp [hD] at h
    | some D => simp [hD] at h; exact ⟨q, hq, D, hD, h⟩
  · rintro ⟨q, hq, D, hD, h⟩
    exact ⟨q, hq, by unfold defSpotsAt; simp [hD, h]⟩

theorem defsSpotsL_nodup (P : Program) (n : Nat) : (defsSpotsL P n).Nodup := by
  induction n with
  | zero => simp [defsSpotsL]
  | succ n ih =>
    rw [defsSpotsL_succ]
    refine List.nodup_append.mpr ⟨ih, ?_, ?_⟩
    · unfold defSpotsAt
      cases P.definitions[n]? with
      | none => simp
      | some D => exact defSpots_nodup n D
    · intro a ha b hb hab
      subst hab
      obtain ⟨q, hq, D, hD, h1⟩ := (mem_defsSpotsL P n a).mp ha
      unfold defSpotsAt at hb
      cases hD' : P.definitions[n]? with
      | none => simp [hD'] at hb
      | some D' =>
        simp only [hD', Option.elim] at hb
        have e1 := defSpots_defOf q D a h1
        have e2 := defSpots_defOf n D' a hb
        rw [e1] at e2
        have := Option.some.inj e2
        omega

theorem spotsL_nodup (P : Program) : (spotsL P).Nodup := by
  unfold spotsL
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_singleton _,
    (List.nodup_range).map_on ?_ , ?_⟩, defsSpotsL_nodup P _, ?_⟩
  · intro a _ b _ h; exact Spot.measure.inj h
  · intro a ha b hb hab
    subst hab
    rw [List.mem_singleton] at ha
    subst ha
    obtain ⟨x, -, hx⟩ := List.mem_map.mp hb
    cases hx
  · intro a ha b hb hab
    subst hab
    obtain ⟨q, hq, D, hD, h1⟩ := (mem_defsSpotsL P _ a).mp hb
    have e1 := defSpots_defOf q D a h1
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · rw [List.mem_singleton] at ha; subst ha; simp [spotDef] at e1
    · obtain ⟨x, -, hx⟩ := List.mem_map.mp ha
      subst hx; simp [spotDef] at e1

/-- The spots of the list are those of the program. -/
theorem spotsL_mem (P : Program) (s : Spot) : s ∈ spotsL P ↔ InProg P s := by
  unfold spotsL
  cases s with
  | program => simp [InProg]
  | measure m =>
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range, InProg]
    constructor
    · rintro ((h | ⟨x, hx, h⟩) | h)
      · cases h
      · cases h; exact hx
      · obtain ⟨q, -, D, -, h⟩ := (mem_defsSpotsL P _ _).mp h
        have := defSpots_defOf q D _ h
        simp [spotDef] at this
    · intro h; exact Or.inl (Or.inr ⟨m, h, rfl⟩)
  | definition d =>
    constructor
    · intro h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · cases h
      · obtain ⟨x, -, hx⟩ := List.mem_map.mp h; cases hx
      · obtain ⟨q, hq, D, hD, h⟩ := (mem_defsSpotsL P _ _).mp h
        have := (defSpots_mem_definition q d D).mp h
        subst this
        exact hq
    · intro h
      have hq : d < P.definitions.length := h
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[d]? = some D := ⟨P.definitions[d], by simp [hq]⟩
      exact List.mem_append_right _ ((mem_defsSpotsL P _ _).mpr
        ⟨d, hq, D, hD, (defSpots_mem_definition d d D).mpr rfl⟩)
  | member d l =>
    constructor
    · intro h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · cases h
      · obtain ⟨x, -, hx⟩ := List.mem_map.mp h; cases hx
      · obtain ⟨q, hq, D, hD, h⟩ := (mem_defsSpotsL P _ _).mp h
        obtain ⟨rfl, hx⟩ := (defSpots_mem_member q d l D).mp h
        refine ⟨D, hD, ?_⟩
        obtain ⟨x, hx, hxl⟩ := hx
        unfold Definition.member
        cases h : D.members.find? (fun m => decide (m.label = l)) with
        | none => exact absurd (decide_eq_true hxl) (by simpa using List.find?_eq_none.mp h x hx)
        | some m => rfl
    · rintro ⟨D, hD, hs⟩
      have hq : d < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
      have hx : ∃ x ∈ D.members, x.label = l := by
        unfold Definition.member at hs
        rw [Option.isSome_iff_exists] at hs
        obtain ⟨m, hm⟩ := hs
        have := List.find?_some hm
        exact ⟨m, List.mem_of_find?_eq_some hm, by simpa using this⟩
      exact List.mem_append_right _ ((mem_defsSpotsL P _ _).mpr
        ⟨d, hq, D, hD, (defSpots_mem_member d d l D).mpr ⟨rfl, hx⟩⟩)
  | size d m u =>
    constructor
    · intro h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · cases h
      · obtain ⟨x, -, hx⟩ := List.mem_map.mp h; cases hx
      · obtain ⟨q, hq, D, hD, h⟩ := (mem_defsSpotsL P _ _).mp h
        obtain ⟨rfl, hx⟩ := (defSpots_mem_size q d m u D).mp h
        exact ⟨D, hD, hx⟩
    · rintro ⟨D, hD, hx⟩
      have hq : d < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
      exact List.mem_append_right _ ((mem_defsSpotsL P _ _).mpr
        ⟨d, hq, D, hD, (defSpots_mem_size d d m u D).mpr ⟨rfl, hx⟩⟩)

end Lemma.Link
