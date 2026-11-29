module
public import Proofs.Stability

/-! Theorem 4, provenance (`CORE.md` 12), the lists of sources: the laws of `Sources.dedup`,
`Sources.needed` and `Sources.mayYet` that the order of the sources of a violation rests on. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- One step of `Sources.dedup`. -/
noncomputable def Sources.step (acc : List Source) (s : Source) : List Source :=
  if s ∈ acc then acc else acc ++ [s]

theorem Sources.dedup_eq (ss : List Source) : Sources.dedup ss = ss.foldl Sources.step [] := rfl

theorem Sources.mem_foldl_step (ss acc : List Source) (x : Source) :
    x ∈ ss.foldl Sources.step acc ↔ x ∈ acc ∨ x ∈ ss :=
  Sources.mem_foldl_dedup ss acc x

theorem Sources.foldl_step_filter (p : Source → Bool) :
    ∀ (l acc : List Source), (l.foldl Sources.step acc).filter p =
      (l.filter p).foldl Sources.step (acc.filter p)
  | [], acc => by simp
  | a :: l, acc => by
    by_cases ha : a ∈ acc
    · by_cases hp : p a = true
      · have hm : a ∈ acc.filter p := List.mem_filter.mpr ⟨ha, hp⟩
        simp only [List.foldl_cons, Sources.step, ha, ↓reduceIte, List.filter_cons, hp]
        rw [Sources.foldl_step_filter p l acc]
        simp [hm]
      · have hp' : p a = false := by simpa using hp
        simp only [List.foldl_cons, Sources.step, ha, ↓reduceIte, List.filter_cons, hp']
        exact Sources.foldl_step_filter p l acc
    · by_cases hp : p a = true
      · have hm : a ∉ acc.filter p := fun h => ha (List.mem_filter.mp h).1
        simp only [List.foldl_cons, Sources.step, ha, ↓reduceIte, List.filter_cons, hp]
        rw [Sources.foldl_step_filter p l (acc ++ [a])]
        simp [hm, List.filter_append, hp]
      · have hp' : p a = false := by simpa using hp
        simp only [List.foldl_cons, Sources.step, ha, ↓reduceIte, List.filter_cons, hp']
        rw [Sources.foldl_step_filter p l (acc ++ [a])]
        simp [List.filter_append, hp']

theorem Sources.dedup_filter (p : Source → Bool) (l : List Source) :
    (Sources.dedup l).filter p = Sources.dedup (l.filter p) := by
  rw [Sources.dedup_eq, Sources.dedup_eq, Sources.foldl_step_filter]
  rfl

theorem Sources.step_foldl (B acc : List Source) (x : Source) :
    (Sources.step B x).foldl Sources.step acc = Sources.step (B.foldl Sources.step acc) x := by
  by_cases hx : x ∈ B
  · have hx' : x ∈ B.foldl Sources.step acc := (Sources.mem_foldl_step _ _ _).mpr (Or.inr hx)
    simp [Sources.step, hx, hx']
  · simp only [Sources.step, hx, ↓reduceIte, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem Sources.foldl_foldl :
    ∀ (L B acc : List Source), (L.foldl Sources.step B).foldl Sources.step acc =
      L.foldl Sources.step (B.foldl Sources.step acc)
  | [], B, acc => rfl
  | x :: L, B, acc => by
    simp only [List.foldl_cons]
    rw [Sources.foldl_foldl L (Sources.step B x) acc, Sources.step_foldl]

theorem Sources.foldl_dedup (acc L : List Source) :
    (Sources.dedup L).foldl Sources.step acc = L.foldl Sources.step acc := by
  have := Sources.foldl_foldl L [] acc
  simpa [Sources.dedup_eq] using this

theorem Sources.dedup_dedup (L : List Source) : Sources.dedup (Sources.dedup L) = Sources.dedup L :=
  Sources.foldl_dedup [] L

theorem Sources.foldl_flatMap_dedup :
    ∀ (Ls : List (List Source)) (acc : List Source),
      (Ls.flatMap Sources.dedup).foldl Sources.step acc = Ls.flatten.foldl Sources.step acc
  | [], acc => by simp
  | L :: Ls, acc => by
    simp only [List.flatMap_cons, List.flatten_cons, List.foldl_append]
    rw [Sources.foldl_dedup, Sources.foldl_flatMap_dedup Ls]

theorem Sources.dedup_flatMap_dedup (Ls : List (List Source)) :
    Sources.dedup (Ls.flatMap Sources.dedup) = Sources.dedup Ls.flatten :=
  Sources.foldl_flatMap_dedup Ls []

theorem Sources.nodup_foldl :
    ∀ (l acc : List Source), acc.Nodup → (l.foldl Sources.step acc).Nodup
  | [], acc, h => h
  | a :: l, acc, h => by
    simp only [List.foldl_cons]
    apply Sources.nodup_foldl
    unfold Sources.step
    split_ifs with ha
    · exact h
    · rw [List.nodup_append]
      refine ⟨h, List.nodup_singleton a, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact fun hxy => ha (hxy ▸ hx)

theorem Sources.nodup_dedup (l : List Source) : (Sources.dedup l).Nodup :=
  Sources.nodup_foldl l [] List.nodup_nil

theorem Sources.foldl_of_nodup :
    ∀ (l acc : List Source), (acc ++ l).Nodup → l.foldl Sources.step acc = acc ++ l
  | [], acc, _ => by simp
  | a :: l, acc, h => by
    have ha : a ∉ acc := by
      intro hm
      rw [List.nodup_append] at h
      exact h.2.2 a hm a (List.mem_cons_self ..) rfl
    simp only [List.foldl_cons, Sources.step, ha, ↓reduceIte]
    rw [Sources.foldl_of_nodup l (acc ++ [a]) (by simpa using h)]
    simp

theorem Sources.dedup_of_nodup {l : List Source} (h : l.Nodup) : Sources.dedup l = l := by
  rw [Sources.dedup_eq, Sources.foldl_of_nodup l [] (by simpa using h)]
  simp

/-! ## What `needed` and `mayYet` give -/

theorem Sources.needed_nil : Sources.needed [] = [] := by simp [Sources.needed]

theorem Sources.mayYet_nil : Sources.mayYet [] = [] := by simp [Sources.mayYet]

theorem Sources.needed_ne_nil {ss : List Source} (h : ss ≠ []) : Sources.needed ss ≠ [] := by
  unfold Sources.needed
  split_ifs with hany
  · obtain ⟨x, hx, hxf⟩ := List.any_eq_true.mp hany
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, hxf⟩)
  · exact h

theorem Sources.needed_of_pure {ss : List Source}
    (h : (∀ s ∈ ss, s.IsFinal = true) ∨ ∀ s ∈ ss, s.IsFinal = false) : Sources.needed ss = ss := by
  unfold Sources.needed
  rcases h with h | h
  · split_ifs
    · exact List.filter_eq_self.mpr h
    · rfl
  · have : ss.any Source.IsFinal = false := by
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨x, hx, hxf⟩ := List.any_eq_true.mp hany
      rw [h x hx] at hxf
      exact absurd hxf (by simp)
    simp [this]

theorem Sources.mayYet_of_pure {ss : List Source}
    (h : (∀ s ∈ ss, s.IsFinal = true) ∨ ∀ s ∈ ss, s.IsFinal = false) : Sources.mayYet ss = ss := by
  unfold Sources.mayYet
  rcases h with h | h
  · have : ss.any (fun s => !s.IsFinal) = false := by
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨x, hx, hxf⟩ := List.any_eq_true.mp hany
      rw [h x hx] at hxf
      exact absurd hxf (by simp)
    simp [this]
  · split_ifs
    · exact List.filter_eq_self.mpr (fun x hx => by simp [h x hx])
    · rfl

/-! ## The sources that a strict operator gives -/

/-- The sources that all needed give from the sources of the operands. -/
noncomputable def Sources.nd (L : List Source) : List Source := Sources.needed (Sources.dedup L)

theorem Sources.nd_nil : Sources.nd [] = [] := by
  simp [Sources.nd, Sources.dedup_eq, Sources.needed_nil]

theorem Sources.nd_eq_nil {L : List Source} (h : Sources.nd L = []) : L = [] := by
  by_contra hne
  have : Sources.dedup L ≠ [] := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.ne_nil_of_mem (Sources.mem_dedup.mpr hx)
  exact Sources.needed_ne_nil this h

theorem Sources.any_final_dedup (L : List Source) :
    (Sources.dedup L).any Source.IsFinal = L.any Source.IsFinal := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Sources.mem_dedup]

theorem Sources.nd_of_any {L : List Source} (h : L.any Source.IsFinal = true) :
    Sources.nd L = (Sources.dedup L).filter Source.IsFinal := by
  unfold Sources.nd Sources.needed
  rw [Sources.any_final_dedup, h]
  simp

theorem Sources.nd_of_not_any {L : List Source} (h : L.any Source.IsFinal = false) :
    Sources.nd L = Sources.dedup L := by
  unfold Sources.nd Sources.needed
  rw [Sources.any_final_dedup, h]
  simp

theorem Sources.filter_nd (L : List Source) :
    (Sources.nd L).filter Source.IsFinal = Sources.dedup (L.filter Source.IsFinal) := by
  by_cases h : L.any Source.IsFinal = true
  · rw [Sources.nd_of_any h, List.filter_filter, Sources.dedup_filter]
    congr 1
    apply List.filter_congr
    intro x _
    simp
  · have h' : L.any Source.IsFinal = false := by simpa using h
    rw [Sources.nd_of_not_any h', Sources.dedup_filter]

/-- A strict operator of the strict operators' outcomes gives what it gives of their operands. -/
theorem Sources.nd_flatMap_nd (Ls : List (List Source)) :
    Sources.nd (Ls.flatMap Sources.nd) = Sources.nd Ls.flatten := by
  by_cases hF : Ls.flatten.any Source.IsFinal = true
  · have hF' : (Ls.flatMap Sources.nd).any Source.IsFinal = true := by
      obtain ⟨x, hx, hxf⟩ := List.any_eq_true.mp hF
      obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
      refine List.any_eq_true.mpr ⟨x, List.mem_flatMap.mpr ⟨L, hL, ?_⟩, hxf⟩
      have hLany : L.any Source.IsFinal = true := List.any_eq_true.mpr ⟨x, hxL, hxf⟩
      rw [Sources.nd_of_any hLany]
      exact List.mem_filter.mpr ⟨Sources.mem_dedup.mpr hxL, hxf⟩
    rw [Sources.nd_of_any hF', Sources.nd_of_any hF, Sources.dedup_filter, Sources.dedup_filter,
      List.filter_flatMap]
    simp only [Sources.filter_nd]
    have h1 := Sources.dedup_flatMap_dedup (Ls.map (List.filter Source.IsFinal))
    rw [List.flatMap_map] at h1
    rw [h1, List.filter_flatten]
  · have hF' : Ls.flatten.any Source.IsFinal = false := by simpa using hF
    have hL : ∀ L ∈ Ls, L.any Source.IsFinal = false := by
      intro L hL
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨x, hx, hxf⟩ := List.any_eq_true.mp hany
      have : Ls.flatten.any Source.IsFinal = true :=
        List.any_eq_true.mpr ⟨x, List.mem_flatten.mpr ⟨L, hL, hx⟩, hxf⟩
      rw [hF'] at this
      exact absurd this (by simp)
    have hE : Ls.flatMap Sources.nd = Ls.flatMap Sources.dedup :=
      List.flatMap_congr (fun L hm => Sources.nd_of_not_any (hL L hm))
    have hF'' : (Ls.flatMap Sources.dedup).any Source.IsFinal = false := by
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨x, hx, hxf⟩ := List.any_eq_true.mp hany
      obtain ⟨L, hLm, hxL⟩ := List.mem_flatMap.mp hx
      have : Ls.flatten.any Source.IsFinal = true :=
        List.any_eq_true.mpr ⟨x, List.mem_flatten.mpr ⟨L, hLm, Sources.mem_dedup.mp hxL⟩, hxf⟩
      rw [hF'] at this
      exact absurd this (by simp)
    rw [hE, Sources.nd_of_not_any hF'', Sources.nd_of_not_any hF', Sources.dedup_flatMap_dedup]

theorem Sources.nd_singleton (a : Source) : Sources.nd [a] = [a] := by
  unfold Sources.nd
  rw [Sources.dedup_of_nodup (List.nodup_singleton a)]
  apply Sources.needed_of_pure
  cases h : a.IsFinal
  · right; simpa using h
  · left; simpa using h

theorem Sources.singletons_flatMap_nd (A : List Source) :
    (A.map fun a => [a]).flatMap Sources.nd = A := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [List.flatMap_cons, Sources.nd_singleton, ih]

theorem Sources.singletons_flatten (A : List Source) : (A.map fun a => [a]).flatten = A := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [ih]

theorem Sources.nd_append_right (A B : List Source) :
    Sources.nd (A ++ Sources.nd B) = Sources.nd (A ++ B) := by
  have h := Sources.nd_flatMap_nd ((A.map fun a => [a]) ++ [B])
  simp only [List.flatMap_append, Sources.singletons_flatMap_nd, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.flatten_append, Sources.singletons_flatten,
    List.flatten_cons, List.flatten_nil] at h
  exact h

theorem Sources.nd_append_left (A B : List Source) :
    Sources.nd (Sources.nd A ++ B) = Sources.nd (A ++ B) := by
  have h := Sources.nd_flatMap_nd ([A] ++ (B.map fun a => [a]))
  simp only [List.flatMap_append, Sources.singletons_flatMap_nd, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.flatten_append, Sources.singletons_flatten,
    List.flatten_cons, List.flatten_nil] at h
  exact h

theorem Sources.mem_nd {L : List Source} {x : Source} (h : x ∈ Sources.nd L) : x ∈ L := by
  by_cases hF : L.any Source.IsFinal = true
  · rw [Sources.nd_of_any hF] at h
    exact Sources.mem_dedup.mp (List.mem_filter.mp h).1
  · rw [Sources.nd_of_not_any (by simpa using hF)] at h
    exact Sources.mem_dedup.mp h

theorem Sources.final_mem_nd {L : List Source} {x : Source} (hx : x ∈ L) (hf : x.IsFinal = true) :
    x ∈ Sources.nd L := by
  have hF : L.any Source.IsFinal = true := List.any_eq_true.mpr ⟨x, hx, hf⟩
  rw [Sources.nd_of_any hF]
  exact List.mem_filter.mpr ⟨Sources.mem_dedup.mpr hx, hf⟩

theorem Sources.nd_all_not_final {L : List Source} (h : ∀ x ∈ L, x.IsFinal = false) :
    Sources.nd L = Sources.dedup L := by
  apply Sources.nd_of_not_any
  rw [Bool.eq_false_iff]
  intro hany
  obtain ⟨x, hx, hf⟩ := List.any_eq_true.mp hany
  rw [h x hx] at hf
  exact absurd hf (by simp)

/-- A source that is not final is among those that all needed selects, when none of the sources
is final, and then they are all. -/
theorem Sources.nd_not_final {L : List Source} {x : Source} (hx : x ∈ Sources.nd L)
    (hf : x.IsFinal = false) : ∀ y ∈ L, y.IsFinal = false := by
  by_cases hF : L.any Source.IsFinal = true
  · rw [Sources.nd_of_any hF] at hx
    have := (List.mem_filter.mp hx).2
    rw [hf] at this
    exact absurd this (by simp)
  · intro y hy
    by_contra hyf
    exact hF (List.any_eq_true.mpr ⟨y, hy, by simpa using hyf⟩)

end Lemma.Ir
