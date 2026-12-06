module
public import Proofs.Stability

/-! Theorem 4, provenance, the lists of sources: the laws of `Sources.dedup` that the order of the
sources of a violation rests on. -/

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

/-! ## The sources that a strict operator gives -/

theorem Sources.dedup_nil : Sources.dedup [] = [] := rfl

theorem Sources.dedup_eq_nil {L : List Source} (h : Sources.dedup L = []) : L = [] := by
  by_contra hne
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  have := Sources.mem_dedup.mpr hx
  rw [h] at this
  exact absurd this List.not_mem_nil

theorem Sources.dedup_append_right (A B : List Source) :
    Sources.dedup (A ++ Sources.dedup B) = Sources.dedup (A ++ B) := by
  show (A ++ Sources.dedup B).foldl Sources.step [] = (A ++ B).foldl Sources.step []
  rw [List.foldl_append, List.foldl_append, Sources.foldl_dedup]

theorem Sources.dedup_append_left (A B : List Source) :
    Sources.dedup (Sources.dedup A ++ B) = Sources.dedup (A ++ B) := by
  show (Sources.dedup A ++ B).foldl Sources.step [] = (A ++ B).foldl Sources.step []
  rw [List.foldl_append, List.foldl_append, Sources.foldl_dedup]

end Lemma.Ir
