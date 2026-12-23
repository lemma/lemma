module
public import Specification.Ir.ListRestorationKeys
public import Proofs.QueryDecide
public import Proofs.Steps.KeyedOverlap
public import Proofs.Steps.KeyedMarks

@[expose] public section

namespace Lemma.Ir.Composite

open Lemma.Proofs

theorem intersects_iff (a b : Value) :
    intersects a b = true ↔ PartsConflict a b := by
  unfold intersects
  rw [Decide.placeMatches_top _ (by simp)]
  simp [PartsConflict]

theorem checkParts_iff {α : Type} {test : Value → α → Bool} {R : Value → α → Prop}
    (correct : ∀ a b, test a b = true ↔ R a b) (xs : List Value) (ys : List α) :
    checkParts test xs ys = true ↔ List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [checkParts]
  | cons x xs ih => cases ys <;> simp [checkParts, correct, ih]

theorem Covers.keep {α : Type} {test : Value → α → Bool} {R : Value → α → Prop}
    {dims : List Nat} {probe : List α} {rows candidates : List Row}
    (index : Covers test dims probe rows candidates)
    (correct : ∀ a b, test a b = true ↔ R a b)
    {r : Row} (mem : r ∈ rows) (matchesAll : List.Forall₂ R r.2 probe) :
    r ∈ candidates := by
  obtain ⟨len, all⟩ := List.forall₂_iff_get.mp matchesAll
  exact index.2 r mem len fun i _ h k => (correct _ _).mpr (all i h k)

theorem conflicts_eq (rows : List Row) (bucket : Nat → List Row) (dims : List Nat)
    (index : ∀ r ∈ rows.zipIdx, Covers intersects dims r.1.2 (rows.eraseIdx r.2) (bucket r.2)) :
    conflicts rows bucket = conflictKeys rows := by
  unfold conflicts conflictKeys
  apply List.filterMap_congr
  intro r hr
  have cov := index r hr
  have eq : (bucket r.2).any (fun s => checkParts intersects s.2 r.1.2) = true ↔
      ∃ s ∈ rows.eraseIdx r.2, Conflict r.1.2 s.2 := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨s, hs, h⟩
      exact ⟨s, cov.1 hs, kd_conflict_symm
        (kd_conflict_iff.mpr ((checkParts_iff intersects_iff _ _).mp h))⟩
    · rintro ⟨s, hs, h⟩
      have all := kd_conflict_iff.mp (kd_conflict_symm h)
      exact ⟨s, cov.keep intersects_iff hs all, (checkParts_iff intersects_iff _ _).mpr all⟩
  split <;> split <;> first | rfl | solve_by_elim [eq.mp, eq.mpr]

theorem matching_unique {rows : List Row} (distinct : Distinct rows)
    {a b : Row} {ks : List Sc} (ha : a ∈ rows) (hb : b ∈ rows)
    (ma : List.Forall₂ partMatches a.2 ks) (mb : List.Forall₂ partMatches b.2 ks) :
    a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have dis := List.pairwise_iff_getElem.mp distinct
  rcases lt_trichotomy i j with lt | eq | gt
  · exact False.elim (dis i j hi hj lt ⟨ks, ma, mb⟩)
  · subst j
    rfl
  · exact False.elim (dis j i hj hi gt ⟨ks, mb, ma⟩)

theorem lookup_eq (c : Ctx) (Φ : Frame) (vs : List Value) (rows : List Row)
    (bucket : List Sc → List Row) (dims : List Nat) (distinct : Distinct rows)
    (index : ∀ ks, Covers partMatchesB dims ks rows (bucket ks)) :
    lookup c Φ vs bucket = lookupOut c Φ (.keyed rows :: vs) := by
  unfold lookup
  rw [lookupOut]
  cases vs.mapM scOf with
  | none => rfl
  | some ks =>
    simp only [Option.map_some]
    split
    · rename_i r found
      have mem := (index ks).1 (List.mem_of_find?_eq_some found)
      have check : checkParts partMatchesB r.2 ks = true := by have ok := List.find?_some found; exact ok
      have all := (checkParts_iff Decide.partMatchesB_iff _ _).mp check
      split
      · rename_i h
        obtain ⟨key, hm, hk⟩ := h.choose_spec
        rw [matching_unique distinct mem hm all hk]
      · rename_i h
        exact False.elim (h ⟨r.1, r.2, mem, all⟩)
    · rename_i miss
      split
      · rename_i h
        obtain ⟨i, key, hm, hk⟩ := h
        exact False.elim (List.find?_eq_none.mp miss (i, key)
          ((index ks).keep Decide.partMatchesB_iff hm hk)
          ((checkParts_iff Decide.partMatchesB_iff _ _).mpr hk))
      · rfl

/-- For either operation all diagnostics are in the original row order,
including empty intervals before overlaps. A successful index retains the
original rows for enumeration. -/
theorem keyed_eq (c : Ctx) (Φ : Frame) (vs : List Value) (rows : List Row)
    (parsed : c.prog.parseRows vs.length vs = some rows)
    (bucket : Nat → List Row) (dims : List Nat)
    (index : ∀ r ∈ rows.zipIdx, Covers intersects dims r.1.2 (rows.eraseIdx r.2) (bucket r.2))
    (build : Bool) :
    keyedOut c Φ build vs =
      if !(emptyParts rows).isEmpty || (build && !(conflicts rows bucket).isEmpty) then
        c.raiseAll Φ ((emptyParts rows).map .keyContainsValue ++
          (if build then (conflicts rows bucket).map .keysDistinct else []))
      else if (conflicts rows bucket).isEmpty then
        some (if build then .val (.keyed rows) else .val (.bool true))
      else some (.val (.bool false)) := by
  classical
  rw [keyedOut, parsed, Option.bind_some, conflicts_eq rows bucket dims index]
  simp [kd_distinct_iff]

theorem dimensions_valid {ps : List KeyPart} {i : Nat} (hi : i ∈ dimensions ps) :
    i < ps.length := by
  have pos : ∀ p ∈ ps.zipIdx, p.2 < ps.length := by
    rintro ⟨a,j⟩ h
    exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp h)).choose
  rcases List.mem_append.mp hi with h | h
  · obtain ⟨⟨a,j⟩, hm, eq⟩ := List.mem_filterMap.mp h
    cases a with
    | plain => cases eq; exact pos _ hm
    | range => contradiction
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
    exact pos _ (List.mem_of_find?_eq_some hp)

/-- Correctness of the exact bucket plus interval pruning. -/
theorem bucket_covers {α : Type} (test : Value → α → Bool) (ps : List KeyPart)
    (probe : List α) (rows : List Row) (arity : probe.length = ps.length) :
    Covers test (dimensions ps) probe rows (bucketRows test (dimensions ps) probe rows) := by
  refine ⟨fun _ h => (List.mem_filter.mp h).1, ?_⟩
  intro r hr len ok
  refine List.mem_filter.mpr ⟨hr, List.all_eq_true.mpr ?_⟩
  intro i hi
  have h := dimensions_valid hi
  have left : i < r.2.length := by omega
  have right : i < probe.length := by omega
  rw [List.getElem?_eq_getElem left, List.getElem?_eq_getElem right]
  exact ok i hi left right

/-- Table and key expressions are read in source order. A violation in
any probe operand bypasses the index and keeps the ordinary strict merge. -/
theorem lookup_step {c : Ctx} {M : Memo} {Φ : Frame} {t : Expr} {ks : List Expr}
    {rows : List Row} {os : List Outcome} {o : Outcome}
    (bucket : List Sc → List Row) (dims : List Nat) (distinct : Distinct rows)
    (index : ∀ probe, Covers partMatchesB dims probe rows (bucket probe))
    (table : M ⟨Φ, t⟩ = some (.val (.keyed rows)))
    (args : Gets M (ks.map fun e => ⟨Φ, e⟩) os)
    (result : strict os (fun vs => lookup c Φ vs bucket) = some o) :
    Step c M ⟨Φ, .lookup t ks⟩ ((⟨Φ, t⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩) o := by
  apply Step.lookup (.cons table args)
  simp only [strict, lookup_eq c Φ _ rows bucket dims distinct index] at result
  simp only [strict, List.all_cons, Outcome.IsVal, Bool.true_and,
    List.mapM_cons, Outcome.value?, Outcome.combined,
    List.flatMap_cons, Outcome.sources, List.nil_append]
  cases h : os.mapM Outcome.value? <;> simp [h, Outcome.combined] at result ⊢ <;> exact result

end Lemma.Ir.Composite

namespace Lemma.Ir.Composite

/-- A probe with the wrong number of operands has no full match. Thus
the same shape-specific bucket also works before the arity check. -/
theorem shaped_covers {α : Type} (test : Value → α → Bool) (ps : List KeyPart)
    (probe : List α) (rows : List Row)
    (shape : ∀ r ∈ rows, List.Forall₂ KeyPartOk r.2 ps) :
    Covers test (dimensions ps) probe rows (bucketRows test (dimensions ps) probe rows) := by
  refine ⟨fun _ h => (List.mem_filter.mp h).1, ?_⟩
  intro r hr eq
  have arity := eq.symm.trans (shape r hr).length_eq
  exact (bucket_covers test ps probe rows arity).2 r hr eq

/-- The order of matching candidates may be reversed by a search
starting at the last interval whose lower bound is within the probe. -/
theorem lookup_shaped (c : Ctx) (Φ : Frame) (vs : List Value) (rows : List Row)
    (ps : List KeyPart) (shape : ∀ r ∈ rows, List.Forall₂ KeyPartOk r.2 ps)
    (distinct : Distinct rows) :
    lookup c Φ vs (fun keys => (bucketRows partMatchesB (dimensions ps) keys rows).reverse) =
      lookupOut c Φ (.keyed rows :: vs) := by
  apply lookup_eq c Φ vs rows _ (dimensions ps) distinct
  intro ks
  have covers := shaped_covers partMatchesB ps ks rows shape
  exact ⟨fun _ h => covers.1 (List.mem_reverse.mp h),
    fun r hr len ok => List.mem_reverse.mpr (covers.2 r hr len ok)⟩

end Lemma.Ir.Composite
