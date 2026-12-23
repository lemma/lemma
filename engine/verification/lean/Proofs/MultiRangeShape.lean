module
public import Proofs.Steps.KeyedMarks

/-! All kept keys in a well-typed table have the same range positions. Empty ranges
are excluded from the lookup index, even if the first row contains one. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Ir

namespace Lemma.Proofs

/-- The place `k` of a key is a range that matches some scalar. -/
def kdSpanAt (kv : List Value) (k : Nat) : Bool :=
  match kv[k]? with
  | some v => kdIsSpan (kdShapeOf v)
  | none => false

theorem kd_spanAt_true {kv : List Value} {k : Nat} (h : kdSpanAt kv k = true) :
    ∃ v, kv[k]? = some v ∧ kdIsSpan (kdShapeOf v) = true := by
  unfold kdSpanAt at h
  cases hv : kv[k]? with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; exact ⟨v, rfl, h⟩

theorem kd_isSpan_range {v : Value} (h : kdIsSpan (kdShapeOf v) = true) : ∃ a b, v = .range a b := by
  cases v with
  | range a b => exact ⟨a, b, rfl⟩
  | _ =>
    rw [kd_shape_plain (fun a b h => by cases h)] at h
    split at h <;> simp [kdIsSpan] at h

theorem kd_spanAt_lt {kv : List Value} {k : Nat} (h : kdSpanAt kv k = true) : k < kv.length := by
  obtain ⟨v, hv, -⟩ := kd_spanAt_true h
  exact (List.getElem?_eq_some_iff.mp hv).1

def kdPositions (kv : List Value) := (List.range kv.length).filter (kdSpanAt kv)

def kdDeclaredRange : Value → Bool
  | .range .. => true
  | _ => false

def kdIntervalsOf (rl : List (Instance × List Value)) :=
  (List.range (kdKeyOf rl 0).length).filter (fun k => kdDeclaredRange (kdPart rl k 0))

theorem kd_declared {v : Value} {p : KeyPart} (hv : KeyPartOk v p) :
    kdDeclaredRange v = true ↔ p.IsRange := by
  cases p with
  | plain t | range t =>
    cases t <;> cases v <;> simp [KeyPartOk, Part.elem, Value.OfElem, kdDeclaredRange,
      KeyPart.IsRange] at hv ⊢

theorem kd_positions {rl : List (Instance × List Value)} (shape : RowsKeyParts rl)
    {m : Nat} (hm : KdKept rl m) :
    kdPositions (kdKeyOf rl m) = kdIntervalsOf rl := by
  obtain ⟨parts,typed⟩ := shape
  have ht (i : Nat) (hi : i < rl.length) : List.Forall₂ KeyPartOk (kdKeyOf rl i) parts := by
    simpa [kdKeyOf,hi] using typed rl[i] (List.getElem_mem hi)
  have a := ht m hm.1
  have b := ht 0 (Nat.zero_lt_of_lt hm.1)
  unfold kdPositions kdIntervalsOf
  rw [← a.length_eq.trans b.length_eq.symm]
  apply List.filter_congr
  intro k hk
  have h := List.mem_range.mp hk
  have h0 := h.trans_eq (a.length_eq.trans b.length_eq.symm)
  obtain ⟨hp,ha⟩ := kd_forall₂_getElem a h
  obtain ⟨_,hb⟩ := kd_forall₂_getElem b h0
  rw [Bool.eq_iff_iff]
  simp only [kdSpanAt,List.getElem?_eq_getElem h,kdPart,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h0,Option.getD_some,kd_declared hb,← kd_declared ha]
  have ok := hm.2 _ (List.getElem_mem h)
  cases eq : kdShapeOf (kdKeyOf rl m)[k] with
  | never => exact False.elim (ok eq)
  | span lo hi =>
    obtain ⟨l,r,hv,_,_⟩ := (kd_shape_span eq).2
    rw [hv]
    exact Iff.rfl
  | point s =>
    have hp := kd_shape_point eq
    cases hv : (kdKeyOf rl m)[k] <;> simp [kdIsSpan,kdDeclaredRange,hv,kd_scOf_range] at hp ⊢

end Lemma.Proofs
