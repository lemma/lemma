module
public import Proofs.Steps.KeyedOverlap
public import Specification.Ir.Meaning

@[expose] public section

namespace Lemma.Ir

open Lemma.Proofs

theorem scalar_eq_of_order {x y : Value} (h : opCmp x y = some .eq) :
    ∃ a b, scOf x = some a ∧ scOf y = some b ∧ scalarKey a = scalarKey b := by
  unfold opCmp at h
  cases hx : scOf x <;> cases hy : scOf y <;> simp [hx,hy] at h
  exact ⟨_,_,rfl,rfl,kd_sc_cmp_eq.mp h⟩

theorem order_congr {x y a b : Value} (h : opCmp x y = some .eq)
    (k : opCmp a b = some .eq) : opCmp x a = opCmp y b := by
  obtain ⟨u,v,hu,hv,eq⟩ := scalar_eq_of_order h
  obtain ⟨p,q,hp,hq,eq'⟩ := scalar_eq_of_order k
  simp [opCmp,hu,hv,hp,hq,← scalarKey_cmp,eq,eq']

theorem part_matches_congr {a b : Sc} (h : a.cmp b = some .eq) (key : Value) :
    partMatches key a ↔ partMatches key b := by
  cases key <;> simp only [partMatches,← scalarKey_cmp,kd_sc_cmp_eq.mp h]

theorem lookup_matches_congr {xs ys : List Sc}
    (h : List.Forall₂ (fun x y => x.cmp y = some .eq) xs ys) (key : List Value) :
    List.Forall₂ partMatches key xs ↔ List.Forall₂ partMatches key ys := by
  induction h generalizing key with
  | nil => rfl
  | cons h _ ih =>
    cases key with
    | nil => simp
    | cons k ks => simp [part_matches_congr h k,ih ks]

theorem point_keys_conflict {x y : Value} (h : opCmp x y = some .eq) :
    Conflict [x] [y] := by
  obtain ⟨u,v,hx,hy,e⟩ := scalar_eq_of_order h
  have point : ∀ (z : Value) (s : Sc), scOf z = some s → partMatches z s := by
    intro z s hz
    cases z <;> first | exact ⟨s,hz,kd_sc_cmp_self s⟩ | simp [scOf,view] at hz
  exact ⟨[v],.cons ((part_matches_congr (kd_sc_cmp_eq.mpr e) x).mp (point x u hx)) .nil,
    .cons (point y v hy) .nil⟩

theorem equal_keys_conflict {xs ys : List Value}
    (keys : List.Forall₂ (fun x y => opCmp x y = some .eq) xs ys) : Conflict xs ys := by
  apply kd_conflict_iff.mpr
  induction keys with
  | nil => exact .nil
  | cons h _ ih =>
    have c := kd_conflict_iff.mp (point_keys_conflict h)
    cases c with
    | cons hpart _ => exact .cons hpart ih

private def SameRow (a b : Value × Thunk) : Prop :=
  opCmp a.1 b.1 = some .eq ∧ a.2 = b.2

private theorem insert_congr (d : Bool) {x y : Value × Thunk} (he : SameRow x y)
    {xs ys} (rows : List.Forall₂ SameRow xs ys) :
    List.Forall₂ SameRow (insertStable d x xs) (insertStable d y ys) := by
  induction rows with
  | nil => exact .cons he .nil
  | cons h t ih =>
    rw [insertStable,insertStable,order_congr h.1 he.1]
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> split
    all_goals first | exact .cons h ih | exact .cons he (.cons h t)

private theorem sort_congr (d : Bool) {xs ys : List Value}
    (keys : List.Forall₂ (fun x y => opCmp x y = some .eq) xs ys)
    (ts : List Thunk) {a b} (rows : List.Forall₂ SameRow a b) :
    List.Forall₂ SameRow
      ((xs.zip ts).foldl (fun acc x => insertStable d x acc) a)
      ((ys.zip ts).foldl (fun acc x => insertStable d x acc) b) := by
  induction keys generalizing ts a b with
  | nil => exact rows
  | cons h _ ih =>
    cases ts with
    | nil => exact rows
    | cons t ts =>
      apply ih ts
      exact insert_congr d (by exact ⟨h,rfl⟩) rows

/-- Replacing any keys by equal exact values preserves the whole row order. -/
theorem sortThunks_congr (d : Bool) (ts : List Thunk) {xs ys : List Value}
    (keys : List.Forall₂ (fun x y => opCmp x y = some .eq) xs ys) :
    sortThunks d ts xs = sortThunks d ts ys := by
  have same : ∀ {a b}, List.Forall₂ SameRow a b →
      List.map Prod.snd a = List.map Prod.snd b := by
    intro a b h
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,h.2,ih]
  exact same (sort_congr d keys ts .nil)

end Lemma.Ir
