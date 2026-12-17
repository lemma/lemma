module
public import Proofs.Heap.NumericIndex
public import Proofs.Math.NumericTraversal

/-! The interval vector and the node-to-position index grow in lockstep. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.NumericStorage
open Ir.NumericGraph

/-- The enclosure is indexed by the returned handle, including on an intern hit. -/
def Enclosed (vs : List ℝ) (i : Usize) (b : Bounds) : Prop :=
  ∃ x, vs[i.val]? = some x ∧ b.enclose x

abbrev Interval := math.rationals.Rational × math.rationals.Rational

def intervalValue (pair : Interval) : Bounds :=
  ⟨Rational.value pair.1, Rational.value pair.2⟩

def cacheKey (id : Usize) : Result Key := ok (id, 0#usize, 0#usize)

structure RangeCache (vs : List ℝ) (done : Finset Nat) (ids : List Usize)
    (ranges : List Interval) (t : eval.table.KeyTable) : Prop where
  index : Indexed cacheKey ids t
  count : ids.length = done.card
  size : ranges.length = ids.length
  stored : ∀ i : Usize, i ∈ ids ↔ i.val ∈ done
  sound : ∀ (j : Nat) (i : Usize), ids[j]? = some i → ∃ pair, ranges[j]? = some pair ∧
    Rational.Valid pair.1 ∧ Rational.Valid pair.2 ∧ Enclosed vs i (intervalValue pair)

variable {vs : List ℝ} {done : Finset Nat} {ids : List Usize}
  {ranges : List Interval} {t : eval.table.KeyTable}

theorem RangeCache.empty (vs : List ℝ) :
    eval.table.KeyTable.new ⦃ r => RangeCache vs ∅ [] [] r ⦄ := by
  obtain ⟨r, hr, index⟩ := spec_imp_exists (Indexed.empty cacheKey)
  rw [hr, spec_ok]
  exact ⟨index,rfl,rfl,by simp,by simp⟩

theorem RangeCache.lookup (cache : RangeCache vs done ids ranges t) (i : Usize) :
    eval.table.KeyTable.get t (i, 0#usize, 0#usize) ⦃ result => match result with
      | none => i.val ∉ done ∧ ∀ e ∈ t.entries.val, e.key ≠ (i, 0#usize, 0#usize)
      | some j => i.val ∈ done ∧ ∃ pair, ranges[j.val]? = some pair ∧
          Rational.Valid pair.1 ∧ Rational.Valid pair.2 ∧ Enclosed vs i (intervalValue pair) ⦄ := by
  have inj : ∀ a b k, cacheKey a = ok k → cacheKey b = ok k → a = b := by
    intro a b k ha hb
    exact (Prod.mk.inj (Result.ok_injective (ha.trans hb.symm))).1
  obtain ⟨result,call,pos⟩ := spec_imp_exists (cache.index.lookup (n := i) inj rfl)
  rw [call, spec_ok]
  cases result with
  | none => exact ⟨mt (cache.stored i).mpr pos.1,pos.2⟩
  | some j => exact ⟨(cache.stored i).mp (List.mem_of_getElem? pos),cache.sound j.val i pos⟩

theorem RangeCache.append (cache : RangeCache vs done ids ranges t)
    {i next : Usize} (fresh : i.val ∉ done) (slot : next.val = ranges.length)
    (room : ranges.length + 1 ≤ Usize.max) {pair : Interval}
    (lo : Rational.Valid pair.1) (hi : Rational.Valid pair.2)
    (bound : Enclosed vs i (intervalValue pair)) :
    eval.table.KeyTable.insert t (i, 0#usize, 0#usize) next ⦃ r =>
      r.1 = true ∧ RangeCache vs (insert i.val done) (ids ++ [i]) (ranges ++ [pair]) r.2 ⦄ := by
  have absent : ∀ e ∈ t.entries.val, e.key ≠ (i, 0#usize, 0#usize) := by
    intro e mem eq
    obtain ⟨j,pos,key⟩ := cache.index.sound e mem
    rw [eq] at key
    have same : j = i := (Prod.mk.inj (Result.ok_injective key)).1
    subst j
    exact fresh ((cache.stored i).mp (List.mem_of_getElem? pos))
  obtain ⟨r,call,added,index⟩ := spec_imp_exists
    (cache.index.append (n := i) rfl (slot.trans cache.size) absent (by rwa [← cache.size]))
  rw [call,spec_ok]
  refine ⟨added,index,by simp [cache.count,Finset.card_insert_of_notMem fresh],
    by simp [cache.size],?_,?_⟩
  · intro j
    simp only [List.mem_append,List.mem_singleton,cache.stored,Finset.mem_insert]
    exact or_comm.trans (or_congr (Iff.intro (by rintro rfl; rfl) UScalar.eq_of_val_eq) Iff.rfl)
  · intro j a pos
    by_cases earlier : j < ids.length
    · rw [List.getElem?_append_left earlier] at pos
      rw [List.getElem?_append_left (by rwa [cache.size] : j < ranges.length)]
      exact cache.sound j a pos
    · have lt := (List.getElem?_eq_some_iff.mp pos).choose
      simp only [List.length_append,List.length_singleton] at lt
      have eq : j = ids.length := by omega
      subst j
      simp at pos
      subst a
      exact ⟨pair,by rw [← cache.size]; simp,lo,hi,bound⟩

theorem RangeCache.operand (cache : RangeCache vs done ids ranges t)
    {g : Graph} {root k parent w} {n : Node}
    (trace : Traversal.Prefix g root k done ((parent,true) :: w))
    (valid : Denotes g vs) (node : g[parent]? = some n) {i : Usize}
    (child : i.val ∈ n.children) :
    eval.table.KeyTable.get t (i, 0#usize, 0#usize) ⦃ r =>
      ∃ j pair, r = some j ∧ ranges[j.val]? = some pair ∧
        Rational.Valid pair.1 ∧ Rational.Valid pair.2 ∧ Enclosed vs i (intervalValue pair) ⦄ := by
  refine spec_mono (cache.lookup i) ?_
  intro r found
  cases r with
  | none => exact absurd (trace.operands valid node _ child) found.1
  | some j =>
    obtain ⟨pair,pos,lo,hi,bound⟩ := found.2
    exact ⟨j,pair,rfl,pos,lo,hi,bound⟩

/-- Only the final write supplies the interval returned from the end of the vector. -/
theorem RangeCache.result (cache : RangeCache vs done ids ranges t)
    {g : Graph} {root k} {i : Usize}
    (trace : Traversal.Prefix g root k done [(i.val,true)]) (valid : Denotes g vs)
    {next : Usize} (slot : next.val = ranges.length)
    (room : ranges.length + 1 ≤ Usize.max) {pair : Interval}
    (lo : Rational.Valid pair.1) (hi : Rational.Valid pair.2)
    (bound : Enclosed vs i (intervalValue pair)) :
    eval.table.KeyTable.insert t (i, 0#usize, 0#usize) next ⦃ r =>
      let output := ranges ++ [pair]
      RangeCache vs (insert i.val done) (ids ++ [i]) output r.2 ∧
      0 < output.length ∧ output[output.length - 1]? = some pair ∧
      (∃ x, vs[root]? = some x ∧ (intervalValue pair).enclose x) ∧
      ∀ j, j ∈ insert i.val done ↔ Traversal.Reachable g root j ⦄ := by
  obtain ⟨eq,_,fresh⟩ := trace.last_write valid (.inr rfl)
  refine spec_mono (cache.append fresh slot room lo hi bound) ?_
  intro r inserted
  exact ⟨inserted.2,by simp,by simp,by rw [← eq]; exact bound,(trace.finish fresh).exact valid⟩

end Lemma.Link.NumericStorage
