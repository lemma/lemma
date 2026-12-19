module
public import Specification.Link.Steps

/-! The lookup of a key in the request (`engine/src/core/eval/request.rs`) against `RequestRep` (package
S2). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem given_segRep_functional {s : eval.heap.Seg} {g g' : Segment} (h : SegRep s g)
    (h' : SegRep s g') : g = g' := by
  cases s <;> cases g <;> cases g' <;> simp_all [SegRep, NatRep, WordRep]
  all_goals omega

/-- A cell of the heap stands for one key. -/
theorem given_pathRep_functional {heap : eval.heap.Heap} {i : Nat} {k : Key}
    (h : PathRep heap i k) : ∀ {k' : Key}, PathRep heap i k' → k = k' := by
  induction h with
  | nil hn =>
    intro k' h'
    cases h' with
    | nil _ => rfl
    | push hp' _ _ => simp_all
  | push hc hp hs ih =>
    intro k' h'
    cases h' with
    | nil hn' => simp_all
    | push hc' hp' hs' =>
      rw [hc] at hc'
      injection hc' with hc'
      injection hc' with hp2 hs2
      subst hs2
      have := ih (by rw [hp2]; exact hp')
      rw [this, given_segRep_functional hs hs']

/-- Two ids that stand for one key are one id, on a heap that is well formed. -/
theorem given_pathRep_inj {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i j : Nat} {k : Key} (hi : PathRep heap i k)
    (hj : PathRep heap j k) : i = j :=
  hw.2.2.1 i j k hi hj

/-- `Request::first_entry` gives what the index of the request holds for the key (`firstEntry`). -/
theorem given_first_entry (rq : eval.request.Request) (key : Usize) :
    eval.request.Request.first_entry rq key ⦃ r => r.map (·.val) = firstEntry rq key.val ⦄ := by
  unfold eval.request.Request.first_entry firstEntry
  simp only [alloc.vec.Vec.len]
  split
  · have hk : key.val < rq.first.val.length := by scalar_tac
    step as ⟨i1, hi1⟩
    rw [List.getElem?_eq_getElem hk, ← hi1]
    by_cases h0 : i1.val = 0
    · have : i1 = 0#usize := UScalar.eq_of_val_eq (by simp [h0])
      simp [this]
    · have : (i1 != 0#usize) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; exact h0 (by simp [h])
      simp only [this, ↓reduceIte, h0]
      step as ⟨i2, hi2⟩
      simp [hi2]
  · have hk : rq.first.val.length ≤ key.val := by scalar_tac
    rw [List.getElem?_eq_none hk]
    simp

/-- `Request::lookup` of the path of a key gives what `RequestRep` says the request gives the key:
none when it gives none, and otherwise the id of the value of the first entry of the key. -/
theorem given_request_lookup {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rq : eval.request.Request} {f : Key → Option Ir.ReqVal} (hw : WfHeap nodes heap)
    (hr : RequestRep heap rq f) {key : Usize} {k : Key} (hk : PathRep heap key.val k) :
    eval.request.Request.lookup rq key ⦃ r =>
      (r = none ∧ f k = none) ∨
        ∃ (v : Usize) (x : Ir.ReqVal), r = some v ∧ ReqValRep rq.values.val heap v.val x ∧
          f k = some x ⦄ := by
  unfold eval.request.Request.lookup
  apply spec_bind (given_first_entry rq key)
  intro o ho
  rw [hr.2.2 key.val] at ho
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    simp only [spec_ok]
    left
    refine ⟨trivial, ?_⟩
    cases hfk : f k with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨i, e, hi, hpe, _, _⟩ := (hr.2.1 k x).mp hfk
      have hmem : e ∈ rq.entries.val := List.mem_of_getElem? hi
      have := List.findIdx?_eq_none_iff.mp ho.symm e hmem
      have heq : e.1 = key := UScalar.eq_of_val_eq (given_pathRep_inj hw hpe hk)
      simp [heq] at this
  | some ix =>
    simp only [Option.map_some] at ho
    obtain ⟨hil, hpe, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp ho.symm
    step as ⟨e1, e2, he⟩
    right
    generalize hE : (e1, e2) = e at he
    have hei : rq.entries.val[ix.val] = e := he.symm
    have hek : e.1 = key := by
      rw [← hei]; exact UScalar.eq_of_val_eq (by simpa using hpe)
    obtain ⟨k', x, hk', hx⟩ := hr.1 e (hei ▸ List.getElem_mem hil)
    have hkk : k' = k := given_pathRep_functional hk' (hek ▸ hk)
    subst hkk
    subst hE
    refine ⟨e2, x, rfl, hx, ?_⟩
    apply (hr.2.1 k' x).mpr
    refine ⟨ix.val, (e1, e2), by rw [List.getElem?_eq_getElem hil, hei], hk', ?_, hx⟩
    intro j e' hj hje' hpe'
    have h1 := hbefore j hj
    have hj2 : j < rq.entries.val.length := (List.getElem?_eq_some_iff.mp hje').1
    have : e' = rq.entries.val[j] := (List.getElem?_eq_some_iff.mp hje').2.symm
    have heq : e'.1 = key := UScalar.eq_of_val_eq (given_pathRep_inj hw hpe' (hek ▸ hk))
    subst this
    simp [heq] at h1

end Lemma.Link
