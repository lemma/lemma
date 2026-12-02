module
public import Specification.Link.Steps

/-! The lookup of a key in the request (`core/src/eval/request.rs`) against `RequestRep` (package
S2). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem given_segRep_functional {s : eval.heap.Seg} {g g' : Segment} (h : SegRep s g)
    (h' : SegRep s g') : g = g' := by
  cases s <;> cases g <;> cases g' <;> simp_all [SegRep, NatRep]

/-- A cell of the heap stands for one key. -/
theorem given_pathRep_functional {cells : List eval.heap.Cell} {i : Nat} {k : Key}
    (h : PathRep cells i k) : ∀ {k' : Key}, PathRep cells i k' → k = k' := by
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
theorem given_pathRep_inj {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hw : WfHeap nodes cells) {i j : Nat} {k : Key} (hi : PathRep cells i k)
    (hj : PathRep cells j k) : i = j :=
  hw.2.2.1 i j k hi hj

/-- The id of the value of the first entry whose key is the path. -/
theorem given_lookup_loop (rq : eval.request.Request) (key : Usize) (found : Option Usize)
    (i : Usize) (hi : i.val ≤ rq.entries.val.length)
    (hf : found = ((rq.entries.val.take i.val).find? (fun e => decide (e.1 = key))).map (·.2)) :
    eval.request.Request.lookup_loop rq key found i
      ⦃ r => r = (rq.entries.val.find? (fun e => decide (e.1 = key))).map (·.2) ⦄ := by
  unfold eval.request.Request.lookup_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) => rq.entries.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rq.entries.val.length ∧
      q.1 = ((rq.entries.val.take q.2.val).find? (fun e => decide (e.1 = key))).map (·.2))
  · rintro ⟨fnd, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.request.Request.lookup_loop.body
    have hall : ∀ r : Option (Usize × Usize), (List.find? (fun e => decide (e.1 = key))
        (List.take j.val rq.entries.val)) = r → r.isSome →
        List.find? (fun e => decide (e.1 = key)) rq.entries.val = r := by
      intro r hr hs
      conv_lhs => rw [← List.take_append_drop j.val rq.entries.val]
      rw [List.find?_append, hr]
      cases r <;> simp_all
    by_cases hn : fnd.isSome
    · have hs : (List.find? (fun e => decide (e.1 = key))
          (List.take j.val rq.entries.val)).isSome := by
        rw [hq] at hn; simpa using hn
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
      simp only [core.option.Option.is_none, Option.isNone_iff_eq_none]
      have : fnd ≠ none := by intro h; simp [h] at hn
      simp only [hq, ha, hall (some a) ha rfl]
      simp
    · have hn' : fnd = none := by simpa using hn
      simp only [core.option.Option.is_none, hn']
      simp only [Option.isNone_none, ite_true, alloc.vec.Vec.len]
      split
      · rename_i hlt
        have hj' : j.val < rq.entries.val.length := by scalar_tac
        have hfind : List.find? (fun e => decide (e.1 = key))
            (List.take j.val rq.entries.val) = none := by
          rw [hq] at hn'; simpa using hn'
        have hta : List.take (j.val + 1) rq.entries.val =
            List.take j.val rq.entries.val ++ [rq.entries.val[j.val]] := by
          rw [List.take_add_one]; simp [hj']
        step*
        have he : rq.entries.val[j.val] = (i2, i3) := i2_post.symm
        split
        · rename_i hl
          step as ⟨i4, hi4⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hi4, hta, List.find?_append, hfind, he]
          simp [hl]
        · rename_i hl
          step as ⟨i4, hi4⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hi4, hta, List.find?_append, hfind, he]
          simp [hl]
      · rename_i hlt
        have : j.val = rq.entries.val.length := by scalar_tac
        have ht : List.take j.val rq.entries.val = rq.entries.val :=
          List.take_of_length_le (by omega)
        rw [ht, hn'] at hq
        simp only [spec_ok]
        symm at hq
        simpa using hq
  · exact ⟨hi, hf⟩

/-- `Request::lookup` of the path of a key gives what `RequestRep` says the request gives the key:
none when it gives none, and otherwise the id of the value of the first entry of the key. -/
theorem given_request_lookup {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {rq : eval.request.Request} {f : Key → Option Ir.ReqVal} (hw : WfHeap nodes cells)
    (hr : RequestRep cells rq f) {key : Usize} {k : Key} (hk : PathRep cells key.val k) :
    eval.request.Request.lookup rq key ⦃ r =>
      (r = none ∧ f k = none) ∨
        ∃ (v : Usize) (x : Ir.ReqVal), r = some v ∧ ReqValRep rq.values.val cells v.val x ∧
          f k = some x ⦄ := by
  unfold eval.request.Request.lookup
  apply spec_mono (given_lookup_loop rq key none 0#usize (by simp) (by simp))
  intro r hrr
  subst hrr
  cases hfind : List.find? (fun e => decide (e.1 = key)) rq.entries.val with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    cases hfk : f k with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨i, e, hi, hpe, _, _⟩ := (hr.2 k x).mp hfk
      have hmem : e ∈ rq.entries.val := List.mem_of_getElem? hi
      have := List.find?_eq_none.mp hfind e hmem
      have heq : e.1 = key := UScalar.eq_of_val_eq (given_pathRep_inj hw hpe hk)
      simp [heq] at this
  | some e =>
    right
    obtain ⟨hpe, i, hi, hei, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
    have hek : e.1 = key := by simpa using hpe
    obtain ⟨k', x, hk', hx⟩ := hr.1 e (List.mem_of_getElem hei)
    have hkk : k' = k := given_pathRep_functional hk' (hek ▸ hk)
    subst hkk
    refine ⟨e.2, x, rfl, hx, ?_⟩
    apply (hr.2 k' x).mpr
    refine ⟨i, e, by rw [List.getElem?_eq_getElem ‹_›, hei], hk', ?_, hx⟩
    intro j e' hj hje' hpe'
    have h1 := hbefore j hj
    have hj2 : j < rq.entries.val.length := by
      have := (List.getElem?_eq_some_iff.mp hje').1; exact this
    have : e' = rq.entries.val[j] := by
      have := (List.getElem?_eq_some_iff.mp hje').2; exact this.symm
    have heq : e'.1 = key := UScalar.eq_of_val_eq (given_pathRep_inj hw hpe' (hek ▸ hk))
    subst this
    simp [heq] at h1

end Lemma.Link
