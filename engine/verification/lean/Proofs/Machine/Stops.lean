module
public import Proofs.Machine.Run
public import Proofs.Machine.StepCost

/-! A check of `place_room` that stops is of a quantity of the work of the run (`WorkFor`): the
cells of the heap, the entries of the memo, the rows of a list of the memo times the parts of a
key, or two lists of the memo that an `append` joins. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Classical

theorem listLen_val (v : Value) :
    (Outcome.val v).listLen = (v.asList?.map List.length).getD 0 := by
  cases v <;> simp [Outcome.listLen, Value.asList?]

/-- The length that `place_room` reads of an operand is the length of its outcome in the memo. -/
theorem operandLen_eq (es : List Entry) (x : Place) :
    operandLen es x = ((Memo.ofEntries es x).map Outcome.listLen).getD 0 := by
  unfold operandLen
  cases h : Memo.ofEntries es x with
  | none => rfl
  | some o =>
    cases o with
    | val v => simp [listLen_val]
    | violation => simp [Outcome.listLen]

theorem WorkFor.operand {c E limit es} (work : WorkFor c E limit)
    (sub : (Memo.ofEntries es).Le (Memo.ofEntries E)) {p : Place} {o : Outcome}
    (read : Memo.ofEntries es p = some o) : o.listLen ≤ limit := by
  obtain ⟨entry,mem,_,value⟩ := kd_ofEntries_exists (sub p o read)
  have size := work.rows entry mem
  rw [value,Nat.mul_add,Nat.mul_one] at size
  omega

/-- The length of an operand in a memo below the memo of the answer of reference is the length of
an outcome of it. -/
theorem operandLen_mul_le {es E : List Entry}
    (hle : (Memo.ofEntries es).Le (Memo.ofEntries E)) {m N : Nat}
    (hrows : ∀ e ∈ E, e.outcome.listLen * m ≤ N) (x : Place) : operandLen es x * m ≤ N := by
  rw [operandLen_eq]
  cases h : Memo.ofEntries es x with
  | none => simp
  | some o =>
    obtain ⟨e, he, -, ho⟩ := Lemma.Link.Lists.kd_ofEntries_exists (hle x o h)
    have := hrows e he
    rw [ho] at this
    simpa using this

/-- The two lists that an `append` joins are together the list that it gives, or one of them. -/
theorem append_len_le {c : Ctx} {M : Memo} {Φ : Frame} {a b : Expr} {rs : List Place}
    {o oa ob : Outcome} (hst : Step c M ⟨Φ, .append a b⟩ rs o)
    (ha : M ⟨Φ, a⟩ = some oa) (hb : M ⟨Φ, b⟩ = some ob) :
    oa.listLen + ob.listLen ≤ max o.listLen (max oa.listLen ob.listLen) := by
  cases hst with
  | append h ho =>
    cases h with
    | cons ha' hr =>
      cases hr with
      | cons hb' hr2 =>
        cases hr2
        rw [ha] at ha'
        rw [hb] at hb'
        cases ha'
        cases hb'
        cases oa with
        | violation => simp [Outcome.listLen]
        | val va =>
          cases ob with
          | violation => simp [Outcome.listLen]
          | val vb =>
            cases hxa : va.asList? with
            | none => simp [listLen_val, hxa]
            | some ta =>
              cases hxb : vb.asList? with
              | none => simp [listLen_val, hxb]
              | some tb =>
                simp [strict, Outcome.IsVal, Outcome.value?, appendOut, hxa, hxb] at ho
                subst ho
                rw [listLen_val va, listLen_val vb, listLen_val, hxa, hxb]
                simp [Value.asList?]

/-- A check of `place_room` that stops is of the work of the run. -/
theorem placeRoomStop_work {c : Ctx} {E es : List Entry} {π : Place} {heap : eval.heap.Heap}
    {W : Nat} (hW : WorkFor c E W) (hE : IsAnswer c E)
    (hle : (Memo.ofEntries es).Le (Memo.ofEntries E))
    (hcells : heap.cells.val.length ≤ W) (hlen : es.length ≤ E.length)
    {i : Nat} {ep : Entry} (hep : E[i]? = some ep) (hpp : ep.place = π)
    (h : PlaceRoomStop c es π heap) : stepRoom < W := by
  have h8 : stepRoom ≤ heapRoom := by omega
  have hrows1 : ∀ e ∈ E, e.outcome.listLen * 1 ≤ W := by
    intro e he
    have := hW.rows e he
    have := Nat.le_mul_of_pos_right e.outcome.listLen (by omega : 0 < c.prog.maxKey + 1)
    omega
  rcases h with h | h | ⟨le, -, h⟩ | ⟨a, b, hab, h⟩
  · omega
  · have := hW.len
    omega
  · have := operandLen_mul_le hle hW.rows ⟨π.frame, le⟩
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < c.prog.maxKey + 1)).mp h
    omega
  · have hstep := Lemma.Ir.step_full hE hep
    rw [hpp] at hstep
    obtain ⟨Φ, x⟩ := π
    simp only at hab h
    subst hab
    have hA := operandLen_mul_le hle hrows1 ⟨Φ, a⟩
    have hB := operandLen_mul_le hle hrows1 ⟨Φ, b⟩
    have hO := hrows1 ep (List.mem_of_getElem? hep)
    rw [operandLen_eq] at hA hB h
    rw [operandLen_eq] at h
    cases hxa : Memo.ofEntries es ⟨Φ, a⟩ with
    | none => simp [hxa] at h hA hB; omega
    | some oa =>
      cases hxb : Memo.ofEntries es ⟨Φ, b⟩ with
      | none => simp [hxa, hxb] at h hA hB; omega
      | some ob =>
        have := append_len_le hstep (hle _ _ hxa) (hle _ _ hxb)
        simp [hxa, hxb] at h hA hB
        omega

end Lemma.Machine
