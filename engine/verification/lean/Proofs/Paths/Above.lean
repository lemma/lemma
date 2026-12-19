module
public import Proofs.Paths.Index
public import Proofs.Encode.IntakePaths3
public import Proofs.Steps.GivenAt

/-! `paths::known_above`: the nearest path above a path that an index holds, and the way from the
path up to it (`WayRep`): each step is a path, the path before its last part, and that part. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.PathsSpec

open Lemma.Ir Lemma.Link Lemma.Link.Encode

/-- The way up from the path of the key `key`: the step `i` is the path of the key without its last
`i` parts, the path before it, which is a cell before it and the path of the next step, and the part
between them. -/
def WayRep (heap : eval.heap.Heap) (key : Key)
    (above : List (Usize × Usize × eval.heap.Seg)) : Prop :=
  above.length ≤ key.length ∧
  ∀ (i : Nat) (st : Usize × Usize × eval.heap.Seg), above[i]? = some st →
    PathRep heap st.1.val (key.take (key.length - i)) ∧
    PathRep heap st.2.1.val (key.take (key.length - (i + 1))) ∧
    heap.cells.val[st.1.val]? = some (.PathPush st.2.1 st.2.2) ∧
    (∃ g, key[key.length - (i + 1)]? = some g ∧ SegRep st.2.2 g) ∧
    st.2.1.val < st.1.val ∧
    ∀ st' : Usize × Usize × eval.heap.Seg, above[i + 1]? = some st' → st'.1 = st.2.1

/-- A later step of a way is an earlier cell. -/
theorem WayRep.lt {heap : eval.heap.Heap} {key : Key}
    {above : List (Usize × Usize × eval.heap.Seg)} (h : WayRep heap key above) :
    ∀ (n i : Nat) (st st' : Usize × Usize × eval.heap.Seg), above[i]? = some st →
      above[i + n + 1]? = some st' → st'.1.val < st.1.val := by
  intro n
  induction n with
  | zero =>
    intro i st st' hi hj
    obtain ⟨-, -, -, -, hlt, hlink⟩ := h.2 i st hi
    rw [hlink st' hj]
    exact hlt
  | succ n ih =>
    intro i st st' hi hj
    have hlen : i + 1 < above.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨-, -, -, -, hlt, hlink⟩ := h.2 i st hi
    have hmid := ih (i + 1) above[i + 1] st' (List.getElem?_eq_getElem hlen)
      (by rw [← hj]; congr 1; omega)
    rw [hlink _ (List.getElem?_eq_getElem hlen)] at hmid
    omega

/-- The steps of a way are different paths. -/
theorem WayRep.ne {heap : eval.heap.Heap} {key : Key}
    {above : List (Usize × Usize × eval.heap.Seg)} (h : WayRep heap key above)
    {i j : Nat} {st st' : Usize × Usize × eval.heap.Seg} (hij : i < j)
    (hi : above[i]? = some st) (hj : above[j]? = some st') : st'.1 ≠ st.1 := by
  intro e
  have := h.lt (j - i - 1) i st st' hi (by rw [← hj]; congr 1; omega)
  rw [e] at this
  omega

theorem take_pred_snoc {key kp : Key} {g : Segment} {m : Nat} (hmk : m ≤ key.length)
    (h : key.take m = kp ++ [g]) : 0 < m ∧ key.take (m - 1) = kp ∧ key[m - 1]? = some g := by
  have hlen := congrArg List.length h
  simp only [List.length_take, List.length_append, List.length_singleton] at hlen
  have hm : 0 < m := by omega
  have hsplit : key.take m = key.take (m - 1) ++ [key[m - 1]'(by omega)] := by
    have := List.take_succ_eq_append_getElem (l := key) (i := m - 1) (by omega)
    rwa [show m - 1 + 1 = m by omega] at this
  rw [hsplit] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  refine ⟨hm, h1, ?_⟩
  rw [List.getElem?_eq_getElem (by omega)]
  simpa using h2

/-- `known_above` gives what the index holds for the nearest path above that it holds (`H`), and the
way up to it, on which the index holds no path (`S` are the paths it holds). The index holds the
empty path. -/
theorem known_above_spec_of {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {ix : eval.paths.PathIndex} (S : Usize → Prop)
    (H : Usize → Usize → Prop)
    (hget : ∀ p, eval.paths.PathIndex.get ix p 0#usize ⦃ r => match r with
      | none => ¬ S p
      | some i => H p i ⦄)
    (h0 : S 0#usize) (path : Usize) (key : Key) (hp : PathRep heap path.val key) :
    eval.paths.known_above heap ix 0#usize path ⦃ r =>
      WayRep heap key r.2.val ∧ (∀ st ∈ r.2.val, ¬ S st.1) ∧
      ∃ p0, H p0 r.1 ∧
        PathRep heap p0.val (key.take (key.length - r.2.val.length)) ∧
        match r.2.val.getLast? with
        | none => p0 = path
        | some st => st.2.1 = p0 ⦄ := by
  unfold eval.paths.known_above
  refine spec_bind (hget path) ?_
  intro found hfound
  have hkl := pathRep_length_le hw hp
  have hloop : eval.paths.known_above_loop heap ix 0#usize
      (alloc.vec.Vec.new (Usize × Usize × eval.heap.Seg)) path found ⦃ r =>
        WayRep heap key r.1.val ∧ (∀ st ∈ r.1.val, ¬ S st.1) ∧
        ∃ k p0, r.2 = some k ∧ H p0 k ∧
          PathRep heap p0.val (key.take (key.length - r.1.val.length)) ∧
          match r.1.val.getLast? with
          | none => p0 = path
          | some st => st.2.1 = p0 ⦄ := by
    unfold eval.paths.known_above_loop
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec (Usize × Usize × eval.heap.Seg) × Usize ×
        Option Usize) => key.length - q.1.val.length)
      (inv := fun q => WayRep heap key q.1.val ∧ (∀ st ∈ q.1.val, ¬ S st.1) ∧
        PathRep heap q.2.1.val (key.take (key.length - q.1.val.length)) ∧
        (match q.2.2 with
          | none => ¬ S q.2.1
          | some i => H q.2.1 i) ∧
        match q.1.val.getLast? with
        | none => q.2.1 = path
        | some st => st.2.1 = q.2.1)
    · rintro ⟨above, current, found⟩ ⟨hway, hnot, hcur, hf, hlast⟩
      simp only at hway hnot hcur hf hlast ⊢
      unfold eval.paths.known_above_loop.body
      cases found with
      | some i =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          spec_ok]
        exact ⟨hway, hnot, i, current, rfl, hf, hcur, hlast⟩
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
        simp only at hf
        generalize hk : key.take (key.length - above.val.length) = kc at hcur
        cases hcur with
        | nil hc =>
          have hz : current.val = 0 := pathRep_nil_zero hw (PathRep.nil hc)
          have : current = 0#usize := UScalar.eq_of_val_eq (by simpa using hz)
          exact absurd (this ▸ h0) hf
        | @push _ before s kp g hc hpp hs =>
          obtain ⟨hpos, hkp, hg⟩ := take_pred_snoc (Nat.sub_le _ _) hk
          rw [given_index_cell heap current _ hc, bind_ok]
          simp only
          have hlt : above.val.length < key.length := by omega
          obtain ⟨above1, ha1, hav1⟩ := spec_imp_exists
            (alloc.vec.Vec.push_spec above (current, before, s) (by scalar_tac))
          rw [ha1, bind_ok]
          refine spec_bind (hget before) ?_
          intro found1 hf1
          simp only [spec_ok]
          have hbl : before.val < current.val := hw.2.1 _ _ hc before.val (by simp [cellParts])
          have hkp' : key.take (key.length - (above.val.length + 1)) = kp := by
            rw [← hkp]; congr 1
          refine ⟨⟨⟨by rw [hav1]; simp; omega, ?_⟩, ?_, ?_, hf1, ?_⟩, by rw [hav1]; simp; omega⟩
          · intro i st hi
            rw [hav1] at hi
            by_cases hil : i < above.val.length
            · rw [List.getElem?_append_left hil] at hi
              obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hway.2 i st hi
              refine ⟨a1, a2, a3, a4, a5, ?_⟩
              intro st' hi'
              rw [hav1] at hi'
              by_cases hil' : i + 1 < above.val.length
              · rw [List.getElem?_append_left hil'] at hi'
                exact a6 st' hi'
              · have hie : i + 1 = above.val.length := by omega
                rw [hie, List.getElem?_append_right (le_refl _), Nat.sub_self] at hi'
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hi'
                subst hi'
                have hl : above.val.getLast? = some st := by
                  rw [List.getLast?_eq_getElem?, ← hi]; congr 1; omega
                rw [hl] at hlast
                exact hlast.symm
            · have hie : i = above.val.length := by
                have := (List.getElem?_eq_some_iff.mp hi).1
                simp at this; omega
              rw [hie, List.getElem?_append_right (le_refl _), Nat.sub_self] at hi
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
              subst hi hie
              refine ⟨by rw [hk]; exact PathRep.push hc hpp hs, by rw [hkp']; exact hpp, hc,
                ⟨g, by rw [← hg]; congr 1, hs⟩, hbl, ?_⟩
              intro st' hi'
              rw [hav1, List.getElem?_eq_none (by simp)] at hi'
              cases hi'
          · intro st hst
            rw [hav1] at hst
            rcases List.mem_append.mp hst with h1 | h1
            · exact hnot st h1
            · simp only [List.mem_singleton] at h1
              subst h1
              exact hf
          · rw [hav1]
            simp only [List.length_append, List.length_singleton]
            rw [hkp']
            exact hpp
          · rw [hav1]
            simp
    · refine ⟨⟨by simp, fun i st hi => by simp at hi⟩, by simp, by simpa using hp, ?_, by simp⟩
      cases found <;> exact hfound
  refine spec_bind hloop ?_
  rintro ⟨above, found1⟩ ⟨hway, hnot, k, p0, hk, hp0, hpr, hlast⟩
  simp only at hk
  subst hk
  show (ok (k, above) : Result (Usize × alloc.vec.Vec (Usize × Usize × eval.heap.Seg))) ⦃ _ ⦄
  simp only [spec_ok]
  exact ⟨hway, hnot, p0, hp0, hpr, hlast⟩

/-- `known_above` gives the position of the nearest path above that the index holds, and the way up
to it, on which the index holds no path. The index holds the empty path. -/
theorem known_above_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {ix : eval.paths.PathIndex} {ps : List Usize} (h : IxRep ix ps)
    (h0 : 0#usize ∈ ps) (path : Usize) (key : Key) (hp : PathRep heap path.val key) :
    eval.paths.known_above heap ix 0#usize path ⦃ r =>
      WayRep heap key r.2.val ∧ (∀ st ∈ r.2.val, st.1 ∉ ps) ∧
      ∃ p0, ps[r.1.val]? = some p0 ∧
        PathRep heap p0.val (key.take (key.length - r.2.val.length)) ∧
        match r.2.val.getLast? with
        | none => p0 = path
        | some st => st.2.1 = p0 ⦄ :=
  known_above_spec_of hw (· ∈ ps) (fun p i => ps[i.val]? = some p) (ix_get h) h0 path key hp

end Lemma.Link.PathsSpec
