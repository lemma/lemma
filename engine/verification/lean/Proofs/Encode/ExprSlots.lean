module
public import Proofs.Encode.Exprs
public import Proofs.Heap.SlotsGrow

/-! The slots of the index of the table of expressions (`ir/program.rs`): `Exprs::grow` makes
`grownSlots` of them (`exprs_grow_slots_spec`), and `Exprs::intern` keeps the upper bound of the
index of a table built by interns, at most 16 slots or four times the nodes
(`exprs_intern_slots_spec`, by `SlotsAdd.up`), as `KeyTable::insert` does for the tables of keys. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir Lemma.Bytes

open HeapSpec in
/-- `Exprs::grow` gives the table with an index of `grownSlots` slots, more than the nodes and one
more, that agrees with the nodes (`exprs_grow_spec` with the number of slots). -/
theorem exprs_grow_slots_spec (E : ir.program.Exprs) (hx : ExprsIndexAgrees E)
    (hroom : E.nodes.val.length + 2 ≤ Usize.max) :
    ir.program.Exprs.grow E ⦃ E' => E'.nodes = E.nodes ∧ ExprsIndexAgrees E' ∧
      E.nodes.val.length + 1 < E'.slots.val.length ∧
      E'.slots.val.length = grownSlots E.slots.val.length ⦄ := by
  have hn := hx.1
  have hlen : (alloc.vec.Vec.len E.slots).val = E.slots.val.length :=
    alloc.vec.Vec.len_val _
  unfold ir.program.Exprs.grow
  obtain ⟨half, hhalf, hhv⟩ := UScalar.div_spec core.num.Usize.MAX (y := 2#usize) (by simp)
  rw [hhalf, bind_ok]
  have hhv' : half.val = Usize.max / 2 := by rw [hhv]; simp [core.num.Usize.MAX]
  obtain ⟨size, hsize, hsv⟩ : ∃ size : Usize,
      (if alloc.vec.Vec.len E.slots ≤ half then alloc.vec.Vec.len E.slots * 2#usize
        else ok core.num.Usize.MAX) = ok size ∧ size.val = grownSlots E.slots.val.length := by
    split
    · rename_i hle
      have hle' : E.slots.val.length ≤ Usize.max / 2 := by
        have : (alloc.vec.Vec.len E.slots).val ≤ half.val := hle
        omega
      obtain ⟨z, hz, hv⟩ := spec_imp_exists (UScalar.mul_spec (x := alloc.vec.Vec.len E.slots)
        (y := 2#usize) (by scalar_tac))
      refine ⟨z, hz, ?_⟩
      rw [grownSlots_of_le hle']
      simp at hv
      omega
    · rename_i hle
      have hle' : ¬ E.slots.val.length ≤ Usize.max / 2 := by
        intro h
        apply hle
        show (alloc.vec.Vec.len E.slots).val ≤ half.val
        omega
      refine ⟨_, rfl, ?_⟩
      unfold grownSlots
      simp [hle', core.num.Usize.MAX]
  rw [hsize, bind_ok]
  have hgr : E.nodes.val.length + 1 < size.val := by
    rw [hsv]
    unfold grownSlots
    split <;> omega
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize size (by rfl))
  rw [hsl, bind_ok]
  have hs0 : ExprSlotsFor E.nodes.val sl.val (0#usize : Usize).val := by
    refine ⟨?_, ?_, fun j hj => absurd hj (by simp)⟩
    · intro k x hk
      rw [hslv] at hk
      simp only [List.getElem?_replicate] at hk
      split at hk <;> simp at hk
      subst hk; simp
    · intro k k' x hk _ hx0
      rw [hslv] at hk
      simp only [List.getElem?_replicate] at hk
      split at hk <;> simp at hk
      subst hk; simp at hx0
  obtain ⟨s, hs, hsl', hsf⟩ := spec_imp_exists (exprs_grow_loop_spec E.nodes sl 0#usize
    (by simp) (by rw [hslv]; simp; omega) hs0)
  rw [hs, bind_ok, spec_ok]
  have hsl2 : s.val.length = size.val := by rw [hsl', hslv]; simp
  exact ⟨rfl, exprsIndexAgrees_of_slotsFor (by dsimp only; omega) hsf, by dsimp only; omega,
    by dsimp only; rw [hsl2, hsv]⟩

open HeapSpec in
/-- `Exprs::intern` (`exprs_intern_spec`) keeps the index of a table within 16 slots or four times
its nodes: a new node grows the index only when the nodes would fill more than half of it
(`SlotsAdd`), and a node it has keeps the table. -/
theorem exprs_intern_slots_spec (E : ir.program.Exprs) (node : ir.program.Node)
    (hE : ∀ n ∈ E.nodes.val, NodeValid n) (hn : NodeValid node) (hx : ExprsIndexAgrees E)
    (hu : ∀ i j : Nat, E.nodes.val[i]? = some node → E.nodes.val[j]? = some node → i = j)
    (hcap : E.nodes.val.length + 2 ≤ Usize.max)
    (hsl : E.slots.val.length ≤ max 16 (4 * E.nodes.val.length)) :
    ir.program.Exprs.intern E node ⦃ r =>
      r.2.slots.val.length ≤ max 16 (4 * r.2.nodes.val.length) ⦄ := by
  unfold ir.program.Exprs.intern
  refine spec_bind (exprs_find_spec E node hE hn hx hu) ?_
  intro o ho
  cases o with
  | some k =>
    dsimp only
    rw [spec_ok]
    exact hsl
  | none =>
    dsimp only
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := alloc.vec.Vec.len E.nodes) (y := 1#usize)
      (by simp; omega)
    obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec (alloc.vec.Vec.len E.slots)
      (y := 2#usize) (by simp)
    rw [hi1, bind_ok, hi3, bind_ok]
    have hsl0 : (alloc.vec.Vec.len E.slots).val = E.slots.val.length :=
      alloc.vec.Vec.len_val _
    have hnl0 : (alloc.vec.Vec.len E.nodes).val = E.nodes.val.length :=
      alloc.vec.Vec.len_val _
    have e1 : (1#usize : Usize).val = 1 := rfl
    have e2 : (2#usize : Usize).val = 2 := rfl
    rw [e1, hnl0] at hi1v
    rw [e2, hsl0] at hi3v
    refine spec_bind (Pₘ := fun E1 : ir.program.Exprs => E1.nodes = E.nodes ∧
      ExprsIndexAgrees E1 ∧ E.nodes.val.length + 1 < E1.slots.val.length ∧
      SlotsAdd E.nodes.val.length E.slots.val.length E1.slots.val.length) ?_ ?_
    · split
      · rename_i hgt
        have hgt' : i3.val < i1.val := hgt
        refine spec_mono (exprs_grow_slots_spec E hx hcap) ?_
        rintro E' ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, Or.inr ⟨by omega, h4⟩⟩
      · rename_i hng
        rw [spec_ok]
        have hng' : ¬ (i3.val < i1.val) := hng
        have := hx.1
        refine ⟨rfl, hx, by omega, Or.inl ⟨by omega, rfl⟩⟩
    rintro E1 ⟨hn1, hix1, hlt1, hadd⟩
    obtain ⟨H, hH⟩ := hash_node_ok node
    rw [hH, bind_ok]
    have hcl : E1.nodes.val.length < Usize.max := by rw [hn1]; omega
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec E1.nodes node hcl)
    rw [hv, bind_ok]
    have hvl : (alloc.vec.Vec.len v).val = E.nodes.val.length + 1 := by
      have e : (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val v
      rw [e, hvv, hn1]
      simp
    obtain ⟨id, hid, hidv⟩ := usize_sub_ok (x := alloc.vec.Vec.len v) (y := 1#usize)
      (by rw [hvl]; simp)
    have hid' : id.val = E.nodes.val.length := by rw [hidv, hvl]; simp
    rw [hid, bind_ok]
    have hz : ∃ j : Nat, (alloc.vec.Vec.deref E1.slots).val[j]? = some 0#usize := by
      rw [deref_val]
      exact exists_zero_slot E1.slots.val E1.nodes.val.length (by rw [hn1]; omega) hix1.2.1
        hix1.2.2.1
    obtain ⟨k, hk, hkp⟩ := spec_imp_exists (empty_slot_spec _ H hz)
    rw [deref_val] at hkp
    rw [hk, bind_ok]
    obtain ⟨i5, hi5, hi5v⟩ := usize_add_ok (x := id) (y := 1#usize) (by simp; omega)
    have hkl : k.val < E1.slots.val.length := by
      obtain ⟨D, -, e, -, -⟩ := hkp
      rw [e]
      exact Nat.mod_lt _ (by omega)
    obtain ⟨x0, hx0⟩ : ∃ x, E1.slots.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [hi5, bind_ok, vec_index_mut_ok hx0, bind_ok]
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    have hup := hadd.up hsl
    show (alloc.vec.Vec.set E1.slots k i5).val.length ≤ max 16 (4 * v.val.length)
    rw [alloc.vec.Vec.set_val_eq, List.length_set, hvv, hn1, List.length_append,
      List.length_singleton]
    exact hup

end Lemma.Link.Encode
