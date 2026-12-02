module
public import Proofs.Steps.ListsFrame
public import Proofs.Steps.SimpleBase

/-! Package S3: the small functions of `core/src/eval/cells.rs` and `copies.rs` that the list rules
use: `copy_ids`, `copy_dimension`, `as_list`, `zero_of`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


theorem copy_ids_spec (a : Slice Usize) :
    eval.copies.copy_ids a ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_ids
  exact s1_copy_ids_loop a (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp)

theorem rowsRep_instances {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    (rows : List eval.heap.Row) :
    ∀ rl, RowsRep nodes cs rows rl →
      List.Forall₂ (InstanceRep nodes cs) (rows.map (·.instance.val)) (rl.map (·.1)) := by
  induction rows with
  | nil => intro rl h; cases h; exact .nil
  | cons r xs ih =>
    intro rl h
    cases h with
    | cons hi hk hr => exact .cons hi (ih _ hr)

theorem as_list_loop0_spec (rows : alloc.vec.Vec eval.heap.Row) (instances : alloc.vec.Vec Usize)
    (i : Usize) (hi : i.val ≤ rows.val.length)
    (hcap : rows.val.length ≤ Usize.max)
    (h : instances.val = (rows.val.take i.val).map (·.instance)) :
    eval.cells.as_list_loop0 rows instances i ⦃ r => r.val = rows.val.map (·.instance) ⦄ := by
  unfold eval.cells.as_list_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rows.val.length ∧
      q.1.val = (rows.val.take q.2.val).map (·.instance))
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    unfold eval.cells.as_list_loop0.body
    simp only [alloc.vec.Vec.len]
    split_ifs with hlt
    · have hlt' : j.val < rows.val.length := by scalar_tac
      step as ⟨r, hr⟩
      have hl : c.val.length < Usize.max := by
        rw [hc]; simp only [List.length_map, List.length_take]; omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj', List.take_add_one, List.getElem?_eq_getElem hlt']
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, hr]
    · simp only [spec_ok]
      have : j.val = rows.val.length := by scalar_tac
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {l : List α} {t : List β} {a : α} {b : β}
    (h : List.Forall₂ R l t) (hab : R a b) : List.Forall₂ R (l ++ [a]) (t ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons hr _ ih => exact .cons hr ih

theorem as_list_loop1_spec {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (rows : alloc.vec.Vec Usize) (Is : List Instance)
    (hIs : List.Forall₂ (InstanceRep nodes heap0.cells.val) (ids rows) Is)
    (hlen : heap0.cells.val.length + 2 * rows.val.length < Usize.max)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (i : Usize)
    (hg : Grew nodes heap0 heap (2 * i.val)) (hi : i.val ≤ rows.val.length)
    (hth : List.Forall₂ (ThunkRep nodes heap.cells.val) (ids thunks)
      ((Is.take i.val).map fun I => Ir.Thunk.ready (.inst I))) :
    eval.cells.as_list_loop1 heap rows thunks i ⦃ r =>
      Grew nodes heap0 r.1 (2 * rows.val.length) ∧
      List.Forall₂ (ThunkRep nodes r.1.cells.val) (ids r.2)
        (Is.map fun I => Ir.Thunk.ready (.inst I)) ⦄ := by
  unfold eval.cells.as_list_loop1
  have hlenIs : Is.length = rows.val.length := by
    have := hIs.length_eq
    simpa [ids] using this.symm
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) => rows.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ rows.val.length ∧ Grew nodes heap0 q.1 (2 * q.2.2.val) ∧
      List.Forall₂ (ThunkRep nodes q.1.cells.val) (ids q.2.1)
        ((Is.take q.2.2.val).map fun I => Ir.Thunk.ready (.inst I)))
  · rintro ⟨hp, c, j⟩ ⟨hj, hgp, hc⟩
    simp only at hj hgp hc ⊢
    unfold eval.cells.as_list_loop1.body
    simp only [alloc.vec.Vec.len]
    split_ifs with hlt
    · have hlt' : j.val < rows.val.length := by scalar_tac
      step as ⟨i2, hi2⟩
      have hjIs : j.val < Is.length := by omega
      have hI0 := List.forall₂_iff_get.mp hIs
      have hI1 := hI0.2 j.val (by simpa [ids] using hlt') hjIs
      have hI : InstanceRep nodes hp.cells.val i2.val (Is[j.val]) := by
        have hI2 := instanceMono (cs' := hp.cells.val) (by
          have := hgp.1
          exact this) hI1
        simpa [ids, hi2] using hI2
      have hwf := hgp.2.1
      have hl1 : hp.cells.val.length < Usize.max := by have := hgp.2.2; omega
      step with value_inst_spec hp i2 (Is[j.val]) hwf hl1 hI as ⟨v, h1, hg1, hv⟩
      have hl2 : h1.cells.val.length < Usize.max := by have := hg1.2.2; have := hgp.2.2; omega
      step with thunk_ready_spec h1 v (.inst Is[j.val]) hg1.2.1 hl2 hv as ⟨i3, h2, hg2, ht3⟩
      have hl3 : c.val.length < Usize.max := by
        have := hc.length_eq
        simp only [ids, List.length_map, List.length_take] at this
        omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      have hg3 : Grew nodes heap0 h2 (2 * j'.val) := by
        have := (hgp.trans (hg1.trans hg2)).mono (k := 2 * j.val + (1 + 1)) (l := 2 * j'.val)
          (by rw [hj']; omega)
        exact this
      refine ⟨by scalar_tac, hg3, ?_, by scalar_tac⟩
      have hmono := thunksMono (cs' := h2.cells.val) (hg1.1.trans hg2.1) hc
      have hnew := forall₂_snoc hmono ht3
      have hids : ids c' = ids c ++ [i3.val] := by simp [ids, hc']
      rw [hids, hj', List.take_add_one, List.getElem?_eq_getElem hjIs]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      exact hnew
    · simp only [spec_ok]
      have : j.val = rows.val.length := by scalar_tac
      refine ⟨by rw [← this]; exact hgp, ?_⟩
      rw [this, ← hlenIs, List.take_length] at hc
      exact hc
  · exact ⟨hi, hg, hth⟩

/-- The length of the list that `as_list` gives, none being zero. -/
def optLen : Option (alloc.vec.Vec Usize) → Nat
  | some v => v.val.length
  | none => 0

theorem as_list_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (value : Usize)
    (x : Value) (hwf : WfHeap nodes heap.cells.val) (N : Nat)
    (hlen : heap.cells.val.length + 2 * N < Usize.max)
    (hN : ∀ rows, heap.cells.val[value.val]? = some (.Keyed rows) → rows.val.length ≤ N)
    (hNl : ∀ v, heap.cells.val[value.val]? = some (.List v) → v.val.length ≤ N)
    (hx : ValueRep nodes heap.cells.val value.val x) :
    eval.cells.as_list heap value ⦃ r => Grew nodes heap r.2 (2 * optLen r.1) ∧
      (∀ ts, r.1 = some ts → ts.val.length ≤ N) ∧
      match r.1, x.asList? with
      | none, none => True
      | some ts, some ts' => List.Forall₂ (ThunkRep nodes r.2.cells.val) (ids ts) ts'
      | _, _ => False ⦄ := by
  have hg0 : ∀ k, Grew nodes heap heap k := fun k => (Grew.refl hwf).mono (Nat.zero_le _)
  cases hx
  case bool h =>
    unfold eval.cells.as_list; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok, spec_ok]; exact ⟨hg0 _, by simp, by simp [Value.asList?]⟩
  case num hq hv h =>
    unfold eval.cells.as_list; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok, spec_ok]; exact ⟨hg0 _, by simp, by simp [Value.asList?]⟩
  case amt hv hq hm h =>
    unfold eval.cells.as_list; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok, spec_ok]; exact ⟨hg0 _, by simp, by simp [Value.asList?]⟩
  case text hp h =>
    unfold eval.cells.as_list; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok, spec_ok]; exact ⟨hg0 _, by simp, by simp [Value.asList?]⟩
  case range hx hy h =>
    unfold eval.cells.as_list; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok, spec_ok]; exact ⟨hg0 _, by simp, by simp [Value.asList?]⟩
  case inst hj h =>
    unfold eval.cells.as_list; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok, spec_ok]; exact ⟨hg0 _, by simp, by simp [Value.asList?]⟩
  case list tv ts' ht h =>
    unfold eval.cells.as_list; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok]
    step with copy_ids_spec as ⟨v, hv⟩
    refine ⟨hg0 _, ?_, ?_⟩
    · intro ts1 h1
      cases h1
      have := hNl tv h
      simpa [deref_val, hv] using this
    simp only [Value.asList?]
    have : ids v = ids tv := by simp [ids, hv, alloc.vec.Vec.deref]
    rw [this]
    exact ht
  case keyed rows rl hr h =>
    unfold eval.cells.as_list; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok]
    step with as_list_loop0_spec rows (alloc.vec.Vec.new Usize) 0#usize (by simp) rows.property
      (by simp) as ⟨rows1, hrows1⟩
    have hIs := rowsRep_instances rows.val rl hr
    have hN' := hN rows h
    have hids : ids rows1 = rows.val.map (fun r => r.instance.val) := by
      simp [ids, hrows1, List.map_map]
    have hl1 : rows1.val.length = rows.val.length := by simp [hrows1]
    step with as_list_loop1_spec heap rows1 (rl.map (·.1)) (by rw [hids]; exact hIs)
      (by omega) heap (alloc.vec.Vec.new Usize) 0#usize ((Grew.refl hwf).mono (by simp))
      (by simp) (by simp [ids]) as ⟨heap1, thunks, hg1, hth⟩
    have hlt := hth.length_eq
    have hli := hIs.length_eq
    simp only [ids, List.length_map] at hlt hli
    refine ⟨hg1.mono (by simp [optLen]; omega), ?_, ?_⟩
    · intro ts1 h1
      cases h1
      have hlt := hth.length_eq
      have hli := hIs.length_eq
      simp only [ids, List.length_map] at hlt hli
      omega
    simp only [Value.asList?]
    simpa [List.map_map] using hth



theorem copy_dimension_loop_spec (d : Slice (Usize × I64))
    (copy : alloc.vec.Vec (Usize × I64)) (i : Usize)
    (hi : i.val ≤ d.val.length) (h : copy.val = d.val.take i.val) :
    eval.copies.copy_dimension_loop d copy i ⦃ r => r.val = d.val ⦄ := by
  unfold eval.copies.copy_dimension_loop eval.copies.copy_dimension_loop.body
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => d.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ d.val.length ∧ q.1.val = d.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    split_ifs with hlt
    · have hlt' : j.val < d.val.length := by
        have := Slice.len_val d
        scalar_tac
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj']
      rw [List.take_add_one, List.getElem?_eq_getElem hlt', hx]
      simp
    · simp only [spec_ok]
      have : j.val = d.val.length := by
        have := Slice.len_val d
        scalar_tac
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

theorem copy_dimension_spec (d : Slice (Usize × I64)) :
    eval.copies.copy_dimension d ⦃ r => r.val = d.val ⦄ := by
  unfold eval.copies.copy_dimension
  exact copy_dimension_loop_spec d _ 0#usize (by simp) (by simp)

theorem zero_of_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (ty : ir.syntax.Elem)
    (T : Elem) (hwf : WfHeap nodes heap.cells.val) (hlen : heap.cells.val.length < Usize.max)
    (hT : ElemRep ty T) :
    eval.lists.zero_of heap ty ⦃ r => Grew nodes heap r.2 1 ∧
      match r.1, zeroOf T with
      | none, none => True
      | some v, some x => ValueRep nodes r.2.cells.val v.val x
      | _, _ => False ⦄ := by
  obtain ⟨z, hz, hzv, hzq⟩ := rationals_zero_ok
  have hg0 : Grew nodes heap heap 1 := (Grew.refl hwf).mono (by omega)
  cases ty <;> cases T <;> simp only [ElemRep] at hT
  case Boolean.boolean =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨hg0, by simp [zeroOf]⟩
  case Text.text =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨hg0, by simp [zeroOf]⟩
  case Range.range =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨hg0, by simp [zeroOf]⟩
  case Inst.inst =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨hg0, by simp [zeroOf]⟩
  case Row.row =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨hg0, by simp [zeroOf]⟩
  case Number.number =>
    have hn := value_num_spec heap z 0 hwf hlen hzv hzq
    unfold eval.cells.value_num at hn
    simp only [eval.lists.zero_of, hz, Std.bind_ok]
    step with hn as ⟨i, h1, hg, hv⟩
    exact ⟨hg, by simpa [zeroOf] using hv⟩
  case Measure.measure m n =>
    cases m <;> cases n <;> simp only [MeasRep] at hT
    case Ratio.ratio =>
      have hn := amount_spec heap z .Ratio 0 .ratio hwf hlen hzv hzq (by simp [MeasRep])
      simp only [eval.lists.zero_of, hz, Std.bind_ok]
      step with hn as ⟨i, h1, hg, hv⟩
      exact ⟨hg, by simpa [zeroOf] using hv⟩
    case Dimension.dimension v d =>
      simp only [eval.lists.zero_of, hz, Std.bind_ok]
      step with copy_dimension_spec as ⟨v', hv'⟩
      have hn := amount_spec heap z (.Dimension v') 0 (.dimension d) hwf hlen hzv hzq (by
        simp only [MeasRep, DimRep, DimListRep] at hT ⊢
        rw [deref_val] at hv'
        rw [hv']; exact hT)
      step with hn as ⟨i, h1, hg, hv⟩
      exact ⟨hg, by simpa [zeroOf] using hv⟩


end Lemma.Link.Lists
