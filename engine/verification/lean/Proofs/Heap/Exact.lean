module
public import Proofs.Steps.PureIntern
public import Proofs.Math.Biquadratic
public import Proofs.Steps.ListsFrame
public import Proofs.Heap.ExactRead

/-! Exact coefficients survive unrelated writes to the same heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.ExactHeap

open Lists

variable {nodes : List ir.program.Node} {h : eval.heap.Heap} {d e : ℚ}

theorem number_ok {i : Usize} {q : ℚ} {r : math.rationals.Rational}
    (valid : Rational.Valid r) (eq : Rational.toQ r = q) (hv : ValueRep nodes h i.val (.num q)) :
    eval.exact.number h i = ok r := by
  obtain ⟨s, hs, vs, es⟩ := number_read hv
  rw [hs, Rational.Valid.unique vs valid (es.trans eq.symm)]

structure StoredPair (nodes : List ir.program.Node) (h : eval.heap.Heap)
    (id : eval.exact.StoredPair) {d e : ℚ} (a : Ir.Biquadratic d e) : Prop where
  base : Stored nodes h id.base a.constant
  coefficient : ValueRep nodes h id.coefficient.val (.num a.coefficient.constant)
  mixed : ValueRep nodes h id.mixed.val (.num a.coefficient.coefficient)
  basis : ValueRep nodes h id.radicand.val (.num e)
  nonneg : 0 ≤ e

open RoomLedger (SObj)

/-- A physical insertion or a hit, followed by any further writes of the operand.
The order of this list is the order in which the objects become available. -/
inductive Writes (nodes : List ir.program.Node) :
    eval.heap.Heap → eval.heap.Heap → List SObj → Prop where
  | one {h w : eval.heap.Heap} {draft : eval.heap.Draft} {i : Usize} {v : Ir.Value}
      (call : S1Interned nodes h draft i w) (rep : ValueRep nodes w i.val v) :
      Writes nodes h w [.val v]
  | append {h b w : eval.heap.Heap} {xs ys : List SObj}
      (left : Writes nodes h b xs) (right : Writes nodes b w ys) :
      Writes nodes h w (xs ++ ys)

theorem interned_grew {w : eval.heap.Heap} {i : Usize} {draft : eval.heap.Draft}
    (hi : S1Interned nodes h draft i w) (hs : DraftSmall h.cells.val.length draft) :
    Grew nodes h w 1 :=
  ⟨hi.1, hi.2.1, hi.2.2.2.1, fun small => s1_small_of_interned small hi hs⟩

private theorem number_write (heap : eval.heap.Heap) (r : math.rationals.Rational) (q : ℚ)
    (hw : WfHeap nodes heap) (room : heap.cells.val.length + 2 ≤ Usize.max)
    (valid : Rational.Valid r) (eq : Rational.toQ r = q) :
    eval.cells.value_num heap r ⦃ s => Grew nodes heap s.2 1 ∧
      ValueRep nodes s.2 s.1.val (.num q) ∧ Writes nodes heap s.2 [.val (.num q)] ⦄ := by
  obtain ⟨i,w,call,hi,rep⟩ := s1_value_num hw room r valid
  rw [call, spec_ok, ← eq]
  exact ⟨interned_grew hi trivial,rep,.one hi rep⟩

theorem store_read_slots {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}
    (hx : Quadratic.Rep x a) (hw : WfHeap nodes h) (room : h.cells.val.length + 4 ≤ Usize.max) :
    ∃ i h', eval.exact.store h x = ok (i,h') ∧ Grew nodes h h' 3 ∧
      Stored nodes h' i a ∧ Writes nodes h h' (scalarParts (.single d a)) ∧
      ∀ f, HeapExtends h' f → eval.exact.read f i = ok x := by
  obtain ⟨⟨c,h₁⟩, hc, g₁, vc, wc⟩ := spec_imp_exists
    (number_write h _ _ hw (by omega) hx.c hx.c_eq)
  have l₁ : h₁.cells.val.length ≤ h.cells.val.length + 1 := g₁.2.2.1
  obtain ⟨⟨k,h₂⟩, hk, g₂, vk, wk⟩ := spec_imp_exists
    (number_write h₁ _ _ g₁.2.1 (by omega) hx.k hx.k_eq)
  have l₂ : h₂.cells.val.length ≤ h₁.cells.val.length + 1 := g₂.2.2.1
  obtain ⟨⟨r,h₃⟩, hr, g₃, vr, wr⟩ := spec_imp_exists
    (number_write h₂ _ _ g₂.2.1 (by omega) hx.basis hx.basis_eq)
  refine ⟨⟨c,k,r⟩,h₃, ?_, (g₁.trans g₂).trans g₃, ?_, (wc.append wk).append wr, ?_⟩
  · simp only [eval.exact.store, hc, hk, hr, bind_ok, uncurry_apply_pair]
  · have ext := heapExtends_trans g₂.1 g₃.1
    exact ⟨heapExtends_value ext vc,heapExtends_value g₃.1 vk,vr,hx.nonneg⟩
  intro f hf
  have he := heapExtends_trans g₃.1 hf
  have h₁f := heapExtends_trans g₂.1 he
  have hu := number_ok (i := c) hx.c hx.c_eq (heapExtends_value h₁f vc)
  have hv := number_ok (i := k) hx.k hx.k_eq (heapExtends_value he vk)
  have hw' := number_ok (i := r) hx.basis hx.basis_eq (heapExtends_value hf vr)
  simp only [eval.exact.read, hu, hv, hw', bind_ok]

theorem store_read {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}
    (hx : Quadratic.Rep x a) (hw : WfHeap nodes h) (room : h.cells.val.length + 4 ≤ Usize.max) :
    ∃ i h', eval.exact.store h x = ok (i,h') ∧ Grew nodes h h' 3 ∧
      ∀ f, HeapExtends h' f → eval.exact.read f i = ok x := by
  obtain ⟨i,w,call,grew,_,_,read⟩ := store_read_slots hx hw room
  exact ⟨i,w,call,grew,read⟩

theorem store_read_pair_slots {x : math.biquadratic.Biquadratic} {a : Ir.Biquadratic d e}
    (hx : Biquadratic.Rep x a) (hw : WfHeap nodes h) (room : h.cells.val.length + 7 ≤ Usize.max) :
    ∃ i h', eval.exact.store_pair h x = ok (i,h') ∧ Grew nodes h h' 6 ∧
      StoredPair nodes h' i a ∧ Writes nodes h h' (scalarParts (.pair d e a)) ∧
      ∀ f, HeapExtends h' f → eval.exact.read_pair f i = ok x := by
  obtain ⟨b,h₀,hb,g₀,base,wb,vb⟩ := store_read_slots hx.c hw (by omega)
  have l₀ := g₀.2.2.1
  obtain ⟨⟨c,h₁⟩, hc, g₁, vc, wc⟩ := spec_imp_exists
    (number_write h₀ _ _ g₀.2.1 (by omega) hx.k.c hx.k.c_eq)
  have l₁ : h₁.cells.val.length ≤ h₀.cells.val.length + 1 := g₁.2.2.1
  obtain ⟨⟨k,h₂⟩, hk, g₂, vk, wk⟩ := spec_imp_exists
    (number_write h₁ _ _ g₁.2.1 (by omega) hx.k.k hx.k.k_eq)
  have l₂ : h₂.cells.val.length ≤ h₁.cells.val.length + 1 := g₂.2.2.1
  obtain ⟨⟨r,h₃⟩, hr, g₃, vr, wr⟩ := spec_imp_exists
    (number_write h₂ _ _ g₂.2.1 (by omega) hx.basis hx.basis_eq)
  refine ⟨⟨b,c,k,r⟩,h₃, ?_, ((g₀.trans g₁).trans g₂).trans g₃, ?_, ((wb.append wc).append wk).append wr, ?_⟩
  · simp only [eval.exact.store_pair, hb, hc, hk, hr, bind_ok, uncurry_apply_pair]
  · have ext := heapExtends_trans g₂.1 g₃.1
    have all := heapExtends_trans g₁.1 ext
    exact ⟨⟨heapExtends_value all base.constant,heapExtends_value all base.coefficient,
      heapExtends_value all base.basis,base.nonneg⟩,heapExtends_value ext vc,
      heapExtends_value g₃.1 vk,vr,hx.nonneg⟩
  intro f hf
  have he := heapExtends_trans g₃.1 hf
  have h₁f := heapExtends_trans g₂.1 he
  have hz := vb f (heapExtends_trans g₁.1 h₁f)
  have hu := number_ok (i := c) hx.k.c hx.k.c_eq (heapExtends_value h₁f vc)
  have hv := number_ok (i := k) hx.k.k hx.k.k_eq (heapExtends_value he vk)
  have hw' := number_ok (i := r) hx.basis hx.basis_eq (heapExtends_value hf vr)
  have same := (Rational.eq_iff hx.c.basis.wf hx.k.basis.wf).mpr
    (hx.c.basis_eq.trans hx.k.basis_eq.symm)
  simp only [eval.exact.read_pair, hz, hu, hv, hw', rational_clone_eq, bind_ok, same]

theorem store_read_pair {x : math.biquadratic.Biquadratic} {a : Ir.Biquadratic d e}
    (hx : Biquadratic.Rep x a) (hw : WfHeap nodes h) (room : h.cells.val.length + 7 ≤ Usize.max) :
    ∃ i h', eval.exact.store_pair h x = ok (i,h') ∧ Grew nodes h h' 6 ∧
      ∀ f, HeapExtends h' f → eval.exact.read_pair f i = ok x := by
  obtain ⟨i,w,call,grew,_,_,read⟩ := store_read_pair_slots hx hw room
  exact ⟨i,w,call,grew,read⟩

open math.quadratic in
/-- Store the shifted root and the independent root, then consume both
after arbitrary further heap extensions. The result recovers the input fraction. -/
theorem reconstruction {r offset : math.rationals.Rational} (hr : Rational.Valid r)
    (ho : Rational.Valid offset) (hd : 0 ≤ Rational.toQ r)
    (hw : WfHeap nodes h) (room : h.cells.val.length + 7 ≤ Usize.max) :
    ∃ first shift shifted second ix iy h₁ h₂,
      root r = ok (some first) ∧ rational offset first = ok shift ∧
      add first shift = ok (some shifted) ∧ eval.exact.store h shifted = ok (ix,h₁) ∧
      root r = ok (some second) ∧ eval.exact.store h₁ second = ok (iy,h₂) ∧
      Grew nodes h h₂ 6 ∧
      ∀ f, HeapExtends h₂ f → ∃ x y difference result,
        eval.exact.read f ix = ok x ∧ eval.exact.read f iy = ok y ∧
        subtract x shift = ok (some difference) ∧ multiply difference y = ok (some result) ∧
        result.constant = r ∧ math.rationals.zero = ok result.coefficient := by
  obtain ⟨first,shift,shifted,second,difference,result,hf,hs,hx,hy,hj,hz,hc,hk,vx,vy,_⟩ :=
    Quadratic.reconstruction hr ho hd
  obtain ⟨ix,h₁,sx,g₁,rx⟩ := store_read vx hw (by omega)
  have l₁ := g₁.2.2.1
  obtain ⟨iy,h₂,sy,g₂,ry⟩ := store_read vy g₁.2.1 (by omega)
  exact ⟨first,shift,shifted,second,ix,iy,h₁,h₂,hf,hs,hx,sx,hy,sy,g₁.trans g₂,
    fun f he => ⟨shifted,second,difference,result,rx f (heapExtends_trans g₂.1 he),
      ry f he,hj,hz,hc,hk⟩⟩

end Lemma.Link.ExactHeap
