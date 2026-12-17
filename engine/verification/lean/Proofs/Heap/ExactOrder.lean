module
public import Proofs.Heap.ExactHash

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.ExactHeap

open RadicalOrder

variable {heap : eval.heap.Heap} {i j : Usize} {x y : ℝ}

/-- The four physical layouts that the numeric fast path accepts. -/
inductive Numeric (nodes : List ir.program.Node) (h : eval.heap.Heap) : Usize → ℝ → Prop where
  | rational {i : Usize} {n : eval.heap.Number} {r : math.rationals.Rational}
      (v : Rational.Valid r) (rep : NumberRep h n r)
      (cell : h.cells.val[i.val]? = some (.Num n) ∨
        ∃ s, h.cells.val[i.val]? = some (.Amount n (.Dimension s))) :
      Numeric nodes h i (Rational.toQ r)
  | single {i : Usize} {id : eval.exact.StoredQuadratic} {d : ℚ}
      {q : Ir.Quadratic d} {dim} (cell : h.cells.val[i.val]? = some (.Radical id dim))
      (slots : Stored nodes h id q) : Numeric nodes h i q.value
  | pair {i : Usize} {id : eval.exact.StoredPair} {d e : ℚ} {q : Ir.Biquadratic d e} {dim}
      (cell : h.cells.val[i.val]? = some (.Pair id dim))
      (base : Stored nodes h id.base q.constant)
      (coef : ValueRep nodes h id.coefficient.val (.num q.coefficient.constant))
      (mixed : ValueRep nodes h id.mixed.val (.num q.coefficient.coefficient))
      (basis : ValueRep nodes h id.radicand.val (.num e)) (nonneg : 0 ≤ e) :
      Numeric nodes h i q.value

variable {nodes : List ir.program.Node}

theorem Numeric.mix (h : Numeric nodes heap i x) (seed : Usize) :
    Mix seed x (eval.orders.mix_scalar heap seed i) := by
  cases h with
  | rational v rep cell => exact mix_stored_rational seed v rep cell
  | single cell slots => exact mix_stored_single seed cell slots
  | pair cell base coef mixed basis pos => exact mix_stored_pair seed cell base coef mixed basis pos

theorem Numeric.read (h : Numeric nodes heap i x) :
    ∃ a : primitives.Sc, eval.orders.sc_of heap i = ok (some a) ∧
      a.Valid ∧ a.IsNum ∧ scalarKey a.toIr = .number x := by
  cases h with
  | rational v rep cell =>
    obtain ⟨_,hr,rfl⟩ := spec_imp_exists (rational_spec heap rep)
    refine ⟨.Num _,?_,v,trivial,rfl⟩
    rcases cell with c | ⟨s,c⟩ <;>
      simp only [eval.orders.sc_of,given_index_cell heap i _ c,hr,bind_ok]
  | single cell slots =>
    obtain ⟨v,hv,a⟩ := read_stored slots
    refine ⟨.Radical v,?_,⟨a.c,a.k,a.basis,by rw [a.basis_eq]; exact a.nonneg⟩,trivial,?_⟩
    · simp only [eval.orders.sc_of,given_index_cell _ _ _ cell,hv,bind_ok]
    simp [scalarKey,primitives.Sc.toIr,Ir.Radical.value,Ir.Quadratic.value,
      math.quadratic.Quadratic.decode,a.c_eq,a.k_eq,a.basis_eq]
  | pair cell base coef mixed basis pos =>
    obtain ⟨v,hv,a⟩ := read_pair_stored base coef mixed basis pos
    refine ⟨.Pair v,?_,⟨⟨a.c.c,a.c.k,a.c.basis,by rw [a.c.basis_eq]; exact a.c.nonneg⟩,
      ⟨a.k.c,a.k.k,a.k.basis,by rw [a.k.basis_eq]; exact a.k.nonneg⟩,
      (Rational.eq_iff a.c.basis.wf a.k.basis.wf).mpr (a.c.basis_eq.trans a.k.basis_eq.symm),
      a.basis,by rw [a.basis_eq]; exact a.nonneg⟩,trivial,?_⟩
    · simp only [eval.orders.sc_of,given_index_cell _ _ _ cell,hv,bind_ok]
    simp [scalarKey,primitives.Sc.toIr,Ir.Radical.value,Ir.Biquadratic.value,Ir.Quadratic.value,
      math.quadratic.Quadratic.decode,a.c.c_eq,a.c.k_eq,a.c.basis_eq,a.k.c_eq,a.k.k_eq,a.basis_eq]

private theorem Numeric.dispatch (a : Numeric nodes heap i x) (b : Numeric nodes heap j y) :
    eval.orders.op_cmp heap i j = eval.orders.compare_symbolic heap i j := by
  cases a with
  | rational vx rx cx =>
    obtain ⟨_,hx,rfl⟩ := spec_imp_exists (rational_spec heap rx)
    cases b with
    | rational vy ry cy =>
      obtain ⟨_,hy,rfl⟩ := spec_imp_exists (rational_spec heap ry)
      rcases cx with cx | ⟨_,cx⟩ <;> rcases cy with cy | ⟨_,cy⟩ <;>
        simp [eval.orders.op_cmp,eval.orders.compare_numbers,eval.orders.number_of,
          eval.orders.compare_symbolic,eval.orders.sc_of,eval.orders.sc_cmp,
          given_index_cell _ _ _ cx,given_index_cell _ _ _ cy,hx,hy]
    | single cy _ | pair cy _ _ _ _ _ =>
      rcases cx with cx | ⟨_,cx⟩ <;>
        simp only [eval.orders.op_cmp,given_index_cell _ _ _ cx,given_index_cell _ _ _ cy,bind_ok]
  | single cx _ | pair cx _ _ _ _ _ =>
    cases b with
    | rational _ _ cy =>
      rcases cy with cy | ⟨_,cy⟩ <;>
        simp only [eval.orders.op_cmp,given_index_cell _ _ _ cx,given_index_cell _ _ _ cy,bind_ok]
    | single cy _ | pair cy _ _ _ _ _ =>
      simp only [eval.orders.op_cmp,given_index_cell _ _ _ cx,given_index_cell _ _ _ cy,bind_ok]

theorem numeric_compare (a : Numeric nodes heap i x) (b : Numeric nodes heap j y) :
    ∃ o, eval.orders.op_cmp heap i j = ok (some o) ∧ OrderOf x y o := by
  obtain ⟨u,hu,vu,nu,eu⟩ := a.read
  obtain ⟨v,hv,vv,nv,ev⟩ := b.read
  obtain ⟨s,t,o,es,et,call,ord⟩ := scalar_order vu nu vv nv
  rw [eu] at es
  rw [ev] at et
  cases es
  cases et
  exact ⟨o,by simp only [a.dispatch b,eval.orders.compare_symbolic,hu,hv,bind_ok,call],ord⟩

theorem numeric_equal (a : Numeric nodes heap i x) (b : Numeric nodes heap j y) :
    eval.orders.op_cmp heap i j = ok (some .Equal) ↔ x = y := by
  obtain ⟨o,call,ord⟩ := numeric_compare a b
  rw [call]
  cases o <;> simp only [OrderOf] at ord <;> simp [ord,ne_of_lt,ne_of_gt]

theorem numeric_hash (a : Numeric nodes heap i x) (b : Numeric nodes heap j y)
    (eq : eval.orders.op_cmp heap i j = ok (some .Equal)) (seed : Usize) :
    ∃ k, eval.orders.mix_scalar heap seed i = ok k ∧ eval.orders.mix_scalar heap seed j = ok k :=
  equal_numeric_hashes (a.mix seed) (b.mix seed) ((numeric_equal a b).mp eq)

theorem numeric_point_matches (a : Numeric nodes heap i x)
    {s : primitives.Sc} (v : s.Valid) (n : s.IsNum) (hs : scalarKey s.toIr = .number y) :
    eval.orders.part_matches heap i s = ok (decide (x = y)) := by
  have point : eval.orders.range_ends heap i = ok none := by
    cases a with
    | rational _ _ cell =>
      rcases cell with c | ⟨_,c⟩ <;>
        simp only [eval.orders.range_ends,given_index_cell _ _ _ c,bind_ok]
    | single c _ | pair c _ _ _ _ _ =>
      simp only [eval.orders.range_ends,given_index_cell _ _ _ c,bind_ok]
  obtain ⟨u,hu,vu,nu,eu⟩ := a.read
  obtain ⟨r,t,o,er,et,call,ord⟩ := scalar_order vu nu v n
  rw [eu] at er
  rw [hs] at et
  cases er
  cases et
  simp only [eval.orders.part_matches,point,hu,call,bind_ok]
  cases o <;> simp only [OrderOf] at ord <;> simp [eval.orders.is_eq,ord,ne_of_lt,ne_of_gt]

theorem numeric_range_matches {k : Usize} (cell : heap.cells.val[k.val]? = some (.Range i j))
    (lo : Numeric nodes heap i x) (hi : Numeric nodes heap j y)
    {s : primitives.Sc} {z : ℝ} (v : s.Valid) (n : s.IsNum) (hs : scalarKey s.toIr = .number z) :
    eval.orders.part_matches heap k s = ok (decide (x ≤ z ∧ z < y)) := by
  obtain ⟨u,hu,vu,nu,eu⟩ := lo.read
  obtain ⟨w,hw,vw,nw,ew⟩ := hi.read
  obtain ⟨a,b,l,ea,eb,left,ol⟩ := scalar_order vu nu v n
  obtain ⟨c,d,r,ec,ed,right,or'⟩ := scalar_order v n vw nw
  rw [eu] at ea
  rw [hs] at eb ec
  rw [ew] at ed
  cases ea
  cases eb
  cases ec
  cases ed
  simp only [eval.orders.part_matches,eval.orders.range_ends,given_index_cell _ _ _ cell,
    bind_ok,hu,hw,uncurry_apply_pair,left]
  have hl : eval.orders.is_le (some l) = ok (decide (x ≤ z)) := by
    cases l <;> simp only [OrderOf] at ol <;> simp [eval.orders.is_le] <;> linarith
  have hr : eval.orders.is_lt (some r) = ok (decide (z < y)) := by
    cases r <;> simp only [OrderOf] at or' <;> simp [eval.orders.is_lt] <;> linarith
  by_cases hx : x ≤ z <;> simp [hl,hx,right,hr]

end Lemma.Link.ExactHeap
