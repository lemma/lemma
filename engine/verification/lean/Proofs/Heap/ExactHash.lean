module
public import Proofs.Math.RadicalKey
public import Proofs.Heap.ExactRead
public import Proofs.Heap.Draft
public import Proofs.Heap.Same
public import Proofs.Primitives.NumericOrder

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.Ir.RadicalOrder

namespace Lemma.Link.ExactHeap

open HeapSpec RadicalOrder

/-- Two rational moments determine the hash. Equal moments need not imply
equal keys. The comparator decides equality after a hash match. -/
def Mix (seed : Usize) (x : ℝ) (result : Result Usize) : Prop :=
  ∃ a b i j, Rational.Wf a ∧ Rational.Wf b ∧
    Rational.value a = component x ∧ Rational.value b = component ((x - component x)^2) ∧
    eval.heap.mix seed 2#usize = ok i ∧ eval.heap.mix_number i (numDraft a) = ok j ∧
    result = (if Rational.value b = 0 then ok j else eval.heap.mix_number j (numDraft b))

variable {h : Usize} {x : ℝ} {a b : Result Usize}

theorem Mix.congr (ha : Mix h x a) (hb : Mix h x b) : a = b := by
  obtain ⟨p,q,i,j,vp,vq,ep,eq,hi,hj,rfl⟩ := ha
  obtain ⟨u,v,k,l,vu,vv,eu,ev,hk,hl,rfl⟩ := hb
  obtain rfl := (Rational.eq_iff vp vu).mpr (ep.trans eu.symm)
  obtain rfl := (Rational.eq_iff vq vv).mpr (eq.trans ev.symm)
  obtain rfl := show i = k by rw [hi] at hk; simpa using hk
  obtain rfl := show j = l by rw [hj] at hl; simpa using hl
  rfl

theorem Mix.total (ha : Mix h x a) : ∃ r, a = ok r := by
  obtain ⟨p,q,i,j,_,_,_,_,_,_,rfl⟩ := ha
  split
  · exact ⟨_,rfl⟩
  obtain ⟨r,hr,_⟩ := spec_imp_exists (mix_number_spec j (numDraft q))
  exact ⟨r,hr⟩

theorem mix_pair (seed : Usize) {d e : ℚ} {q : Ir.Biquadratic d e}
    {v : math.biquadratic.Biquadratic} (h : Biquadratic.Rep v q) :
    Mix seed q.value (eval.orders.mix_symbolic seed v) := by
  obtain ⟨hv,ev⟩ := pair_work h
  obtain ⟨p,r,call,vp,vr,ep,er⟩ := key_value hv
  rw [ev] at ep er
  obtain ⟨i,hi,_⟩ := spec_imp_exists (mix_spec seed 2#usize)
  obtain ⟨j,hj,_⟩ := spec_imp_exists (mix_number_spec i (numDraft p))
  obtain ⟨z,hz,ez⟩ := rationals_is_zero_ok vr
  change z = true ↔ Rational.value r = 0 at ez
  exact ⟨p,r,i,j,vp,vr,ep,er,hi,hj,by
    simp only [eval.orders.mix_symbolic,call,uncurry_apply_pair,hi,number_draft_eq,hj,hz,bind_ok,ez]⟩

variable {heap : eval.heap.Heap} {nodes : List ir.program.Node} {i : Usize}

theorem mix_stored_pair (seed : Usize) {id : eval.exact.StoredPair} {d e : ℚ}
    {q : Ir.Biquadratic d e} {dim}
    (cell : heap.cells.val[i.val]? = some (.Pair id dim))
    (base : Stored nodes heap id.base q.constant)
    (coef : ValueRep nodes heap id.coefficient.val (.num q.coefficient.constant))
    (mixed : ValueRep nodes heap id.mixed.val (.num q.coefficient.coefficient))
    (basis : ValueRep nodes heap id.radicand.val (.num e)) (nonneg : 0 ≤ e) :
    Mix seed q.value (eval.orders.mix_scalar heap seed i) := by
  obtain ⟨v,hv,rep⟩ := read_pair_stored base coef mixed basis nonneg
  simp only [eval.orders.mix_scalar,given_index_cell heap i _ cell,hv,bind_ok]
  exact mix_pair seed rep

theorem mix_stored_single (seed : Usize) {id : eval.exact.StoredQuadratic} {d : ℚ}
    {q : Ir.Quadratic d} {dim} (cell : heap.cells.val[i.val]? = some (.Radical id dim))
    (slots : Stored nodes heap id q) : Mix seed q.value (eval.orders.mix_scalar heap seed i) := by
  obtain ⟨v,hv,rep⟩ := read_stored slots
  obtain ⟨r,hr,vr⟩ := single_rep rep
  simp only [eval.orders.mix_scalar,given_index_cell heap i _ cell,hv,hr,bind_ok]
  simpa [Ir.Biquadratic.value] using mix_pair seed vr

theorem mix_stored_rational (seed : Usize) {n : eval.heap.Number}
    {r : math.rationals.Rational} (v : Rational.Valid r) (rep : NumberRep heap n r)
    (cell : heap.cells.val[i.val]? = some (.Num n) ∨
      ∃ s, heap.cells.val[i.val]? = some (.Amount n (.Dimension s))) :
    Mix seed (Rational.toQ r) (eval.orders.mix_scalar heap seed i) := by
  obtain ⟨z,_,vz,ez⟩ := rationals_zero_ok
  obtain ⟨k,hk,_⟩ := spec_imp_exists (mix_spec seed 2#usize)
  obtain ⟨l,hl,_⟩ := spec_imp_exists (mix_number_spec k (numDraft r))
  have read := (number_view_eq_ok_iff heap n (numDraft r)).mpr ((numberRep_iff heap n r).mp rep)
  change Rational.value z = 0 at ez
  refine ⟨r,z,k,l,v.wf,vz.wf,(component_rat _).symm,by simp [component_rat,ez],?_⟩
  rcases cell with c | ⟨s,c⟩ <;>
    simp only [eval.orders.mix_scalar,given_index_cell heap i _ c,hk,hl,read,ez,bind_ok,ite_true,and_self]

theorem equal_numeric_hashes {y : ℝ} (ha : Mix h x a) (hb : Mix h y b) (he : x = y) :
    ∃ r, a = ok r ∧ b = ok r := by
  subst y
  obtain ⟨r,hr⟩ := ha.total
  exact ⟨r,hr,(hb.congr ha).trans hr⟩

end Lemma.Link.ExactHeap
