module
public import Proofs.Heap.Exact
public import Proofs.Math.QuadraticBasis

/-! Relate the exact root of a stored operand to the evaluator's numerical preview. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec
open Lemma.Proofs.Approximate Lemma.Proofs.Notions

namespace Lemma.Link.ExactHeap

variable {nodes : List ir.program.Node} {h : eval.heap.Heap} {r : math.rationals.Rational}

/-- A rational square root has exactly the same Rust fraction in either calculation. -/
theorem rational_preview (hr : Rational.Valid r) (hd : 0 ≤ Rational.toQ r)
    {k : math.rationals.Rational} (hk : Rational.Valid k)
    (eq : (Rational.toQ k : ℝ) = √(Rational.toQ r)) :
    math.approximate.sqrt r = ok (.Value k) := by
  obtain ⟨o,ho,hp,_⟩ := spec_imp_exists (sqrt_spec hr)
  obtain ⟨ha,dec⟩ := hp hd
  rw [ho]
  change (Rational.value k : ℝ) = √(Rational.value r) at eq
  cases o with
  | Value q =>
    obtain ⟨hq,he⟩ := ha
    rcases he with he|⟨irr,_⟩
    · have hqk : Rational.value q = Rational.value k := by exact_mod_cast he.trans eq.symm
      rw [(Rational.eq_iff hq.wf hk.wf).mpr hqk]
    · exact (irr.ne_rat _ eq.symm).elim
  | TooLarge =>
    rcases ha with ⟨q,hq,hn⟩|⟨irr,_⟩
    · have hqk : q = Rational.value k := by exact_mod_cast hq.trans eq.symm
      exact (hn (hqk.symm ▸ Operand.fits hk)).elim
    · exact (irr.ne_rat _ eq.symm).elim
  | NotDecided => exact (dec rfl).elim
  | OutsideDomain | DivisionByZero => exact False.elim ha

/-- On an irrational input root, no successful preview can serve as the
exact result. The stored root remains usable even if no preview is requested. -/
theorem classify_root {i : Usize} (hv : ValueRep nodes h i.val (.num (Rational.toQ r)))
    (hr : Rational.Valid r) (hd : 0 ≤ Rational.toQ r)
    (hw : WfHeap nodes h) (room : h.cells.val.length + 4 ≤ Usize.max) :
    eval.exact.number h i = ok r ∧
    ∃ choice, math.quadratic.square_root r = ok choice ∧
      match choice with
      | .OutsideDomain => False
      | .Rational k => Rational.Valid k ∧ (Rational.toQ k : ℝ) = √(Rational.toQ r) ∧
          math.approximate.sqrt r = ok (.Value k)
      | .Radical p => Parts.value p = Rational.toQ r ∧ Irrational √(Rational.toQ r) ∧
          (∀ q, math.approximate.sqrt r = ok (.Value q) →
            Rational.toQ q = Rounded √(Rational.toQ r) ∧
            (Rational.toQ q : ℝ) ≠ √(Rational.toQ r)) ∧
          ∃ x id h', math.quadratic.root r = ok (some x) ∧
            Quadratic.Rep x (Ir.Quadratic.root (Rational.toQ r)) ∧
            eval.exact.store h x = ok (id,h') ∧ Lists.Grew nodes h h' 3 ∧
            ∀ f, HeapExtends h' f → eval.exact.read f id = ok x := by
  obtain ⟨choice,hc,spec⟩ := spec_imp_exists (square_root_classification hr)
  refine ⟨number_ok hr rfl hv,choice,hc,?_⟩
  cases choice with
  | OutsideDomain => exact (not_lt.mpr hd) spec
  | Rational k => exact ⟨spec.2.1,spec.2.2,rational_preview hr hd spec.2.1 spec.2.2⟩
  | Radical p =>
    have irr : Irrational √(Rational.toQ r) := spec.2.2.2
    obtain ⟨x,hx,vx⟩ := Quadratic.root_ok hr hd
    obtain ⟨id,h',hs,hg,read⟩ := store_read vx hw room
    refine ⟨spec.2.2.1,irr,?_,x,id,h',hx,vx,hs,hg,read⟩
    intro q hq
    have ne := (irr.ne_rat (Rational.toQ q)).symm
    obtain ⟨o,ho,hp,_⟩ := spec_imp_exists (sqrt_spec hr)
    rw [hq, Result.ok.injEq] at ho
    subst o
    obtain ⟨_,he⟩ := (hp hd).1
    exact ⟨(he.resolve_left ne).2,ne⟩

end Lemma.Link.ExactHeap
