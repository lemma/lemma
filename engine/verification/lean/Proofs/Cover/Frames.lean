module
public import Proofs.TypeSound.P_OccB
public import Proofs.AnswerExists
public import Proofs.Order

/-! The places of an answer, the part that is about the program only: a definition that an
application is of has a smaller number than the one it occurs in. The program lists its definitions
in any order: the number is the one that the plan finds from the applications (`Program.dnum`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-! ## An application is of a definition with a smaller number -/

theorem apply_lt {P : Program} {A : Annotations} (hsc : Scoped P A) {d : Nat} {D : Definition}
    (hD : P.definitions[d]? = some D) {r : Expr × Ann} (hr : r ∈ D.roots A d)
    {o : Expr × Bool × Ann} (ho : o ∈ Expr.occ r.2 r.1) {f n : Nat}
    {args : List (Nat × Expr)} (hf : o.1 = .apply f n args) : P.dnum A f < P.dnum A d := by
  have hmem : o ∈ D.occs A d := List.mem_flatMap.mpr ⟨r, hr, ho⟩
  have happ : (d, f, args, o.2.1, o.2.2) ∈ P.applications A := by
    unfold Program.applications
    refine List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
    refine List.mem_filterMap.mpr ⟨o, hmem, ?_⟩
    rw [hf]
  exact P.dnum_lt_of_mem hsc happ

/-- An occurrence is an application of the definition `d`. -/
def isApplyOf (d : Nat) (o : Expr × Bool × Ann) : Bool :=
  match o.1 with
  | .apply f _ _ => f = d
  | _ => false

end BoundProof

end Lemma.Ir
