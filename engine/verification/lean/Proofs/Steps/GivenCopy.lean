module
public import Proofs.Steps.GivenAt
public import Proofs.Heap.Copy

/-! Package S2: `copy_ty` copies (`engine/src/core/eval/copies.rs`), from `HeapSpec.copy_ty_ok`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

theorem gvCopyTy_proof : GvCopyTy := HeapSpec.copy_ty_ok

end Lemma.Link
