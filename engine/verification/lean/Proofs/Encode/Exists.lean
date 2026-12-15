module
public import Proofs.Encode.Plan
public import Proofs.Encode.Request

/-! The Rust data exist for every representable program, annotations, request and limits
(`EncodeExists` of `Specification.Link.Functions`). -/

@[expose] public section

namespace Lemma.Link.Encode

open Lemma.Link

theorem encodeExists : EncodeExists :=
  encodeExists_of encodeStatic (encodeRequest_of_plan exists_planData)

end Lemma.Link.Encode
