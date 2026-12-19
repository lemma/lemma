module
public import Proofs.Encode.Plan
public import Proofs.Encode.Request

/-! The Rust data exist for every representable program, annotations and request
(`EncodeExists` of `Specification.Link.Functions`). -/

@[expose] public section

namespace Lemma.Link.Encode

open Lemma.Link Lemma.Ir

theorem encodeRequest : EncodeRequest :=
  fun c hc hw => encodeRequest_of_plan exists_planData c hc hw

theorem encodeExists : EncodeExists := ⟨encodePlan, encodeRequest⟩

end Lemma.Link.Encode
