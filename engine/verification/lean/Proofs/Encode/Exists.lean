module
public import Proofs.Encode.Plan
public import Proofs.Encode.Request

/-! The Rust data exist for every representable program, annotations, request and limits
(`EncodeExists` of `Specification.Link.Functions`). -/

@[expose] public section

namespace Lemma.Link.Encode

open Lemma.Link Lemma.Ir

theorem encodeRequest (c : Ctx) (hc : c.Encodable) :
    ∃ d : CtxData, CtxDataRep d c ∧ InitialHeap d.heap :=
  encodeRequest_of_plan exists_planData c hc

theorem encodable_of_representable {c : Ctx} (hc : c.Representable) : c.Encodable := by
  refine ⟨hc.1.2, hc.2.1, hc.2.2, ?_⟩
  obtain ⟨ps, small, paths⟩ := hc.2.2.2.2.2.1
  refine ⟨ps, small, ?_, paths⟩
  rw [wordLimit, (hc.1.1 : System.Platform.numBits = 64)]
  unfold nameLimit at small
  omega

theorem encodeExists : EncodeExists :=
  encodeExists_of encodeStatic (fun c hc => encodeRequest c (encodable_of_representable hc))

end Lemma.Link.Encode
