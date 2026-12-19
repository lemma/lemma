module
public import Proofs.Encode.IntakeMain

/-! `intake` against `Ctx.Intake`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- Every entry that counts is good exactly when the request belongs to the plan. -/
theorem intake_iff {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {rq : eval.request.Request} {c : Ctx}
    (hr : RequestRep heap rq c.req) : AllGood c heap rq ↔ c.Intake := by
  constructor
  · intro hall
    have hgood : ∀ k, c.req k ≠ none → c.evidence.KeyOf c.prog k ∧ c.PathMade k := by
      intro k hk
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
      obtain ⟨i, e, hi, hf, hp, hv⟩ := req_firstEntry hr hx
      have hlt : i < rq.entries.val.length := (List.getElem?_eq_some_iff.mp hi).1
      exact hall i hlt hf e hi k hp
    exact ⟨fun k hk => (hgood k hk).1, fun k hk => (hgood k hk).2, req_finite hr⟩
  · rintro ⟨h1, h2, -⟩ t ht hf e he k hk
    obtain ⟨k', x, hk', hx⟩ := hr.1 e (List.mem_of_getElem? he)
    obtain rfl := given_pathRep_functional hk hk'
    have hq := firstEntry_req hw hr he hf hk hx
    have hne : c.req k ≠ none := by rw [hq]; simp
    exact ⟨h1 k hne, h2 k hne⟩

end Lemma.Link.Encode
