module
public import Proofs.Encode.IntakeMain

/-! `intake` against `Ctx.Intake`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

open Classical in
theorem intake_iff {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hw : WfHeap nodes cells) {rq : eval.request.Request} {req : Key → Option ReqVal}
    (hr : RequestRep cells rq req) {P : Program} {A : Annotations} (N : Nat) :
    (AllGood P A cells rq req ∧
      (∑ t ∈ (Finset.range rq.entries.val.length).filter (FirstEntry rq.entries.val),
        entWt rq t) ≤ N) ↔
    ((∀ k, req k ≠ none → (Evidence.ofPlan P A).KeyOf P k) ∧
      (∀ k q l j rest, req k ≠ none → k = q ++ [.label l, .position j] ++ rest →
        ∃ n, req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n) ∧
      ∃ ks : Finset Key, (∀ k, req k ≠ none → k ∈ ks) ∧
        (ks.sum fun k => ((req k).map ReqVal.weight).getD 0) ≤ N) := by
  rw [← clause3_iff hw hr N]
  constructor
  · rintro ⟨hall, h3⟩
    have hgood : ∀ k, req k ≠ none → (Evidence.ofPlan P A).KeyOf P k ∧ RowsMade req k := by
      intro k hk
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
      obtain ⟨i, e, hi, hf, hp, hv⟩ := req_firstEntry hr hx
      have hlt : i < rq.entries.val.length := (List.getElem?_eq_some_iff.mp hi).1
      exact hall i hlt hf e hi k x hp hv
    exact ⟨fun k hk => (hgood k hk).1, fun k q l j rest hk hkk => (hgood k hk).2 q l j rest hkk, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t ht hf e he k x hk hx => ?_, h3⟩
    have hq := firstEntry_req hw hr he hf hk hx
    have hne : req k ≠ none := by rw [hq]; simp
    exact ⟨h1 k hne, fun q l j rest hkk => h2 k q l j rest hne hkk⟩

end Lemma.Link.Encode
