module
public import Proofs.PlacedRank

/-! Existence for all places of a request. Ranking gives an assignment,
structural closure gives a finite answer, and counting bounds its length. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem StructuralSetup.total {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) :
    ∃ es, Execution.Total c es := by
  obtain ⟨G, hG, hGall, hGdef⟩ := hS.assignment
  have hdef : ∀ es, GoodAnsR c (fun es π => PlacedIn c es π) G es → ∀ π, PlacedIn c es π →
      G π ≠ none := by
    intro es hg π hπ
    have hM : MemoR c A (Memo.ofEntries es) := by
      intro π' o ho
      exact hGall π' o (G_ofEntries hg.1.1 hg.2.2 ho)
    exact hGdef π (placedIn_framedR hS hg.1 hM hπ)
  obtain ⟨es, -, result⟩ := hG.total_of_structure hS.shaped hS.scope hS.ann hS.intake hdef
  exact ⟨es,result⟩

/-- **Theorem 2, for every place of the request.** An accepted request, for a planned program, has an
answer for every place of the request. -/
theorem totalExists_final (c : Ctx) (A : Annotations) (L : Limits) : TotalExists c A L := by
  intro hS
  obtain ⟨es,ok,covered,all⟩ := hS.structural.total
  have hc : ∀ π, PlacedIn c es π → HasEntry es π := fun π h => covered π h.placed
  refine ⟨es,ok,covered,answerWithinBound c A L hS es ok ?_,all⟩
  exact fun _ e he => .inl ((all e (List.mem_of_getElem? he)).placedIn hc)

end Lemma.Ir
