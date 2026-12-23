module
public import Proofs.Query.RustSearchDistinct
public import Proofs.Query.SearchResumeWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QuerySearch eval.query.astep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place : Usize}

open Classical in
/-- All operands share one first-occurrence index. Duplicate keys do
not increase the result vector. A stop records the exact failed growth. -/
theorem MergeHost.distinct_operands (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {h : heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    {ps : Slice outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes h) ps.val πs)
    (room : πs.length + 2 ≤ Usize.max)
    (cells : (πs.length + 1) * 96 < 2 ^ (m.bits - 1))
    (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : πs.length * place.val < 2 ^ (m.bits - 1)) :
    try_distinct (table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket outcome.Place host) ps state ⦃ r =>
      ∃ xs, Addressable m.bits xs ∧
        ((live r.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
          ∃ v, r.1 = .Ok v ∧ List.Forall₂ (PlaceRep nodes h) v.val πs.eraseDups) ∨
        ∃ reason, r.1 = .Err reason ∧ GrowthStop m (prior ++ xs) reason ∧
          reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
            m.grants (prior ++ before) bytes = false) ⦄ := by
  let active (s : M) := ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)
  let denied (_ : M) (reason : storage.Stop) :=
    ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason
  refine spec_mono (distinct_with_storage _ _ hn hw hp room state active denied ?_ ?_
    (SlotsAt.append_place slots width prior (by omega) bytes)) ?_
  · intro t init
    have cost : MergeWrites πs.length (typeStart word.val) := .start b.wordSize
    obtain ⟨mid,⟨call,alive,pass⟩ | ⟨reason,call,size,stop⟩⟩ :=
      checked_new_index b.slots here paid width init
    · exact ⟨mid,.inl ⟨call,_,cost.layout cells start,alive,pass⟩⟩
    · refine ⟨mid,.inr ⟨reason,call,_,cost.layout cells start,?_⟩⟩
      rcases stop with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨size,fail⟩
  · rintro s t key value added dst ⟨xs,cx,alive,pass⟩ few ins
    obtain ⟨ys,charge,next,⟨call,ready,run⟩ | ⟨reason,call,stop⟩⟩ :=
      b.mark width alive pass few ins
    · refine ⟨next,.inl ⟨?_,_,cx.append (charge.layout cells start),
        by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩⟩
      simp [table.IndexBuffer.Blanket.remember,call,uncurry]
    · refine ⟨next,.inr ⟨reason,?_,_,cx.append (charge.layout cells start),
        by rwa [← List.append_assoc]⟩⟩
      simp [table.IndexBuffer.Blanket.remember,call,uncurry]
  · rintro r (⟨⟨xs,cx,alive,pass⟩,ok⟩ | ⟨reason,eq,xs,cx,stop⟩)
    · exact ⟨_,cx,.inl ⟨alive,pass,ok⟩⟩
    · exact ⟨_,cx,.inr ⟨reason,eq,stop,stop.denied paid cx⟩⟩

end Lemma.Ir.Execution
