module
public import Specification.Link.BinderStorage
public import Proofs.ExecutionFresh
public import Proofs.Heap.Bind

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link

open plan.premises

/-- A stop identifies a failed allocation in the history. Later planned
writes cannot change the first failure. -/
structure CopyTrace (M : Type) where
  live : M → List Event → Prop
  failed : List Event → eval.storage.Stop → Prop
  append : ∀ {xs reason}, failed xs reason → ∀ ys, failed (xs ++ ys) reason

namespace CopyTrace

variable {M T V : Type} {c : CopyTrace M} {prior : List Event} {state : M}

abbrev Call (T M : Type) := Result (core.result.Result T eval.storage.Stop × M)

def Returns (c : CopyTrace M) (history : List Event) (call : Call T M) (value : T) : Prop :=
  ∃ next, (call = ok (.Ok value,next) ∧ c.live next history) ∨
    ∃ reason, call = ok (.Err reason,next) ∧ c.failed history reason

theorem done (x : T) (here : c.live state prior) :
    c.Returns prior (ok (.Ok x,state)) x := ⟨_,.inl ⟨rfl,here⟩⟩

theorem Returns.thenCall {xs ys : List Event} {call : Call T M} {after : Call V M}
    {value : T} {out : V} (first : c.Returns xs call value)
    (success : ∀ next, call = ok (.Ok value,next) → c.live next xs → c.Returns (xs ++ ys) after out)
    (stop : ∀ next reason, call = ok (.Err reason,next) → after = ok (.Err reason,next)) :
    c.Returns (xs ++ ys) after out := by
  obtain ⟨next,⟨callOk,here⟩ | ⟨reason,denied,failure⟩⟩ := first
  · exact success next callOk here
  · exact ⟨next,.inr ⟨reason,stop next reason denied,c.append failure ys⟩⟩

def Fresh (c : CopyTrace M) (slot : TableBuffer M T) (stride : Nat) : Prop :=
  ∀ {s xs}, c.live s xs → ∀ n : Usize,
    c.Returns (xs ++ freshEvents n.val stride) (slot.fresh s n) (alloc.vec.Vec.new T)

theorem Returns.map {xs : List Event} {call : Call T M} {after : Call V M}
    {value : T} {out : V} (first : c.Returns xs call value)
    (success : ∀ next, call = ok (.Ok value,next) → after = ok (.Ok out,next))
    (stop : ∀ next reason, call = ok (.Err reason,next) → after = ok (.Err reason,next)) :
    c.Returns xs after out := by
  obtain ⟨next,⟨callOk,here⟩ | ⟨reason,denied,failure⟩⟩ := first
  · exact ⟨next,.inl ⟨success next callOk,here⟩⟩
  · exact ⟨next,.inr ⟨reason,stop next reason denied,failure⟩⟩

def direct : CopyTrace Unit where
  live _ _ := True
  failed _ _ := False
  append h := h.elim

theorem direct_ok {call : Call T Unit} {x : T}
    (result : direct.Returns prior call x) : call = ok (.Ok x,()) := by
  obtain ⟨⟨⟩,⟨okCall,-⟩ | ⟨_,_,fail⟩⟩ := result
  · exact okCall
  · exact False.elim fail

theorem direct_fresh (T : Type) (stride : Nat) :
    direct.Fresh (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer T) stride :=
  fun _ _ => ⟨(),.inl ⟨rfl,trivial⟩⟩

end CopyTrace
end Lemma.Link
