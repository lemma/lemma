module
public import Proofs.Bounds.GuardRestrict
public import Proofs.Query.ConditionForward

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work PlanRoom
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word slot : Usize} {bound : Nat}
    {put : plan.typing.Slot M Usize} {frame : cells.FrameBuffer M}

abbrev exclusionGate (facts : Facts) (P : Program) (g : Place) (b : Bool)
    (has : Place → Bool) (y : Place) : Gate := ⟨facts.requires P g b has y,0⟩

variable [DecidableEq Place]

/-- The direct and checked passes have identical edge semantics. Only
    the latter can record an allocation refusal. -/
structure VoteWrites (put : plan.typing.Slot M Usize) (frame : cells.FrameBuffer M)
    (m : Machine) (live : M → List Event → Prop) (bound : Nat) : Prop where
  reads : ∀ s, MemberReads frame s
  edge : ∀ {places : List Place} {users : Rows} {v : Votes} {child parent : Usize} {x y : Place}
      {state : M} {prior : List Event},
    Registered places v users → places.Nodup →
    places[child.val]? = some x → places[parent.val]? = some y →
    (users x).length < bound → live state prior → Passed m prior →
    ∃ writes, Addressable m.bits writes ∧ ∃ next dst,
      (Votes.edge put v child parent state = ok (.Ok (),dst,next) ∧
        Registered places dst (link y users x) ∧ dst.left = v.left ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, Votes.edge put v child parent state = ok (.Err reason,dst,next) ∧
        GrowthStop m (prior ++ writes) reason
  strict : ∀ {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo} {c : Ctx}
      {es : List Entry} {root : outcome.Place} {π y : Place} {users : Rows} {v : Votes}
      {parent f : Usize} {parts : Slice Usize} {xs : List Place} {state : M} {prior : List Event},
    QueryInputs ctx h c memo es root π → Registered (es.map Entry.place) v users →
    (es.map Entry.place)[parent.val]? = some y →
    List.Forall₂ (fun id q => PlaceRep ctx.program.exprs.nodes.val h ⟨f,id⟩ q ∧ HasEntry es q)
      parts.val xs → (∀ q, (users q).length + xs.length ≤ bound) → live state prior → Passed m prior →
    Votes.strict put v memo parent f parts state ⦃ r =>
      Written m live prior (fun dst => Registered (es.map Entry.place) dst
        (xs.foldl (link y) users) ∧ dst.left = v.left) r ⦄

theorem VoteWrites.checked (cost : Budget host m live word slot bound) :
    VoteWrites (plan.typing.Slot.Blanket _ host) (cells.FrameBuffer.Blanket host) m live bound := by
  refine ⟨MemberReads.checked host,?_,?_⟩
  · intro ps users v child parent x y s prior reg unique key owner small active paid
    exact edge_step reg unique key owner cost.merge.ids cost.width small cost.room cost.bytes active paid
  · intro ctx h memo c es root π y users v parent f parts xs state prior input reg owner mapped small active paid
    exact strict_edges (i := 0#usize) input reg owner mapped cost.merge.ids cost.width small
      cost.room cost.bytes active paid

theorem VoteWrites.direct (m : Machine) :
    VoteWrites (Lemma_irPlanTypingSlot _) Lemma_irEvalCellsFrameBuffer m
      (fun _ _ => True) Usize.max := by
  refine ⟨fun _ => MemberReads.direct,?_,?_⟩
  · intro ps users v child parent x y s prior reg unique key owner small active paid
    obtain ⟨dst,call,rows,eq⟩ := direct_edge reg unique key owner small
    exact ⟨[],by simp [Addressable],(),dst,.inl ⟨call,rows,eq,trivial,by simpa using paid⟩⟩
  · intro ctx h memo c es root π y users v parent f parts xs state prior input reg owner mapped small active paid
    obtain ⟨dst,call,post⟩ := direct_strict (i := 0#usize) input reg owner mapped small
    simp only [Votes.strict,call,spec_ok]
    exact ⟨WorldEnded.granted (writes := []) (by simp [Addressable]) trivial
      (by simpa using paid) rfl,fun _ => post⟩

/-- Either a dormant row keeps the initial vote, or the operation sets
    the counter to exactly the number of registered dependencies. -/
def ExcludedAt (places : List Place) (v : Votes) (users : Rows) (i : Usize)
    (y : Place) (needs : Option (List Place)) (dst : Votes) :=
  Registered places dst ((edges needs).foldl (link y) users) ∧
    ((dst.left = v.left ∧ votes ⟨needs,0⟩ = 1) ∨
      ∃ val : Usize, dst.left = v.left.set i val ∧ val.val = votes ⟨needs,0⟩)

end Lemma.Ir.Execution.Conditions
