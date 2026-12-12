module
public import Proofs.Query.RoomCountPlaces
public import Proofs.QueryRecord
public import Proofs.Query.RustWorldEnsure

/-! Sources of operands pushed by ordinary computation. -/

@[expose] public section

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Demand Lemma.Link.RoomCount

/-- Each pushed compute operand comes from an own read, a requested unit,
or the element rules of the actual computed place. -/
def OperandNeed (w : World) (p q : Place) : Prop :=
  DemandsOwn w p q ∨ ElemSrc w p q

theorem demE_non_given {w p q} (dem : DemE w p q)
    (g : ¬ ∃ Φ l fb, p = ⟨Φ,.given l fb⟩) :
    MayReadOwn w p q ∨ RecordJoin.elemList? p = some q := by
  rcases dem with (read | unit) | elem
  · left
    cases read with
    | step step valid mem =>
      rcases Record.aStep_cases step mem with own | op
      · exact .step own valid mem
      · obtain ⟨Φ,l,fb,_,_,_,_,_,eq,_⟩ := op
        exact (g ⟨Φ,l,fb,eq⟩).elim
    | listOf hb hc => exact .listOf hb hc
    | body hb h hp => exact .body hb h hp
    | element hk ht => exact .element hk ht
    | pick hx h hp ht => exact .pick hx h hp ht
    | keyElem hx h hp ht => exact .keyElem hx h hp ht
    | keyPlace hx h hp ht hj hk hq => exact .keyPlace hx h hp ht hj hk hq
    | supplied hb hd hm hr hsh hf hu hq => exact .supplied hb hd hm hr hsh hf hu hq
  · obtain ⟨Φ,l,fb,_,_,_,eq,_⟩ := unit
    exact (g ⟨Φ,l,fb,eq⟩).elim
  · exact .inr elem

theorem operandNeed_of_dem {w p q} (dem : DemE w p q)
    (given : ∀ Φ l fb, p = ⟨Φ,.given l fb⟩ → OperandNeed w p q) :
    OperandNeed w p q := by
  by_cases g : ∃ Φ l fb, p = ⟨Φ,.given l fb⟩
  · obtain ⟨Φ,l,fb,eq⟩ := g
    exact given Φ l fb eq
  rcases demE_non_given dem g with read | elem
  · exact .inl (.read read)
  · obtain ⟨k,l,Ψ,op,expr,atK,rfl⟩ := RecordJoin.elemList?_spec elem
    obtain ⟨Φ,x⟩ := p
    cases expr
    exact .inr (.binderList atK)

end Lemma.Link.QueryWorld
