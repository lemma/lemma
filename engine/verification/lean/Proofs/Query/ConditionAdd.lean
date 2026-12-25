module
public import Proofs.Query.ConditionForms
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness.Work PlanRoom

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word parent slot : Usize} {bound : Nat}
  {users : Rows} {v : Votes} {row : outcome.Entry} {node : ir.program.Node}
  {split : query.conditions.Split}

open PatternWitness
variable [DecidableEq Place] {e : Entry} {Φ : Frame}
  {base aligned : Place → Bool} {b : Bool}

def Other : Expr → Prop
  | .name _ | .choose _ [_] _ => False
  | _ => True

omit [DecidableEq Place] in
theorem regular_node {nodes : List ir.program.Node} {i : Nat} {x : Expr}
    (other : Other x) (expr : ExprRep nodes i x) :
    ∃ node, nodes[i]? = some node ∧ Regular node := by
  cases expr <;> refine ⟨_,by assumption,?_⟩ <;> try exact True.intro
  case «name» => exact other.elim
  case choose =>
    rename_i d bs t x xs ty hd branches ht form
    intro eq
    have length := s1_branches_length branches
    have one : bs.val.length = 1 := congrArg UScalar.val eq
    cases xs with
    | nil => simp only [List.length_nil] at length; omega
    | cons hd tl =>
      cases tl with
      | nil => contradiction
      | cons => simp only [List.length_cons] at length; omega

omit [DecidableEq Place] in
theorem ordinary_rule {x : Expr} (other : Other x) (off : base ⟨Φ,x⟩ = false) :
    gate c.prog base aligned b ⟨Φ,x⟩ =
      .any (x.strictParts.map fun child => ⟨Φ,child⟩) := by
  simp only [gate,off,Bool.false_eq_true,↓reduceIte]
  split <;> first | contradiction | rfl

structure Budget (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word slot : Usize) (bound : Nat) : Prop where
  merge : MergeHost host m live word slot
  width : m.bits = Usize.numBits
  room : bound + 2 ≤ Usize.max
  bytes : bound * word.val < 2 ^ (m.bits - 1)
  layout : (bound + 1) * 96 < 2 ^ (m.bits - 1)
  items : 16 * 8 < 2 ^ (m.bits - 1)

def allowance (y : Place) := max 4 y.expr.strictParts.length

theorem dispatch_gate (input : QueryInputs ctx h c memo es root π)
    (get : es[parent.val]? = some e)
    (off : base e.place = false)
    (flags : FlagsFor (es.map Entry.place) split.same.val aligned)
    (reg : Registered (es.map Entry.place) v users)
    (size : v.left.val.length = (es.map Entry.place).length)
    (cost : Budget host m live word slot bound)
    (small : ∀ q, (users q).length + allowance e.place ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    Votes.gate (plan.typing.Slot.Blanket _ host) (cells.FrameBuffer.Blanket host)
        v ctx h memo parent split state ⦃ r =>
      Applied m live prior (Built (es.map Entry.place) v users parent e.place
        (gate c.prog base aligned split.value e.place)) h r ⦄ := by
  obtain ⟨row,raw,rep⟩ := (Lemma.Machine.memoRep_get input.memo).2 _ _ get
  have place := rep.1
  rcases e with ⟨⟨Φ,x⟩,result,reads⟩
  dsimp only at off place small ⊢
  by_cases other : Other x
  · obtain ⟨node,form,regular⟩ := regular_node other place.2
    rw [ordinary_rule other off,any_built]
    exact ordinary_gate input get raw place form regular reg cost.merge cost.width
      (fun q => (Nat.add_le_add_left (le_max_right _ _) _).trans (small q)) cost.room
      cost.bytes cost.layout cost.items active paid
  have few : ∀ q, (users q).length + 4 ≤ bound :=
    fun q => (Nat.add_le_add_left (le_max_left _ _) _).trans (small q)
  unfold Other at other
  split at other
  · exact name_gate input get raw place off reg cost.merge.ids cost.width
      (fun q => by have := few q; omega) cost.room cost.bytes active paid
  · exact choose_gate input get raw place off flags reg size cost.merge.ids cost.width
      few cost.room cost.bytes active paid
  · contradiction

end Lemma.Ir.Execution.Conditions
