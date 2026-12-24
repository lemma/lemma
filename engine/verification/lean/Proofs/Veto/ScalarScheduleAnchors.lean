module
public import Proofs.Veto.ScalarScheduleTerminal
public import Proofs.Query.ConditionAnchors

@[expose] public section

namespace Lemma.Ir.ScalarSchedule

open Aeneas.Std Execution.Conditions

variable {P : Program} {c : Ctx} {es : List Entry} {x y g : Place}
  {i j : Usize} {ids : List Usize}

theorem terminal_eq (left : Anchor P es x i) (one : ConditionAt P g x)
    (t : Terminal P g) : (es.map Entry.place)[i.val]? = some g := by
  obtain ⟨a,pos,fromX,last⟩ := left
  exact pos.trans (congrArg some (t a (Terminal.through last fromX one)))

theorem anchor_eq (answer : IsAnswer c es) (left : Anchor c.prog es x i)
    (right : Anchor c.prog es y j) (one : ConditionAt c.prog g x)
    (two : ConditionAt c.prog g y) : i = j := by
  obtain ⟨a,pos,fromX,endX⟩ := left
  obtain ⟨b,next,fromY,endY⟩ := right
  have eq := shared_terminal fromX endX fromY endY one two
  subst b
  exact UScalar.eq_of_val_eq ((List.Nodup.getElem?_inj
    (List.getElem?_eq_some_iff.mp pos).1 answer.1).mp (pos.trans next.symm))

theorem rooted_terminal {n : Nat} {e : Entry} (rooted : Rooted P es ids)
    (inside : n < ids.length) (get : es[n]? = some e)
    (aligned : ConditionAt P g e.place) (terminal : Terminal P g) :
    ∃ i : Usize, ids[n]? = some i ∧ (es.map Entry.place)[i.val]? = some g := by
  obtain ⟨i,id,anchor⟩ := rooted n inside e get
  exact ⟨i,id,terminal_eq anchor aligned terminal⟩

end Lemma.Ir.ScalarSchedule
