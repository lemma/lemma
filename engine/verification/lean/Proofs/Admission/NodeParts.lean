module
public import Proofs.Admission.Index
public import Proofs.Plan.OccRep
public import Proofs.Admission.FieldLoop
public import Proofs.Admission.KeyTypes
public import Proofs.Admission.BitLimit
public import Proofs.Admission.Room

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

theorem choose_fields {d : Usize} {bs : alloc.vec.Vec ir.program.Branch} {t : ir.syntax.Ty}
    (good : plan.admission.valid_node (.Choose d bs t) nodeLimitWord = ok true) :
    2 * bs.val.length + 1 < nameLimit ∧ plan.admission.ty t = ok true := by
  let limit := nodeLimitWord
  have max : limit.val = nameLimit - 1 := nodeLimitWord_val
  change plan.admission.valid_node _ limit = _ at good
  unfold plan.admission.valid_node at good
  obtain ⟨half,hhalf,hv⟩ := UScalar.div_spec limit (y := 2#usize) (by simp)
  obtain ⟨rem,hrem,rv⟩ := usize_rem_ok (x := limit) (y := 2#usize) (by simp)
  simp only [hhalf,hrem,bind_ok] at good
  obtain ⟨sum,add,sv⟩ := usize_add_ok (x := half) (y := rem) (by scalar_tac)
  rw [add,bind_ok] at good
  split at good
  · exact ⟨by scalar_tac,good⟩
  · cases ok_injective good

theorem node_width {n : ir.program.Node}
    (good : plan.admission.valid_node n nodeLimitWord = ok true) :
    (nodeParts n).length < nameLimit := by
  have max := nodeLimitWord_val
  have positive : 0 < nameLimit := by decide
  cases n <;> simp only [nodeParts, ids, List.length_cons, List.length_nil, List.length_map]
  all_goals try decide
  case Given _ fallback => cases fallback <;> simp <;> decide
  case Choose _ branches ty =>
    have len : ∀ l : List ir.program.Branch,
        (l.flatMap fun b => [b.condition.val,b.value.val]).length = 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih => simp [ih]; omega
    rw [len]
    exact (choose_fields good).1
  case Unit =>
    have yes := (factor_fields good).1
    scalar_tac
  case Apply =>
    unfold plan.admission.valid_node at good
    obtain ⟨b,hb,loop⟩ := (bind_eq_ok ..).mp good
    have := (argument_fields loop).1
    split at hb
    · scalar_tac
    · simp [this,ok.injEq] at hb
  all_goals
    simp [plan.admission.valid_node,ok.injEq] at good
    first | scalar_tac | split at good <;> first | scalar_tac | cases ok_injective good

end Lemma.Link.Admission
