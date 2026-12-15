module
public import Specification.Link.Plan

/-! The scope table of the typer (`plan::typing::Typer.scopes`): what a scope id stands for, and that
it keeps its meaning when the table grows. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The table of scopes is well formed for the definition `D`: the parent of a node is an earlier
node, the type of a node stands for a type, and every type it stands for is well formed. -/
def TMScopesOk (P : Program) (D : Nat) (nodes : List plan.typing.ScopeNode) : Prop :=
  ∀ (i : Nat) (n : plan.typing.ScopeNode), nodes[i]? = some n → n.parent.val ≤ i ∧ (∃ T, TyRep n.ty T) ∧
    ∀ T, TyRep n.ty T → Ty.WF P D T

theorem TMScopesOk.at {P : Program} {D : Nat} {nodes : List plan.typing.ScopeNode}
    (h : TMScopesOk P D nodes) {i : Nat} {n : plan.typing.ScopeNode} (hn : nodes[i]? = some n) :
    n.parent.val ≤ i ∧ (∃ T, TyRep n.ty T) ∧ ∀ T, TyRep n.ty T → Ty.WF P D T := by
  unfold TMScopesOk at h
  exact h i n hn

theorem TMScopeIdRep_zero {nodes : List plan.typing.ScopeNode} {bs : List Ty}
    (h : ScopeIdRep nodes 0 bs) : bs = [] := by
  cases h with
  | nil => rfl
  | cons hid => omega

theorem TMScopeIdRep_append {nodes : List plan.typing.ScopeNode} {id : Nat} {bs : List Ty}
    (extra : List plan.typing.ScopeNode) (h : ScopeIdRep nodes id bs) :
    ScopeIdRep (nodes ++ extra) id bs := by
  induction h with
  | nil => exact .nil
  | cons hid hn ht _ ih =>
    refine .cons hid ?_ ht ih
    have := List.getElem?_eq_some_iff.mp hn
    rw [List.getElem?_append_left this.1]
    exact hn

theorem TMScopeIdRep_restrict {P : Program} {D : Nat} {nodes : List plan.typing.ScopeNode}
    (hok : TMScopesOk P D nodes) (extra : List plan.typing.ScopeNode) {id : Nat} {bs : List Ty}
    (hid : id ≤ nodes.length) (h : ScopeIdRep (nodes ++ extra) id bs) :
    ScopeIdRep nodes id bs := by
  induction h with
  | nil => exact .nil
  | @cons id n T bs hpos hn ht hr ih =>
    have hlt : id - 1 < nodes.length := by omega
    have hn' : nodes[id - 1]? = some n := by
      rw [List.getElem?_append_left hlt] at hn
      exact hn
    obtain ⟨hp, _⟩ := hok.at hn'
    exact .cons hpos hn' ht (ih (by omega))

theorem TMScopeIdRep_exists {P : Program} {D : Nat} {nodes : List plan.typing.ScopeNode}
    (hok : TMScopesOk P D nodes) : ∀ id, id ≤ nodes.length → ∃ bs, ScopeIdRep nodes id bs := by
  intro id
  induction id using Nat.strong_induction_on with
  | _ id ih =>
    intro hid
    cases id with
    | zero => exact ⟨[], .nil⟩
    | succ k =>
      have hlt : k < nodes.length := by omega
      obtain ⟨n, hn⟩ : ∃ n, nodes[k]? = some n := ⟨nodes[k], List.getElem?_eq_getElem hlt⟩
      obtain ⟨hp, ⟨T, hT⟩, _⟩ := hok.at hn
      obtain ⟨bs, hbs⟩ := ih n.parent.val (by omega) (by omega)
      exact ⟨T :: bs, .cons (by omega) (by simpa using hn) hT hbs⟩

theorem TMScopeIdRep_wf {P : Program} {D : Nat} {nodes : List plan.typing.ScopeNode}
    (hok : TMScopesOk P D nodes) {id : Nat} {bs : List Ty} (h : ScopeIdRep nodes id bs) :
    ∀ T ∈ bs, Ty.WF P D T := by
  induction h with
  | nil => simp
  | @cons id n T bs hpos hn ht hr ih =>
    intro U hU
    rcases List.mem_cons.mp hU with rfl | hU
    · exact (hok.at (by simpa using hn)).2.2 _ ht
    · exact ih U hU

theorem TMScopeIdRep_bound {nodes : List plan.typing.ScopeNode}
    {id : Nat} {bs : List Ty} (h : ScopeIdRep nodes id bs) : id ≤ nodes.length := by
  cases h with
  | nil => omega
  | cons hid hn =>
    have := (List.getElem?_eq_some_iff.mp hn).1
    omega

end Lemma.Link
