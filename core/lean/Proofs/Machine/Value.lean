module
public import Proofs.Machine.IdStacks

/-! Package M (the machine): `value_of_place`, the value that a place of the memo has. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The value of a place of the memo: the value that the Lean gives it, or none when it has none. -/
def ValuePost (nodes : List ir.program.Node) (cells : List eval.heap.Cell) (es : List Entry)
    (π : Place) (r : Option Usize) : Prop :=
  (∀ v, r = some v → ∃ w, Memo.ofEntries es π = some (.val w) ∧ ValueRep nodes cells v.val w) ∧
  (r = none → ∀ w, Memo.ofEntries es π ≠ some (.val w))

theorem value_of_place_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hn : WfExprs nodes) (hw : WfHeap nodes cells) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoRep nodes cells m es) (hdup : (es.map (·.place)).Nodup)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes cells p π) :
    eval.machine.value_of_place m p ⦃ r => ValuePost nodes cells es π r ⦄ := by
  unfold eval.machine.value_of_place
  have hidx := index_of_spec hn hw hm hp
  step with hidx as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨fun v hv => by simp at hv, fun _ w hw' => ?_⟩
    have := ofEntries_none_of (ho.1.mp rfl)
    rw [this] at hw'
    simp at hw'
  | some k =>
    obtain ⟨e, he, hep⟩ := ho.2 k rfl
    obtain ⟨hlen, hget⟩ := memoRep_get hm
    obtain ⟨x, hx, hxe⟩ := hget k.val e he
    have hk : k.val < m.entries.val.length := (List.getElem?_eq_some_iff.mp hx).1
    have hmem : Memo.ofEntries es π = some e.outcome := by
      rw [← hep]; exact Memo.ofEntries_of_mem hdup (List.mem_of_getElem? he)
    obtain ⟨-, hout, -⟩ := hxe
    step as ⟨y, hy⟩
    have hyx : y = x := by rw [hy]; exact (List.getElem?_eq_some_iff.mp hx).2
    subst hyx
    obtain ⟨ep, eo, er⟩ := e
    dsimp only at hmem hout
    cases hxo : y.outcome with
    | Val v =>
      rw [hxo] at hout
      cases hout with
      | val hv =>
        simp only [spec_ok]
        refine ⟨fun v' hv' => ?_, fun h => by simp at h⟩
        cases hv'
        exact ⟨_, hmem, hv⟩
    | Violation vs =>
      rw [hxo] at hout
      cases hout with
      | violation hne h =>
        simp only [spec_ok]
        refine ⟨fun v hv => by simp at hv, fun _ w hw' => ?_⟩
        rw [hmem] at hw'
        simp at hw'

end Lemma.Machine
