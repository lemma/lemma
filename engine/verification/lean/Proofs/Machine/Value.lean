module
public import Proofs.Machine.Reps
public import Proofs.Machine.IdStacks

/-! `value_of_place`, the value that a place of the memo has. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The value of a place of the memo: the value that the Lean gives it, or none when it has none. -/
def ValuePost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (es : List Entry)
    (π : Place) (r : Option Usize) : Prop :=
  (∀ v, r = some v → ∃ w, Memo.ofEntries es π = some (.val w) ∧ ValueRep nodes heap v.val w) ∧
  (r = none → ∀ w, Memo.ofEntries es π ≠ some (.val w))

theorem value_of_entries_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoEntriesRep nodes heap m es) (hdup : (es.map (·.place)).Nodup)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    eval.machine.value_of_place m p ⦃ r => ValuePost nodes heap es π r ⦄ := by
  unfold eval.machine.value_of_place
  have hidx := index_of_entries_spec hn hw hm hp
  step with hidx as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨fun v hv => by simp at hv, fun _ w hw' => ?_⟩
    have := Lemma.Link.Lists.ofEntries_none (ho.1.mp rfl)
    rw [this] at hw'
    simp at hw'
  | some k =>
    obtain ⟨e, he, hep⟩ := ho.2 k rfl
    obtain ⟨hlen, hget⟩ := entriesRep_get hm
    obtain ⟨x, hx, hxe⟩ := hget k.val e he
    have hk : k.val < m.entries.val.length := (List.getElem?_eq_some_iff.mp hx).1
    have hmem : Memo.ofEntries es π = some e.outcome := by
      rw [← hep]; exact Memo.ofEntries_of_mem hdup (List.mem_of_getElem? he)
    obtain ⟨-, hout⟩ := hxe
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

/-- `value_of_place` in the memo of an answer. -/
theorem value_of_place_spec {c : Ctx} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoRep c nodes heap m es) (hdup : (es.map (·.place)).Nodup)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    eval.machine.value_of_place m p ⦃ r => ValuePost nodes heap es π r ⦄ :=
  value_of_entries_spec hn hw ⟨hm.1, hm.2.2⟩ hdup hp


end Lemma.Machine
