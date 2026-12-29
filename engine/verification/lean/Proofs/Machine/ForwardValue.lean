module
public import Proofs.Machine.ForwardSweep
public import Proofs.Machine.Value
public import Proofs.Steps.ListsHeapFun
public import Proofs.Heap.Slots

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem forwards_value_spec {c : Ctx} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoRep c nodes heap m es) (hdup : (es.map (·.place)).Nodup)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (he : HasEntry es π)
    {outgoing : Slice eval.outcome.Place} {ps : List Place}
    (reads : List.Forall₂ (PlaceRep nodes heap) outgoing.val ps) :
    eval.machine.forwards_value m p outgoing ⦃ r => r = true → ∃ q ∈ ps, SweepSource es π q ⦄ := by
  have indexed : ∀ (k : Usize) (q : Place), IndexOfPost es q (some k) →
      (es.map Entry.place)[k.val]? = some q ∧ ∃ x, m.entries.val[k.val]? = some x ∧
        ∀ v, x.outcome = .Val v → ∃ w, Memo.ofEntries es q = some (.val w) ∧ ValueRep nodes heap v.val w := by
    intro k q post
    obtain ⟨e, get, eq⟩ := post.2 k rfl
    obtain ⟨x, hx, rep⟩ := Lemma.Link.forall₂_getElem?' hm.1 get
    refine ⟨by simp [get, eq], x, hx, ?_⟩
    intro v hv
    have mem : Memo.ofEntries es q = some e.outcome := by
      rw [← eq]; exact Memo.ofEntries_of_mem hdup (List.mem_of_getElem? get)
    have hout := rep.2
    rw [hv] at hout
    obtain ⟨ep,eo,er⟩ := e
    dsimp only at mem hout
    cases hout with
    | val h => exact ⟨_, mem, h⟩
  unfold eval.machine.forwards_value
  have empty : core.slice.Slice.is_empty outgoing = ok (decide (outgoing.val = [])) := by
    simp [core.slice.Slice.is_empty]
  cases h : outgoing.val with
  | nil => simp [h]
  | cons r rs =>
    rw [h] at reads
    cases reads with
    | @cons q qs a b hr tail =>
      simp only [empty,h,List.cons_ne_nil,decide_false,bind_ok,Bool.false_eq_true,↓reduceIte]
      step with index_of_spec hn hw hm hp as ⟨o, ho⟩
      cases o with
      | none =>
        obtain ⟨e, mem, eq⟩ := he
        exact False.elim (ho.1.mp rfl e mem eq)
      | some j =>
        obtain ⟨ha,x,hx,atX⟩ := indexed j π ho
        simp only [vec_index_usize_ok _ _ _ hx,bind_ok]
        cases hv : x.outcome with
        | Violation vs => simp
        | Val v =>
          have head : outgoing.val[(0#usize).val]? = some r := by simp [h]
          simp only [HeapSpec.slice_index_ok head,bind_ok]
          step with index_of_spec hn hw hm hr as ⟨other,post⟩
          cases other with
          | none => simp
          | some i =>
            obtain ⟨hb,y,hy,atY⟩ := indexed i _ post
            by_cases later : i ≥ j
            · simp only [later, ↓reduceIte]; simp
            simp only [later,↓reduceIte,vec_index_usize_ok _ _ _ hy,bind_ok]
            cases hw' : y.outcome with
            | Violation vs => simp
            | Val w =>
              simp only [spec_ok,decide_eq_true_eq]
              intro same
              subst w
              obtain ⟨u,hu,ru⟩ := atX v hv
              obtain ⟨z,hz,rz⟩ := atY v hw'
              rw [← valueFun ru _ rz] at hz
              exact ⟨_,List.mem_cons_self,i.val,j.val,by scalar_tac,hb,ha,u,hu,hz⟩
end Lemma.Machine
