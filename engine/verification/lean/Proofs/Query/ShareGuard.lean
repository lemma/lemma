module
public import Proofs.Query.WorldRecall
public import Proofs.Query.SharedElements

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure
open Lemma.Ir HeapSpec QueryTable eval.query.table

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World}
  {W : eval.query.world.World} {heap : eval.heap.Heap} {ps rd : List Place}
  {R E : Place → ARec} {pi : eval.outcome.Place} {π : Place} {id : Nat}

/-- A successful guard names one completed producer in the same world. -/
structure SharedRead (W : eval.query.world.World) (π : Place) (ps rd : List Place)
    (rep : Rep) (reads : IdSet) (w : Late.World) : Prop where
  wide : ¬ w.cut
  named : ∃ l, π.expr = .name l
  source : ∃ (i : Usize) (ρ : Place) (r : Record) (f g : Bool) (p q : Parts) (x : Usize),
    reads.items.val = [i] ∧ ps[i.val]? = some ρ ∧ (∀ σ, σ ∈ rd ↔ σ = ρ) ∧
    W.finished.val[i.val]? = some true ∧ W.table.records.val[i.val]? = some r ∧
    r.shared = false ∧ rep = .Plain f p ∧ r.rep = .Plain g q ∧
    p.lists.items.val = [x] ∧ q.lists.items.val = [x]

theorem list_slots (r : Rep) :
    r.lists ⦃ s => ∀ x, s.val = [x] → ∃ f p, r = .Plain f p ∧ p.lists.items.val = [x] ⦄ := by
  cases r <;> simp only [Rep.lists,spec_ok]
  · intro x h; cases h
  · intro x h; cases h
  · intro x h; rw [deref_val] at h; exact ⟨_,_,rfl,h⟩

set_option maxHeartbeats 800000 in
theorem share_spec (A : At nodes c w R E id π pi W heap ps)
    (rep : Rep) {reads : IdSet} (hits : PlacesOf ps reads (· ∈ rd)) :
    W.share_elements pi rep reads ⦃ b => b = true → SharedRead W π ps rd rep reads w ⦄ := by
  have K := A.known.core
  unfold eval.query.world.World.share_elements
  refine spec_bind (core.cmp.PartialEq.ne.trait_default.spec _ _ _ ?_) ?_
  · show eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq W.kind .Widening ⦃ _ ⦄
    rw [QueryGraph.kind_eq',spec_ok]; simp
  rintro (_|_) neq
  case true => simp
  have wide : ¬ w.cut := by
    intro cut
    rw [K.kind.mpr cut] at neq
    simp at neq
  obtain ⟨n,node⟩ := ExprRep.node A.rep.2
  rw [← K.nodesEq] at node
  simp only [Bool.false_eq_true,↓reduceIte,vec_index_ok node,bind_ok]
  cases n <;> simp only [spec_ok,Bool.false_eq_true,false_implies]
  rename_i label
  have named : ∃ l, π.expr = .name l := by
    rw [K.nodesEq] at node
    have ofName : ∀ {i e}, ExprRep nodes i e → nodes[i]? = some (.Name label) →
        ∃ l, e = .name l := by
      intro i e repr same
      cases repr <;> simp_all only [Option.some.injEq,reduceCtorEq]; exact ⟨_,rfl⟩
    exact ofName A.rep.2 node
  split
  · simp
  rename_i len
  obtain ⟨i,one⟩ := List.length_eq_one_iff.mp (show reads.items.val.length = 1 by scalar_tac)
  obtain ⟨xs,ix,room,hit⟩ := hits
  rw [← ix.1,one,List.map_singleton] at room hit
  have valid := room i.val (by simp)
  have pos := List.getElem?_eq_getElem valid
  refine spec_bind (list_slots rep) ?_
  intro s left
  split
  · simp
  rename_i size
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp (show s.val.length = 1 by scalar_tac)
  have first : reads.items.val[(0#usize).val]? = some i := by simp [one]
  have ok := List.getElem?_eq_getElem (show i.val < W.finished.val.length by rw [K.finishedLen]; exact valid)
  rw [vec_index_ok first,bind_ok,vec_index_ok ok,bind_ok]
  have fin : i.val < W.finished.val.length := by rw [K.finishedLen]; exact valid
  cases flag : W.finished.val[i.val] with
  | false => simp
  | true =>
    rw [flag] at ok
    simp only [↓reduceIte]
    refine spec_bind (placeTable_record_spec K.table valid) ?_
    intro r get
    refine spec_bind (list_slots r.rep) ?_
    intro t right
    cases localCopy : r.shared with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      split
      case isFalse => simp
      rename_i count
      obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp (show t.val.length = 1 by scalar_tac)
      have fy : t.val[(0#usize).val]? = some y := by simp [hy]
      have fx : s.val[(0#usize).val]? = some x := by simp [hx]
      simp only [slice_index_ok fy,slice_index_ok fx,bind_ok,spec_ok,decide_eq_true_eq]
      intro same
      subst y
      obtain ⟨f,p,lp,px⟩ := left x hx
      obtain ⟨g,q,rq,qx⟩ := right x hy
      refine ⟨wide,named,i,_,r,f,g,p,q,x,one,pos,?_,ok,get,localCopy,lp,rq,px,qx⟩
      intro σ
      simp only [hit,List.mem_singleton,exists_eq_left,pos,Option.some.injEq,eq_comm]

end Lemma.Link.WorldEnsure
