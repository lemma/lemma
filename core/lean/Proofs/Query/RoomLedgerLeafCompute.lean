module
public import Proofs.Query.RoomLedgerAStep

/-! Place-table effects of the rule calls on a fixed walk operand. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Demand

/-- At these two node constructors the element, pick, body and key rules all return immediately. -/
structure LeafCalls (W : eval.query.world.World) (p : eval.outcome.Place) : Prop where
  element : ∀ h r s, W.element_rules h p r s = ok (.Ok (),W,h,r,s)
  pick : ∀ h r s, W.pick_rules h p r s = ok (.Ok (),W,h,r,s)
  body : ∀ h r s e, W.body_rules h p r s e = ok (.Ok (),W,h,r,s,e)
  key : ∀ h s, W.key_rules h p s = ok (.Ok (),W,h,s)
  member : ∀ h s e, W.member_elements h p s e = ok (.Ok (),W,h,e)
  picked : ∀ h e, W.picked_elements h p e = ok (.Ok (),W,h,e)
  last : ∀ h e, W.end_elements h p e = ok (.Ok (),W,h,e)
  find : ∀ h e, W.find_elements h p e = ok (.Ok (),W,h,e)

theorem leafCalls_of_expr {nodes π W p heap} (tables : W.ctx.program.exprs.nodes.val = nodes)
    (place : PlaceRep nodes heap p π)
    (shape : (∃ d n args, π.expr = .apply d n args) ∨ ∃ l fb, π.expr = .given l fb) :
    LeafCalls W p := by
  obtain ⟨Φ,x⟩ := π
  obtain ⟨_,expr⟩ := place
  have node : (∃ d n args, W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Apply d n args)) ∨
      ∃ l fb, W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given l fb) := by
    rw [tables]
    rcases shape with ⟨d,n,args,he⟩ | ⟨l,fb,he⟩ <;> change x = _ at he <;> subst x
    · cases expr with | apply h _ _ _ => exact .inl ⟨_,_,_,h⟩
    · cases expr with
      | givenNone h _ => exact .inr ⟨_,_,h⟩
      | givenSome h _ _ => exact .inr ⟨_,_,h⟩
  rcases node with ⟨d,n,args,hn⟩ | ⟨l,fb,hn⟩ <;> constructor
  all_goals first
    | exact fun _ _ _ _ => body_rules_none hn rfl
    | exact fun _ _ => key_rules_other hn (fun _ e => nomatch e) (fun _ e => nomatch e)
    | exact fun _ _ _ => member_elements_none hn rfl
    | exact fun _ _ => end_elements_none hn rfl
    | exact fun _ _ => find_elements_none hn rfl
    | intros; unfold eval.query.world.World.element_rules eval.query.astep.is_element
      simp [s1_node_index W.ctx p _ hn]
    | intros; unfold eval.query.world.World.pick_rules
      simp [s1_node_index W.ctx p _ hn,eval.query.world.picks_from]
    | intros; unfold eval.query.world.World.picked_elements
      simp [s1_node_index W.ctx p _ hn,eval.query.world.picks_from]

theorem leafCalls {nodes w π W p heap} (tables : W.ctx.program.exprs.nodes.val = nodes)
    (place : PlaceRep nodes heap p π) (leaf : LeafW w π) : LeafCalls W p := by
  apply leafCalls_of_expr tables place
  rcases leaf with app | ⟨l,fb,_,_,_,expr,_⟩
  · exact .inl app
  · exact .inr ⟨l,fb,expr⟩

theorem PlacesOf.empty_items {ps reads S} (places : PlacesOf ps reads S) (empty : ∀ p, ¬ S p) :
    reads.items.val = [] := by
  obtain ⟨xs,hs,valid,atSlot⟩ := places
  have nil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi =>
    empty _ ((atSlot _).mpr ⟨i,hi,List.getElem?_eq_getElem (valid i hi)⟩)
  simpa [nil] using hs.1

theorem pass_elements_empty {W : eval.query.world.World} {p reads} (empty : reads.items.val = [])
    (heap el) : W.pass_elements heap p reads el = ok (.Ok (),W,heap,el) := by
  unfold eval.query.world.World.pass_elements eval.query.world.World.pass_elements_loop
  rw [loop.eq_1]
  have stop : ¬ (0#usize < alloc.vec.Vec.len reads.items) := by
    simp [UScalar.lt_equiv,alloc.vec.Vec.len,empty]
  simp [eval.query.world.World.pass_elements_loop.body,stop]

/-- Adding the list elements may grow the heap. All subsequent world calls on a leaf preserve its table. -/
theorem LeafCalls.elements {W p} (leaf : LeafCalls W p) {heap rep reads el r}
    (empty : reads.items.val = []) (call : W.elements heap p rep reads el = ok r) : r.2.1 = W := by
  have next (state h e k) : thenE (ok (.Ok (),state,h,e)) k = k state h e := by
    simp only [thenE,bind_ok,Std.uncurry_apply_pair,branch_ok']
  rw [elements_eq] at call
  obtain ⟨⟨h1,e1⟩,built,_⟩ := (HeapSpec.bind_eq_ok _ _ _).mp call
  rw [built,bind_ok] at call
  change thenE (W.pass_elements h1 p reads e1) _ = ok r at call
  rw [pass_elements_empty empty,next,leaf.member,next,leaf.picked,next,leaf.last,next,leaf.find] at call
  simp only [Result.ok.injEq] at call
  subst r
  rfl

theorem slots_of_same_world {nodes heap heap' W W' w wid ps out T}
    (before : WorldRep nodes heap W w wid ps T) (after : WorldRep nodes heap' W' w wid out T)
    (pre : ps <+: out) (same : W' = W) : out = ps := by
  subst W'
  exact (pre.eq_of_length (before.table.1.length_eq.symm.trans after.table.1.length_eq)).symm

end Lemma.Link.QueryWorld
