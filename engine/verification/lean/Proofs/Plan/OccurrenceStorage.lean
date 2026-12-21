module
public import Proofs.Plan.ReportsShared
public import Proofs.Plan.RoomBuffers

/-! Required storage in the planner's occurrence walk. The stack length includes
stale entries above the active cursor. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir

namespace Lemma.Link

theorem layout_of_room {n stride : Nat} (room : 64 * n ≤ Usize.max)
    (size : stride ≤ 32) : n * stride < 2 ^ (Usize.numBits - 1) := by
  have fits := PlanRoom.words_layout (n := n) (stride := 8) room le_rfl
  apply lt_of_le_of_lt (Nat.mul_le_mul_left n size)
  omega

private theorem occurrence_layout {n stride : Nat} (room : n < nodeLimit)
    (size : stride ≤ 32) : n * stride < 2 ^ (Usize.numBits - 1) := by
  have limit := nodeLimit_room.1
  exact layout_of_room (by omega) size

variable {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
  {A : Annotations} {stride : Nat}

/-- The next output and every live child fit simultaneously in the occurrence
count. Stale stack storage is bounded separately, since it can be reused. -/
theorem OccPending.capacity {q : OccState} {T : List (Expr × Bool × Ann)}
    (pending : OccPending rp ra T q) :
    q.1.val.length + q.2.2.2.val ≤ T.length ∧ q.2.2.1.val.length ≤ T.length := by
  obtain ⟨out,items,produced,active,eq,top,stack⟩ := pending
  have left := produced.length_eq
  have right := active.length_eq
  rw [List.length_take] at right
  have remaining := flatMap_occOf_length items.reverse
  rw [List.length_reverse] at remaining
  have split := congrArg List.length eq
  rw [List.length_append] at split
  exact ⟨by omega,stack⟩

theorem occurrence_buffers {expr : Usize} {a e x}
    (hin : PlanInputs rp ra P A) (hHE : P.HasExpr e)
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (hX : AnnRefRep ra a x)
    (size : stride ≤ 32) :
    ∃ v, plan.occurrences.occurrences rp ra expr a = ok v ∧
      v.val.length * stride < 2 ^ (Usize.numBits - 1) ∧
      ∃ stack, (alloc.vec.Vec.new plan.occurrences.Occurrence).push
          ⟨expr,false,a⟩ = ok stack ∧
        Lemma.Machine.History (occBody rp ra) (fun q _ =>
          q.1.val.length + q.2.2.2.val ≤ v.val.length ∧
          q.2.2.1.val.length ≤ v.val.length ∧
          q.1.val.length * stride < 2 ^ (Usize.numBits - 1) ∧
          q.2.2.1.val.length * stride < 2 ^ (Usize.numBits - 1))
          (alloc.vec.Vec.new _,(),stack,1#usize) (.Ok (),v,()) := by
  obtain ⟨v,run,rep,stack,init,trace⟩ := occurrences_history hin hHE hE hX
  have space := AnnRefRep.size_lt hin.2.2.2.2.2.2 hin.2.2.2.1 hX
  have len := rep.length_eq
  have bound := occ_length_le x e
  refine ⟨v,run,occurrence_layout (by omega) size,stack,init,?_⟩
  have fit : ∀ q, OccPending rp ra (Expr.occ x e) q →
      q.1.val.length + q.2.2.2.val ≤ v.val.length ∧
      q.2.2.1.val.length ≤ v.val.length ∧
      q.1.val.length * stride < 2 ^ (Usize.numBits - 1) ∧
      q.2.2.1.val.length * stride < 2 ^ (Usize.numBits - 1) := by
    intro q pending
    obtain ⟨out,storage⟩ := pending.capacity
    exact ⟨by omega,by omega,occurrence_layout (by omega) size,occurrence_layout (by omega) size⟩
  generalize (alloc.vec.Vec.new plan.occurrences.Occurrence,(),stack,1#usize) = start at trace ⊢
  clear run init rep
  generalize ((core.result.Result.Ok () : core.result.Result Unit eval.storage.Stop),v,()) = result at trace ⊢
  induction trace with
  | stop call cost => exact .stop call (fit _ cost)
  | more call cost _ ih => exact .more call (fit _ cost) ih

theorem definition_layout (rep : ProgramRep rp P) (fit : P.Fits) (small : stride ≤ 24) :
    rp.definitions.val.length * stride < 2 ^ (Usize.numBits - 1) := by
  have room := fit.1
  rw [wordLimit_usize] at room
  unfold Program.size at room
  rw [rep.1.length_eq]
  exact layout_of_room (by omega) (by omega)

/-- The output already holds prior roots. An active visit has room for
its next element within the total bound for this definition. -/
theorem OccPending.next_layout {q : OccState} {T : List (Expr × Bool × Ann)}
    (pending : OccPending rp ra T q) (active : 0 < q.2.2.2.val)
    (space : T.length < nodeLimit) (size : stride ≤ 32) :
    (q.1.val.length + 1) * stride < 2 ^ (Usize.numBits - 1) ∧
    q.2.2.1.val.length * stride < 2 ^ (Usize.numBits - 1) := by
  obtain ⟨output,stack⟩ := pending.capacity
  exact ⟨occurrence_layout (by omega) size,occurrence_layout (by omega) size⟩

/-- Two vectors, an application count and a distinctness flag fit eight native words. -/
theorem directory_layout (rep : ProgramRep rp P) (fit : P.Fits)
    (small : stride ≤ 8 * (Usize.numBits / 8)) :
    rp.definitions.val.length * stride < 2 ^ (Usize.numBits - 1) := by
  have width : Usize.numBits = System.Platform.numBits := by simp [Usize.numBits]
  rcases System.Platform.numBits_eq with bits | bits
  · have room := fit.1
    rw [wordLimit_usize] at room
    unfold Program.size at room
    rw [width,bits] at small
    rw [rep.1.length_eq]
    exact layout_of_room (by omega) (by omega)
  · have limit := fit.2.2.1.1
    unfold nameLimit at limit
    rw [rep.1.length_eq]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ small)
    rw [width,bits]
    norm_num
    omega

/-- The outer vector of definitions and every inner vector of occurrences
fit the signed byte limit. The two element types can have different strides. -/
theorem shared_buffers {F : plan.premises.Facts} {header : Nat}
    (hin : PlanInputs rp ra P A) (facts : plan.premises.Facts.new rp ra = ok F)
    (small : header ≤ 8 * (Usize.numBits / 8)) (size : stride ≤ 32) :
    ∃ sh, plan.Shared.new rp ra = ok sh ∧ sh.facts = F ∧
      sh.occs.val.length * header < 2 ^ (Usize.numBits - 1) ∧
      ∀ v ∈ sh.occs.val, v.walk.entries.val.length * stride < 2 ^ (Usize.numBits - 1) := by
  obtain ⟨sh,make,same,_,rep⟩ := shared_occs rp ra P A hin Produce.definitionOccurrences_proof F facts
  have rel := occsRep_zipIdx rep
  refine ⟨sh,make,same,?_,?_⟩
  · have length := rel.length_eq
    rw [List.length_zipIdx] at length
    rw [length, ← hin.1.1.length_eq]
    exact directory_layout hin.1 hin.2.2.2.2.1 small
  · intro v mem
    obtain ⟨⟨D,i⟩,atIndex,rows⟩ := ow_forall₂_mem_left rel mem
    have hD : P.definitions[i]? = some D := List.mem_zipIdx_iff_getElem?.mp atIndex
    have bound := rootsOf_size_le_spot (A := A) hD
    have fits := hin.2.2.2.2.2.1.2.1
    have length := rows.1.1.length_eq
    simp only [Definition.occs,Definition.roots,List.flatMap_map] at length
    have n := rootsOcc_length_le (D.rootsOf A i)
    exact occurrence_layout (by omega) size

/-- The operand list contains every part. The indexed view pairs only the prefix
that has annotation evidence. Its size bounds the children added to the stack. -/
theorem child_buffers {o : plan.occurrences.Occurrence} {e : Expr} {x : Ann} {word : Nat}
    (hin : PlanInputs rp ra P A) (has : P.HasExpr e)
    (expr : ExprRep rp.exprs.nodes.val o.expr.val e) (ann : AnnRefRep ra o.ann x)
    (small : word ≤ 8) (size : stride ≤ 32) :
    ∃ node parts count, ∃ kids : alloc.vec.Vec plan.occurrences.Occurrence, rp.exprs.nodes.val[o.expr.val]? = some node ∧
      plan.occurrences.node_parts node = ok parts ∧
      plan.ann_parts_len ra o.ann = ok count ∧ ChildView node ra o count count.val kids ∧
      List.Forall₂ (OccurrenceRep rp ra) kids.val (kidsOf o.in_body x e) ∧
      parts.val.length * word < 2 ^ (Usize.numBits - 1) ∧
      kids.val.length * stride < 2 ^ (Usize.numBits - 1) := by
  obtain ⟨node,get⟩ := ExprRep.node expr
  have fit := hin.2.2.2.2.1
  have partsBound := ((Program.largest_spec fit.2.2.1).2.2 e has).1
  have limit := fit.1
  rw [wordLimit_usize] at limit
  unfold Program.size at limit
  have rel := ExprRep.parts_rep expr get
  have pl := rel.length_eq
  obtain ⟨parts,call,ids⟩ := node_parts_ids node (by omega)
  have length := (forall₂_ids_parts ids rel).length_eq
  obtain ⟨node1,count,kids,atNode,run,_,rep,_,view⟩ :=
    children_view (rp := rp) hin.2.2.2.1 o e x expr ann (by omega)
  rw [get] at atNode
  cases atNode
  have n := rep.length_eq
  have tree := AnnRefRep.size_lt hin.2.2.2.2.2.2 hin.2.2.2.1 ann
  have children := flatMap_occOf_length (kidsOf o.in_body x e)
  have total := occB_length_le o.in_body x e
  rw [occB_unfold] at total
  simp only [List.length_cons] at total
  exact ⟨node,parts,count,kids,get,call,run,view,rep,layout_of_room (by omega) (by omega),
    occurrence_layout (by omega) size⟩

/-- The report pass can size its roots before looking at any annotation. -/
theorem root_layout {dl : Nat} {D : Definition} (fit : P.Fits)
    (hD : P.definitions[dl]? = some D) (size : stride ≤ 6 * (Usize.numBits / 8)) :
    (D.rootsOf A dl).length ≤ stepRoom ∧
      (D.rootsOf A dl).length * stride < 2 ^ (Usize.numBits - 1) := by
  have item := List.mem_of_getElem? hD
  have members : D.members.length ≤ P.memberCount :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨D,item,rfl⟩)
  have rows : (D.tables.map fun t => t.rows.length).sum ≤ P.rowCount :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨D,item,rfl⟩)
  have count : (D.rootsOf A dl).length = D.members.length +
      (D.tables.map fun t => t.rows.length).sum := by
    rw [rootsOf_eq,List.length_append,List.length_flatMap]
    simp only [memberRoots,memberRootsL,List.length_map,tableRoots_length]
  have space := fit.1
  rw [wordLimit_usize] at space
  unfold Program.size at space
  refine ⟨by omega,?_⟩
  have width : Usize.numBits = System.Platform.numBits := by simp [Usize.numBits]
  rcases System.Platform.numBits_eq with bits | bits
  · apply layout_of_room (by omega)
    rw [width,bits] at size
    omega
  · have bounded := fit.2.2.1
    have m := (bounded.2.2.2.1 D item).1
    have r : P.rowCount < nameLimit := bounded.2.2.2.2.1
    unfold nameLimit at m r
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ size)
    rw [width,bits]
    norm_num
    omega

def rootCount (rd : ir.program.Definition) : Nat :=
  rd.members.val.length + (rd.tables.val.map PlanRoom.rows).sum

/-- Starting the planner's row counter at the member count gives the exact
reservation for this definition, even when some labels occur more than once. -/
theorem counted_roots {d : Usize} {dl : Nat} {D : Definition}
    (prog : ProgramRep rp P) (fit : P.Fits) (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) :
    ∃ rd n, rp.definitions.val[d.val]? = some rd ∧
      plan.room.count_rows (alloc.vec.Vec.len rd.members) (alloc.vec.Vec.deref rd.tables) =
        ok (.Ok n) ∧ n.val = (D.rootsOf A dl).length ∧ n.val = rootCount rd := by
  obtain ⟨rd,get,rep⟩ := PremDef_of_rep prog hd hD
  have total := PlanRoom.definition_sum (List.Forall₂.cons rep List.Forall₂.nil)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    PlanRoom.definitionItems,rep.1.length_eq,rep.2.2.length_eq] at total
  have size : (D.rootsOf A dl).length =
      rd.members.val.length + (rd.tables.val.map PlanRoom.rows).sum := by
    rw [rootsOf_eq,List.length_append,List.length_flatMap,rep.1.length_eq]
    simp only [memberRoots,memberRootsL,List.length_map,tableRoots_length]
    omega
  have limit := (root_layout (A := A) fit hD (Nat.zero_le _)).1
  have small : (alloc.vec.Vec.len rd.members).val ≤ stepRoom := by
    change rd.members.val.length ≤ stepRoom
    omega
  obtain ⟨r,call,post⟩ := Lemma.Proofs.spec_imp_exists
    (PlanRoom.count_rows_spec _ (alloc.vec.Vec.deref rd.tables) small)
  rw [Lemma.Proofs.deref_val] at post
  change PlanRoom.Counted (rd.members.val.length + (rd.tables.val.map PlanRoom.rows).sum) r at post
  rw [← size] at post
  cases r with
  | Err reason =>
    have over := post.2
    omega
  | Ok n => exact ⟨rd,n,get,call,post.1,post.1.trans size⟩

/-- A root contains a label option, an expression index and an annotation
reference. On a wide target the format's name bound covers all five words. -/
theorem root_buffer {d : Usize} {dl : Nat} {D : Definition}
    (hin : PlanInputs rp ra P A) (hd : NatRep d dl) (hD : P.definitions[dl]? = some D)
    (size : stride ≤ 6 * (Usize.numBits / 8)) :
    ∃ roots, plan.occurrences.roots_of rp ra d = ok roots ∧
      roots.val.length * stride < 2 ^ (Usize.numBits - 1) := by
  obtain ⟨roots,run,rep⟩ := Lemma.Proofs.spec_imp_exists (roots_spec rp ra P A hin d dl D hd hD)
  refine ⟨roots,run,?_⟩
  rw [rep.length_eq]
  exact (root_layout hin.2.2.2.2.1 hD size).2

end Lemma.Link
