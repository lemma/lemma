module
public import Proofs.Heap.Slots
public import Proofs.Plan.OccParts
public import Specification.Ir.Query

/-! **`strict_parts`** (`machine.rs`) gives the ids of the strict parts
of the expression of a node (`Expr.strictParts`): `strictIds` of the node, each the node of the
matching part (`strictIds_rep`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryRequired

open Lemma.Ir Lemma.Link

/-- The ids that `strict_parts` gives for a node. -/
def strictIds : ir.program.Node → List Nat
  | .Prim _ es => ids es
  | .Range a b => [a.val, b.val]
  | .Member a b => [a.val, b.val]
  | .Append a b => [a.val, b.val]
  | .Top a b => [a.val, b.val]
  | .Lower x => [x.val]
  | .Upper x => [x.val]
  | .First x => [x.val]
  | .Last x => [x.val]
  | .Unique x => [x.val]
  | .Index x => [x.val]
  | .Lookup t ks => t.val :: ids ks
  | .Unit fs => fs.val.map (·.instance.val)
  | .Map l _ => [l.val]
  | .Filter l _ => [l.val]
  | .Sort l _ _ => [l.val]
  | .Find l _ => [l.val]
  | .Any l _ => [l.val]
  | .All l _ => [l.val]
  | .Sum l _ _ => [l.val]
  | .Product l _ => [l.val]
  | _ => []

open plan.occurrences.Direct.Insts eval.query.machine HeapSpec

theorem append_parts_spec (out : alloc.vec.Vec Usize) (parts : Slice Usize)
    (room : out.val.length + parts.val.length ≤ Usize.max) :
    append_parts (Lemma_irPlanTypingSlot _) out parts () ⦃ r =>
      r.1 = .Ok () ∧ r.2.1.val = out.val ++ parts.val ⦄ := by
  unfold append_parts append_parts_loop
  apply loop.spec_decr_nat
    (measure := fun q => parts.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ parts.val.length ∧
      q.1.val.length = out.val.length + q.2.2.val ∧
      out.val ++ parts.val = q.1.val ++ parts.val.drop q.2.2.val)
  · rintro ⟨v,⟨⟩,j⟩ ⟨le,len,same⟩
    dsimp only at le len same
    simp only [append_parts_loop.body,Lemma_irPlanTypingSlot.store,Std.bind_assoc,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    split
    · rename_i h
      have inside : j.val < parts.val.length := h
      rw [slice_index_ok (List.getElem?_eq_getElem inside),bind_ok]
      refine spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) ?_
      intro dst pushed
      obtain ⟨next,inc,eq⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      have nv : next.val = j.val + 1 := by simpa using eq
      rw [inc,bind_ok,spec_ok]
      simp only [pushed,nv,List.length_append,List.length_singleton]
      refine ⟨⟨by omega,by omega,?_⟩,by omega⟩
      rw [same,List.drop_eq_getElem_cons inside,List.append_assoc,List.singleton_append]
    · rename_i h
      have ge : parts.val.length ≤ j.val := by scalar_tac
      rw [List.drop_of_length_le ge,List.append_nil] at same
      exact (spec_ok _).mpr ⟨rfl,same.symm⟩
  · simp

/-- The factor loop appends the remaining instances in their original order. -/
theorem strict_parts_loop_spec (fs : alloc.vec.Vec ir.program.Factor) (out : alloc.vec.Vec Usize)
    (i : Usize) (hi : i.val ≤ fs.val.length) (hlen : out.val.length = i.val) :
    try_strict_parts_loop (Lemma_irPlanTypingSlot _) fs () out i ⦃ r =>
      ∃ v, r.1 = .Ok v ∧ v.val = out.val ++ (fs.val.drop i.val).map (·.instance) ⦄ := by
  unfold try_strict_parts_loop
  apply loop.spec_decr_nat
    (measure := fun q => fs.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ fs.val.length ∧ q.2.1.val.length = q.2.2.val ∧
      out.val ++ (fs.val.drop i.val).map (·.instance) =
        q.2.1.val ++ (fs.val.drop q.2.2.val).map (·.instance))
  · rintro ⟨⟨⟩,v,j⟩ ⟨le,len,same⟩
    dsimp only at le len same
    simp only [try_strict_parts_loop.body,Lemma_irPlanTypingSlot.store,Std.bind_assoc,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    split
    · rename_i h
      have inside : j.val < fs.val.length := h
      have room : fs.val.length ≤ Usize.max := fs.property
      rw [vec_index_ok (List.getElem?_eq_getElem inside),bind_ok]
      refine spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) ?_
      intro dst pushed
      obtain ⟨next,inc,eq⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      have nv : next.val = j.val + 1 := by simpa using eq
      rw [inc,bind_ok,spec_ok]
      simp only [pushed,nv,List.length_append,List.length_singleton]
      refine ⟨⟨by omega,by omega,?_⟩,by omega⟩
      rw [same,List.drop_eq_getElem_cons inside,List.map_cons,List.append_assoc,List.singleton_append]
    · rename_i h
      have ge : fs.val.length ≤ j.val := by scalar_tac
      rw [List.drop_of_length_le ge,List.map_nil,List.append_nil] at same
      exact (spec_ok _).mpr ⟨v,rfl,same.symm⟩
  · exact ⟨hi,hlen,rfl⟩

theorem try_strict_parts_spec (n : ir.program.Node) (room : (strictIds n).length ≤ Usize.max) :
    try_strict_parts (Lemma_irPlanTypingSlot _) n () ⦃ r =>
      ∃ v, r.1 = .Ok v ∧ v.val.map (·.val) = strictIds n ⦄ := by
  cases n <;>
    simp only [try_strict_parts,eval.query.world.body_op,bind_ok,strictIds,Lemma_irPlanTypingSlot.store,
      Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  case Unit fs =>
    refine spec_mono (strict_parts_loop_spec fs (alloc.vec.Vec.new Usize) 0#usize (by simp)
      (by simp)) ?_
    rintro r ⟨v,hv,eq⟩
    exact ⟨v,hv,by simp [eq,Function.comp_def]⟩
  case Prim o es =>
    refine spec_bind (append_parts_spec _ _ (by simp [alloc.vec.Vec.deref])) ?_
    rintro ⟨r,v,⟨⟩⟩ ⟨ok,eq⟩
    dsimp only at ok eq
    subst r
    simp only [uncurry,bind_ok,spec_ok]
    exact ⟨v,rfl,by simp [eq,ids,alloc.vec.Vec.deref]⟩
  case Lookup t ks =>
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac)) ?_
    intro out pushed
    refine spec_bind (append_parts_spec _ _ (by
      simp only [strictIds,List.length_cons,ids,List.length_map] at room
      simp [pushed,alloc.vec.Vec.deref]; omega)) ?_
    rintro ⟨r,v,⟨⟩⟩ ⟨ok,eq⟩
    dsimp only at ok eq
    subst r
    simp only [uncurry,bind_ok,spec_ok]
    exact ⟨v,rfl,by simp [eq,pushed,ids,alloc.vec.Vec.deref]⟩
  all_goals
    first
    | exact (spec_ok _).mpr ⟨_,rfl,rfl⟩
    | refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac)) ?_
      intro out pushed
      first
      | exact (spec_ok _).mpr ⟨out,rfl,by simp [pushed]⟩
      | refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [pushed]; scalar_tac)) ?_
        intro dst appended
        exact (spec_ok _).mpr ⟨dst,rfl,by simp [appended,pushed]⟩

theorem strict_parts_spec (n : ir.program.Node) (hroom : (strictIds n).length ≤ Usize.max) :
    eval.query.machine.strict_parts n ⦃ r => r.val.map (·.val) = strictIds n ⦄ := by
  unfold eval.query.machine.strict_parts
  refine spec_bind (try_strict_parts_spec n hroom) ?_
  rintro ⟨r,⟨⟩⟩ ⟨out,ok,eq⟩
  dsimp only at ok
  subst r
  exact (spec_ok _).mpr eq

theorem factors_rep_inst {nodes : List ir.program.Node} :
    ∀ (fs : List ir.program.Factor) {fl : List (Expr × Nat × Nat × Int)}, FactorsRep nodes fs fl →
      List.Forall₂ (ExprRep nodes) (fs.map (·.instance.val)) (fl.map (·.1))
  | [], _, h => by cases h; exact .nil
  | _ :: fs, _, h => by
    cases h with
    | cons he _ _ _ hr => exact .cons he (factors_rep_inst fs hr)

/-- **The ids of `strict_parts` are the nodes of the strict parts of the expression.** -/
theorem strictIds_rep {nodes : List ir.program.Node} {i : Nat} {e : Expr} {n : ir.program.Node}
    (he : ExprRep nodes i e) (hn : nodes[i]? = some n) :
    List.Forall₂ (ExprRep nodes) (strictIds n) e.strictParts := by
  cases he with
  | prim h he => rw [h] at hn; cases hn; exact he
  | range h hx hy => rw [h] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | member h hx hy => rw [h] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | append h hx hy => rw [h] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | top h hx hy => rw [h] at hn; cases hn; exact .cons hx (.cons hy .nil)
  | lower h hx => rw [h] at hn; cases hn; exact .cons hx .nil
  | upper h hx => rw [h] at hn; cases hn; exact .cons hx .nil
  | first h hx => rw [h] at hn; cases hn; exact .cons hx .nil
  | last h hx => rw [h] at hn; cases hn; exact .cons hx .nil
  | unique h hx => rw [h] at hn; cases hn; exact .cons hx .nil
  | index h hx => rw [h] at hn; cases hn; exact .cons hx .nil
  | lookup h hx he => rw [h] at hn; cases hn; exact .cons hx he
  | map h hx hy => rw [h] at hn; cases hn; exact .cons hx .nil
  | filter h hx hy => rw [h] at hn; cases hn; exact .cons hx .nil
  | sort h hx hy => rw [h] at hn; cases hn; exact .cons hx .nil
  | find h hx hy => rw [h] at hn; cases hn; exact .cons hx .nil
  | any h hx hy => rw [h] at hn; cases hn; exact .cons hx .nil
  | all h hx hy => rw [h] at hn; cases hn; exact .cons hx .nil
  | sum h hx hy => rw [h] at hn; cases hn; exact .cons hx .nil
  | product h hx hy => rw [h] at hn; cases hn; exact .cons hx .nil
  | unit h hf =>
    rw [h] at hn; cases hn
    exact factors_rep_inst _ hf
  | boolean h => rw [h] at hn; cases hn; exact .nil
  | number h => rw [h] at hn; cases hn; exact .nil
  | text h => rw [h] at hn; cases hn; exact .nil
  | givenNone h => rw [h] at hn; cases hn; exact .nil
  | givenSome h => rw [h] at hn; cases hn; exact .nil
  | self h => rw [h] at hn; cases hn; exact .nil
  | «name» h => rw [h] at hn; cases hn; exact .nil
  | binder h => rw [h] at hn; cases hn; exact .nil
  | project h => rw [h] at hn; cases hn; exact .nil
  | apply h => rw [h] at hn; cases hn; exact .nil
  | and h => rw [h] at hn; cases hn; exact .nil
  | or h => rw [h] at hn; cases hn; exact .nil
  | choose h => rw [h] at hn; cases hn; exact .nil
  | violate h => rw [h] at hn; cases hn; exact .nil
  | list h => rw [h] at hn; cases hn; exact .nil
  | sizeOf h => rw [h] at hn; cases hn; exact .nil
  | isVeto h _ => rw [h] at hn; cases hn; exact .nil

end Lemma.Link.QueryRequired
