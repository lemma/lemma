module
public import Proofs.Plan.OccParts
public import Specification.Ir.Query

/-! **`strict_parts`** (`machine.rs`) gives the ids of the strict parts
of the expression of a node (`Expr.strictParts`): `strictIds` of the node, each the node of the
matching part (`strictIds_rep`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryMust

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

theorem ext_one_spec (a : Usize) :
    (do
      let s ← lift (Array.to_slice (Array.make 1#usize [a]))
      alloc.vec.Vec.extend_from_slice core.clone.CloneUsize (alloc.vec.Vec.new Usize) s) ⦃ r =>
      r.val.map (·.val) = [a.val] ⦄ := by
  have h := extend_usize_spec (alloc.vec.Vec.new Usize) (Array.make 1#usize [a] (by simp)).to_slice
    (by simp; scalar_tac)
  obtain ⟨v, hv, hp⟩ := Lemma.Proofs.spec_imp_exists h
  simp only [lift, bind_ok]
  rw [hv, spec_ok]
  simp [hp]

theorem ext_two_spec (a b : Usize) :
    (do
      let s ← lift (Array.to_slice (Array.make 2#usize [a, b]))
      alloc.vec.Vec.extend_from_slice core.clone.CloneUsize (alloc.vec.Vec.new Usize) s) ⦃ r =>
      r.val.map (·.val) = [a.val, b.val] ⦄ := by
  have h := extend_usize_spec (alloc.vec.Vec.new Usize)
    (Array.make 2#usize [a, b] (by simp)).to_slice (by simp; scalar_tac)
  obtain ⟨v, hv, hp⟩ := Lemma.Proofs.spec_imp_exists h
  simp only [lift, bind_ok]
  rw [hv, spec_ok]
  simp [hp]

/-- The loop of `strict_parts` over the factors of a unit: their instances. -/
theorem strict_parts_loop_spec (fs : alloc.vec.Vec ir.program.Factor) (out : alloc.vec.Vec Usize)
    (i : Usize) (hi : i.val ≤ fs.val.length) (hlen : out.val.length = i.val) :
    eval.query.machine.strict_parts_loop fs out i ⦃ r =>
      r.val = out.val ++ (fs.val.drop i.val).map (·.instance) ⦄ := by
  unfold eval.query.machine.strict_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧ q.1.val.length = q.2.val ∧
      out.val ++ (fs.val.drop i.val).map (·.instance) =
        q.1.val ++ (fs.val.drop q.2.val).map (·.instance))
  · rintro ⟨o, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    unfold eval.query.machine.strict_parts_loop.body
    simp only []
    split
    · rename_i hc
      have hj' : j.val < fs.val.length := by simpa using hc
      have hfl : fs.val.length ≤ Usize.max := fs.property
      step as ⟨x, hx⟩
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · show j1.val ≤ fs.val.length
        scalar_tac
      · show o1.val.length = j1.val
        rw [ho1, hj1]
        simp [hl]
      · show out.val ++ (fs.val.drop i.val).map (·.instance) =
          o1.val ++ (fs.val.drop j1.val).map (·.instance)
        rw [he, ho1, hj1, List.drop_eq_getElem_cons hj', hx]
        simp only [List.map_cons, List.append_assoc, List.singleton_append]
      · show fs.val.length - j1.val < fs.val.length - j.val
        scalar_tac
    · rename_i hc
      simp only [spec_ok]
      have h1 : fs.val.length ≤ j.val := by simpa using hc
      rw [he, List.drop_of_length_le h1]
      simp
  · exact ⟨hi, hlen, rfl⟩

/-- **`strict_parts`** gives the ids `strictIds` of the node, with room for the ids of a lookup. -/
theorem strict_parts_spec (n : ir.program.Node) (hroom : (strictIds n).length ≤ Usize.max) :
    eval.query.machine.strict_parts n ⦃ r => r.val.map (·.val) = strictIds n ⦄ := by
  cases n <;>
    simp only [eval.query.machine.strict_parts, eval.query.world.body_op, bind_ok, spec_ok,
      strictIds]
  all_goals try first
    | exact ext_one_spec _
    | exact ext_two_spec _ _
    | rfl
  case Unit fs =>
    refine spec_mono (strict_parts_loop_spec fs (alloc.vec.Vec.new Usize) 0#usize (by simp)
      (by simp)) fun r hr => ?_
    simp [hr, alloc.vec.Vec.new]
  case Prim o es =>
    refine spec_mono (to_vec_usize_spec (alloc.vec.Vec.deref es)) fun r hr => ?_
    simp [hr, ids, alloc.vec.Vec.deref]
  case Lookup t ks =>
    have h1 := extend_usize_spec (alloc.vec.Vec.new Usize)
      (Array.make 1#usize [t] (by simp)).to_slice (by simp; scalar_tac)
    obtain ⟨o, ho, hov⟩ := Lemma.Proofs.spec_imp_exists h1
    simp only [lift, bind_ok]
    rw [ho, bind_ok]
    have hol : o.val = [t] := by simpa using hov
    refine spec_mono (extend_usize_spec o (alloc.vec.Vec.deref ks) (by
      simp only [strictIds, List.length_cons, ids, List.length_map] at hroom
      simp [hol, alloc.vec.Vec.deref]; omega)) fun r hr => ?_
    simp [hr, hol, ids, alloc.vec.Vec.deref]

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

end Lemma.Link.QueryMust
