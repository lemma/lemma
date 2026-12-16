module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q31ShapeWalk

/-! `plan::room` (`query_room`), `shape_of`: a step of its stack and the whole walk. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
  (A : Annotations) (N : Nat)

/-- A step of the loop of `shape_of`. -/
theorem shape_step (hin : BudgetInputs rp ra P A) (T : List Occ) (hT : T.length ≤ Usize.max) :
    ∀ m (q : ShSt), ShInv rp ra P A N T m q →
      (fun ((apps1, prods1, stack1, top1) : ShSt) => plan.room.shape_of_loop1.body rp.exprs.nodes
        rp.exprs.slots rp.definitions rp.measures rp.root ra rp.exprs.nodes apps1 prods1 stack1 top1) q
        ⦃ r => match r with
        | .cont y => ∃ m', m' < m ∧ ShInv rp ra P A N T m' y
        | .done z => ShPost T z ⦄ := by
  rintro m ⟨apps, prods, stack, top⟩ ⟨V, S, htl, hst, hperm, happs, hprods, hm⟩
  dsimp only at htl hst hperm happs hprods hm ⊢
  unfold plan.room.shape_of_loop1.body
  have hSl : S.length = top.val := by
    have := hst.length_eq; simp only [List.length_take] at this; omega
  by_cases ht : top > 0#usize
  · simp only [ht, ↓reduceIte]
    have ht' : 0 < top.val := by scalar_tac
    step as ⟨t1, ht1⟩
    have hti : t1.val < stack.val.length := by omega
    step as ⟨k, b, hkb0⟩
    have hkb : stack.val[t1.val]? = some (k, b) := by
      rw [List.getElem?_eq_getElem hti]; simp only [Option.some.injEq]
      exact hkb0.symm
    have hxS : t1.val < S.length := by omega
    obtain ⟨x, hx⟩ : ∃ x, S[t1.val]? = some x := ⟨_, List.getElem?_eq_getElem hxS⟩
    have hSR : SR rp ra P (k, b) x := by
      obtain ⟨a, ha, hra⟩ := forall₂_getElem?' hst hx
      have : (stack.val.take top.val)[t1.val]? = some (k, b) := by
        rw [List.getElem?_take]; simp [show t1.val < top.val by omega, hkb]
      rw [this] at ha
      cases ha
      exact hra
    have hdrop : S.drop t1.val = [x] := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_drop]
      cases i with
      | zero => simpa using hx
      | succ i =>
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp)]
    have hSeq : S = S.take t1.val ++ [x] := by
      rw [← hdrop]; exact (List.take_append_drop _ _).symm
    have hst' : List.Forall₂ (SR rp ra P) (stack.val.take t1.val) (S.take t1.val) := by
      have := List.forall₂_take t1.val hst
      rwa [List.take_take, min_eq_left (by omega)] at this
    rw [hSeq] at hperm hm
    obtain ⟨node, hnode⟩ := exprRep_node hSR.1.1
    rw [vec_idx k.expr hnode]
    simp only [bind_ok]
    have hrest := fun apps1 happs1 => shape_rest rp ra P A N hin T hT V (S.take t1.val) x k b hSR
      node hnode stack t1 hti hst' hperm apps1 happs1 prods hprods
    have hpost : ∀ r : ControlFlow ShSt (alloc.vec.Vec (Usize × U128) × alloc.vec.Vec U128),
        (match r with
          | .cont y => ∃ m', m' < ((S.take t1.val ++ [x]).flatMap (occO P A N true)).length ∧
              ShInv rp ra P A N T m' y
          | .done _ => False) →
        (match r with
          | .cont y => ∃ m', m' < m ∧ ShInv rp ra P A N T m' y
          | .done z => ShPost T z) := by
      intro r hr
      cases r with
      | cont y => obtain ⟨m', h1, h2⟩ := hr; exact ⟨m', by omega, h2⟩
      | done z => exact hr.elim
    have hVl : V.length < Usize.max := by
      have := hperm.length_eq
      simp only [List.length_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, occO_eq P A N true x, List.length_cons] at this
      omega
    have hal : apps.val.length ≤ V.length := by
      have := congrArg List.length happs
      simp only [List.length_map] at this
      rw [this]
      exact List.length_filterMap_le _ _
    rcases node_apply_cases hSR.1.1 hnode with ⟨g, nm, args, rfl, nl, ars, hxe⟩ | ⟨hne, hne'⟩
    · simp only
      step with alloc.vec.Vec.push_spec apps (g, k.frames) (by omega) as ⟨apps1, happs1⟩
      refine spec_mono (hrest apps1 ?_) hpost
      rw [happs1, List.filterMap_append, List.filterMap_cons, appF_apply x hxe]
      simp [happs, hSR.1.2.2]
    · have hrest' := hrest apps (by rw [List.filterMap_append, List.filterMap_cons, appF_none x hne']; simp [happs])
      cases node <;>
        first
        | exact absurd rfl (hne _ _ _)
        | (simp only [bind_ok]; exact spec_mono hrest' hpost)
  · simp only [ht, ↓reduceIte, spec_ok]
    have h0 : top.val = 0 := by scalar_tac
    have hS0 : S = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hS0] at hperm
    exact ⟨V, by simpa using hperm, happs, hprods⟩

/-- The loop that puts the roots on the stack, one frame each. -/
theorem shape_init_spec (p : Usize) (D : Definition) (hD : P.definitions[p.val]? = some D)
    (E : Env) (roots : alloc.vec.Vec plan.occurrences.Root)
    (hroots : List.Forall₂ (RootLRep rp ra) roots.val (D.rootsOf A p.val)) :
    plan.room.shape_of_loop0 roots (alloc.vec.Vec.new (plan.occurrences.Occurrence × Bool)) 0#usize
      ⦃ st => List.Forall₂ (SR rp ra P) st.val ((D.roots A p.val).map (rootO E p.val 1)) ⦄ := by
  have hDm : D ∈ P.definitions := List.mem_of_getElem? hD
  have hrl := hroots.length_eq
  have hrl' : (D.roots A p.val).length = roots.val.length := by simp [Definition.roots, hrl]
  unfold plan.room.shape_of_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (plan.occurrences.Occurrence × Bool) × Usize) =>
      roots.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ roots.val.length ∧
      List.Forall₂ (SR rp ra P) q.1.val (((D.roots A p.val).map (rootO E p.val 1)).take q.2.val))
  · rintro ⟨st, r⟩ ⟨hr, hst⟩
    dsimp only at hr hst ⊢
    unfold plan.room.shape_of_loop0.body
    by_cases hrl2 : r < alloc.vec.Vec.len roots
    · have hr' : r.val < roots.val.length := (vec_len_lt roots r).mp hrl2
      simp only [hrl2, ↓reduceIte, alloc.vec.Vec.index_slice_index]
      rw [vec_idx r (List.getElem?_eq_getElem hr')]
      simp only [bind_ok]
      have hstl : st.val.length = r.val := by
        have := hst.length_eq; simp at this; omega
      step with alloc.vec.Vec.push_spec st _ (by have := roots.property; scalar_tac) as ⟨st1, hst1⟩
      step as ⟨r1, hr1⟩
      refine ⟨by omega, ?_, by omega⟩
      have hrx : r.val < (D.rootsOf A p.val).length := by omega
      have hx := get_of_forall₂ hroots r.val hr' hrx
      have hxm : (D.rootsOf A p.val)[r.val] ∈ D.rootsOf A p.val := List.getElem_mem hrx
      rw [hst1, hr1, List.take_add_one]
      have hget : ((D.roots A p.val).map (rootO E p.val 1))[r.val]? =
          some (rootO E p.val 1 (D.rootsOf A p.val)[r.val].2) := by
        simp [Definition.roots, hrx]
      rw [hget]
      simp only [Option.toList_some]
      refine List.rel_append hst (List.Forall₂.cons ⟨⟨hx.1.1, hx.1.2, ?_⟩, rfl,
        rootsOf_has P A p.val D hDm _ hxm⟩ List.Forall₂.nil)
      simp [rootO, cl_one]
    · have hr' : ¬ r.val < roots.val.length := fun h => hrl2 ((vec_len_lt roots r).mpr h)
      simp only [hrl2, ↓reduceIte, spec_ok]
      have : r.val = roots.val.length := by omega
      rw [this, ← hrl', List.take_of_length_le (by simp)] at hst
      exact hst
  · exact ⟨by simp, by simp [alloc.vec.Vec.new]⟩

/-- `shape_of`: the applications, with their frames, and the frames of the producers of the
occurrences of the roots of `p` with one frame each, in some order. -/
theorem shape_of_spec (hin : BudgetInputs rp ra P A) (p : Usize) (D : Definition)
    (hD : P.definitions[p.val]? = some D) (E : Env)
    (hT : ((D.roots A p.val).flatMap fun x => occO P A N true (rootO E p.val 1 x)).length ≤
      Usize.max) :
    plan.room.shape_of rp ra p ⦃ s =>
      ShPost ((D.roots A p.val).flatMap fun x => occO P A N true (rootO E p.val 1 x))
        (s.apps, s.prods) ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hpd : p.val < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
  have hplt : p.val < nameLimit := by have := hrep.2.2.1.1; omega
  unfold plan.room.shape_of
  step with lroots_of_spec rp ra P A hin p p.val D ⟨rfl, hplt⟩ hD as ⟨roots, hroots⟩
  step with shape_init_spec rp ra P A p D hD E roots hroots as ⟨st, hst⟩
  have hT' : ((D.roots A p.val).map (rootO E p.val 1)).flatMap (occO P A N true) =
      (D.roots A p.val).flatMap fun x => occO P A N true (rootO E p.val 1 x) := by
    rw [List.flatMap_map]
  have hinv : ShInv rp ra P A N ((D.roots A p.val).flatMap fun x => occO P A N true (rootO E p.val 1 x))
      (((D.roots A p.val).map (rootO E p.val 1)).flatMap (occO P A N true)).length
      (alloc.vec.Vec.new (Usize × U128), alloc.vec.Vec.new U128, st, alloc.vec.Vec.len st) := by
    refine ⟨[], (D.roots A p.val).map (rootO E p.val 1), by simp, ?_, by rw [hT']; simp, by simp [alloc.vec.Vec.new],
      by simp [alloc.vec.Vec.new], rfl⟩
    simpa using hst
  apply spec_bind (loop_nat _ _ (ShPost ((D.roots A p.val).flatMap fun x => occO P A N true (rootO E p.val 1 x)))
    (fun m q hq => by
      rcases q with ⟨a, b, c, d⟩
      have h := shape_step rp ra P A N hin _ hT m (a, b, c, d) hq
      dsimp only at h ⊢
      exact spec_mono h (fun r hr => by cases r <;> exact hr)) _ _ hinv)
  rintro ⟨apps, prods⟩ h
  simpa using h

end Lemma.Link.RoomQ
