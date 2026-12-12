module
public import Proofs.Room.Q29Lin
public import Proofs.Room.Q23All

/-! `plan::room` (`query_room`), `shape_of`: the walk of the roots of a definition with one frame
each in a region (`Room.occWF` with `reg`), in the order of its stack: the applications with the
frames of each and the frames of each producer of elements. The occurrences it visits are those of
the roots, in some order. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- An application with its definition and frames. -/
def appF (o : Occ) : Option (Nat × Nat) :=
  match o.e with
  | .apply g _ _ => some (g, o.F)
  | _ => none

/-- A producer of elements with its frames. -/
def prodF (o : Occ) : Option Nat := if o.prod then some o.F else none

/-- An item of the stack of `shape_of` stands for an occurrence of the walk. -/
def SR (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (x : plan.occurrences.Occurrence × Bool) (o : Occ) : Prop :=
  KRep rp ra x.1 o ∧ x.2 = o.prod ∧ P.HasExpr o.e

/-- The node of an expression is an application exactly when the expression is one. -/
theorem node_apply_cases {nodes : List ir.program.Node} {id : Nat} {e : Expr} (he : ExprRep nodes id e)
    {node : ir.program.Node} (hn : nodes[id]? = some node) :
    (∃ g nm args, node = .Apply g nm args ∧ ∃ nl ars, e = .apply g.val nl ars) ∨
      ((∀ g nm args, node ≠ .Apply g nm args) ∧ ∀ f nl ars, e ≠ .apply f nl ars) := by
  by_cases hap : ∃ f nl ars, e = .apply f nl ars
  · obtain ⟨f, nl, ars, rfl⟩ := hap
    cases he with
    | apply h hd hn' ha =>
      rw [h] at hn
      cases hn
      exact Or.inl ⟨_, _, _, rfl, _, _, by rw [hd.1]⟩
  · refine Or.inr ⟨fun g nm args hnode => ?_, fun f nl ars h => hap ⟨f, nl, ars, h⟩⟩
    subst hnode
    cases he <;> simp_all

theorem appF_apply (o : Occ) {g nl : Nat} {ars : List (Nat × Expr)} (h : o.e = .apply g nl ars) :
    appF o = some (g, o.F) := by
  unfold appF; rw [h]

theorem appF_none (o : Occ) (h : ∀ f nl ars, o.e ≠ .apply f nl ars) : appF o = none := by
  unfold appF
  split
  · rename_i g nl ars he; exact absurd he (h g nl ars)
  · rfl

/-- `put`: the item at the top, over a stale one or pushed. -/
theorem put_item_spec {T : Type} (stack : alloc.vec.Vec T) (top : Usize) (g : T)
    (htl : top.val ≤ stack.val.length) (hcap : top.val < Usize.max) :
    (if top < alloc.vec.Vec.len stack then
        (do
          let (_, back) ← alloc.vec.Vec.index_mut_usize stack top
          ok (back g))
      else alloc.vec.Vec.push stack g) ⦃ r =>
      r.val.take (top.val + 1) = stack.val.take top.val ++ [g] ∧
      top.val + 1 ≤ r.val.length ⦄ := by
  split
  · rename_i h
    have h' : top.val < stack.val.length := (vec_len_lt stack top).mp h
    rw [vec_idx_mut top (List.getElem?_eq_getElem h')]
    simp only [bind_ok]
    apply (spec_ok (stack.set top g)).mpr
    rw [alloc.vec.Vec.set_val_eq]
    refine ⟨take_set_succ _ _ _ h', by simp; omega⟩
  · rename_i h
    have h' : ¬ top.val < stack.val.length := fun h2 => h ((vec_len_lt stack top).mpr h2)
    have he : top.val = stack.val.length := by omega
    step as ⟨s2, hs2⟩
    rw [hs2, he]
    simp

variable (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
  (A : Annotations) (N : Nat)

/-- The loop that puts the children of an occurrence on the stack. -/
theorem shape_kids_spec (k : plan.occurrences.Occurrence) (o : Occ)
    (hk : KRep rp ra k o) (hhas : P.HasExpr o.e) (node : ir.program.Node)
    (hn : rp.exprs.nodes.val[k.expr.val]? = some node) (body : Bool) (hbody : body = pushesL o.e o.a)
    (kids : alloc.vec.Vec plan.occurrences.Occurrence)
    (hkids : List.Forall₂ (KRep rp ra) kids.val (kidOccs P A N true o))
    (stack : alloc.vec.Vec (plan.occurrences.Occurrence × Bool)) (top : Usize) (pre : List Occ)
    (hst : List.Forall₂ (SR rp ra P) (stack.val.take top.val) pre) (htl : top.val ≤ stack.val.length)
    (hcap : top.val + kids.val.length ≤ Usize.max) :
    plan.room.shape_of_loop1_loop0 stack top node body kids 0#usize ⦃ r =>
      r.2.val = top.val + kids.val.length ∧ r.2.val ≤ r.1.val.length ∧
      List.Forall₂ (SR rp ra P) (r.1.val.take r.2.val) (pre ++ kidOccs P A N true o) ⦄ := by
  have hkl := hkids.length_eq
  unfold plan.room.shape_of_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (plan.occurrences.Occurrence × Bool) × Usize × Usize) =>
      kids.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ kids.val.length ∧ q.2.1.val = top.val + q.2.2.val ∧
      q.2.1.val ≤ q.1.val.length ∧
      List.Forall₂ (SR rp ra P) (q.1.val.take q.2.1.val) (pre ++ (kidOccs P A N true o).take q.2.2.val))
  · rintro ⟨st, tp, i⟩ ⟨hi, htp, htpl, hsti⟩
    dsimp only at hi htp htpl hsti ⊢
    unfold plan.room.shape_of_loop1_loop0.body
    by_cases hil : i < alloc.vec.Vec.len kids
    · have hil' : i.val < kids.val.length := (vec_len_lt kids i).mp hil
      simp only [hil, ↓reduceIte]
      have hik : i.val < (kidOccs P A N true o).length := by omega
      have KF := kidOccs_facts P A N true o i.val hik
      let c := (kidOccs P A N true o)[i.val]
      have hkp : (if body then (if i = 1#usize then plan.room.is_map node else ok false)
          else plan.room.is_list node) = ok c.prod := by
        rw [KF.prod, ← hbody]
        cases body
        · simp [is_list_spec hk.1 hn]
        · by_cases h1 : i = 1#usize
          · have : i.val = 1 := by rw [h1]; rfl
            simp [h1, is_map_spec hk.1 hn]
          · have : i.val ≠ 1 := fun h => h1 (by scalar_tac)
            simp [h1, this]
      rw [hkp]
      simp only [bind_ok]
      have hkx : kids.val[i.val]? = some kids.val[i.val] := List.getElem?_eq_getElem hil'
      have hkr : KRep rp ra kids.val[i.val] c := get_of_forall₂ hkids i.val hil' hik
      have hcHas : P.HasExpr c.e := hasExpr_partQ hhas (List.mem_of_getElem? KF.e)
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      rw [vec_idx i hkx]
      simp only [bind_ok]
      step with put_item_spec st tp (kids.val[i.val], c.prod) htpl (by omega) as ⟨st1, hst1, hst1l⟩
      step as ⟨tp1, htp1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      rw [htp1, hst1, hi1, List.take_add_one, List.getElem?_eq_getElem hik]
      simp only [Option.toList_some, ← List.append_assoc]
      exact List.rel_append hsti (List.Forall₂.cons ⟨hkr, rfl, hcHas⟩ List.Forall₂.nil)
    · have hil' : ¬ i.val < kids.val.length := fun h => hil ((vec_len_lt kids i).mpr h)
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = kids.val.length := by omega
      refine ⟨by omega, htpl, ?_⟩
      have htk : (kidOccs P A N true o).take i.val = kidOccs P A N true o := by
        rw [hie, hkl, List.take_length]
      rw [htk] at hsti
      exact hsti
  · exact ⟨by simp, by simp, htl, by simpa using hst⟩

end Lemma.Link.RoomQ
