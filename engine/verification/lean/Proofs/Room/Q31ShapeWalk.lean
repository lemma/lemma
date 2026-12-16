module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q30Shape

/-! `plan::room` (`query_room`), `shape_of`: the loop of the stack. The items at and below the top
stand for occurrences `S`; the occurrences visited `V` and those of `S` and below them are those of
the roots, in some order. Each step pops one occurrence and puts its children. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- A loop whose state carries a measure that each step lowers. -/
theorem loop_nat {α β : Type} (body : α → Result (ControlFlow α β)) (I : Nat → α → Prop)
    (post : β → Prop)
    (h : ∀ m x, I m x → body x ⦃ r => match r with
      | .cont y => ∃ m', m' < m ∧ I m' y
      | .done z => post z ⦄) : ∀ m x, I m x → loop body x ⦃ post ⦄ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx
    unfold loop
    apply spec_bind (h m x hx)
    intro r hr
    cases r with
    | cont y =>
      obtain ⟨m', hm', hy⟩ := hr
      exact ih m' hm' y hy
    | done z => simpa using hr

variable (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
  (A : Annotations) (N : Nat)

theorem length_le_occO (L : List Occ) : L.length ≤ (L.flatMap (occO P A N true)).length := by
  induction L with
  | nil => simp
  | cons o L ih =>
    rw [List.flatMap_cons, List.length_append, occO_eq]
    simp only [List.length_cons]
    omega

/-- The state of the loop of `shape_of`. -/
abbrev ShSt := alloc.vec.Vec (Usize × U128) × alloc.vec.Vec U128 ×
  alloc.vec.Vec (plan.occurrences.Occurrence × Bool) × Usize

/-- What the loop of `shape_of` keeps, with `m` the occurrences still to visit. -/
def ShInv (T : List Occ) (m : Nat) (q : ShSt) : Prop :=
  ∃ V S, q.2.2.2.val ≤ q.2.2.1.val.length ∧
    List.Forall₂ (SR rp ra P) (q.2.2.1.val.take q.2.2.2.val) S ∧
    (V ++ S.flatMap (occO P A N true)).Perm T ∧
    q.1.val.map (fun x => (x.1.val, x.2.val)) = (V.filterMap appF).map (fun x => (x.1, cl x.2)) ∧
    q.2.1.val.map (·.val) = (V.filterMap prodF).map cl ∧
    (S.flatMap (occO P A N true)).length = m

/-- What `shape_of` gives: the applications and the producers of the occurrences of `T`. -/
def ShPost (T : List Occ) (r : alloc.vec.Vec (Usize × U128) × alloc.vec.Vec U128) : Prop :=
  ∃ V : List Occ, V.Perm T ∧
    r.1.val.map (fun x => (x.1.val, x.2.val)) = (V.filterMap appF).map (fun x => (x.1, cl x.2)) ∧
    r.2.val.map (·.val) = (V.filterMap prodF).map cl

/-- One step after the applications: the producer, the children put on the stack. -/
theorem shape_rest (hin : BudgetInputs rp ra P A) (T : List Occ) (hT : T.length ≤ Usize.max)
    (V S' : List Occ) (x : Occ) (k : plan.occurrences.Occurrence) (b : Bool)
    (hSR : SR rp ra P (k, b) x) (node : ir.program.Node)
    (hnode : rp.exprs.nodes.val[k.expr.val]? = some node)
    (stack : alloc.vec.Vec (plan.occurrences.Occurrence × Bool)) (t1 : Usize)
    (htl : t1.val < stack.val.length)
    (hst : List.Forall₂ (SR rp ra P) (stack.val.take t1.val) S')
    (hperm : (V ++ (S' ++ [x]).flatMap (occO P A N true)).Perm T)
    (apps1 : alloc.vec.Vec (Usize × U128))
    (happs : apps1.val.map (fun x => (x.1.val, x.2.val)) =
      ((V ++ [x]).filterMap appF).map (fun x => (x.1, cl x.2)))
    (prods : alloc.vec.Vec U128)
    (hprods : prods.val.map (·.val) = (V.filterMap prodF).map cl) :
    (do
      let prods1 ← if b then alloc.vec.Vec.push prods k.frames else ok prods
      let body ← plan.room.pushes ra node k.ann
      let kids ← plan.room.kids_of rp ra k true
      let (stack1, top2) ← plan.room.shape_of_loop1_loop0 stack t1 node body kids 0#usize
      ok (cont (apps1, prods1, stack1, top2) : ControlFlow ShSt
        (alloc.vec.Vec (Usize × U128) × alloc.vec.Vec U128))) ⦃ r => match r with
      | .cont y => ∃ m', m' < ((S' ++ [x]).flatMap (occO P A N true)).length ∧
          ShInv rp ra P A N T m' y
      | .done _ => False ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  obtain ⟨hk, hb0, hhas⟩ := hSR
  have hb : b = x.prod := hb0
  have hpl := hperm.length_eq
  simp only [List.length_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hpl
  have hxo := occO_eq P A N true x
  have hxl : (occO P A N true x).length = 1 + ((kidOccs P A N true x).flatMap (occO P A N true)).length := by
    rw [hxo]; simp; omega
  have hS'l := length_le_occO P A N S'
  have hkl := length_le_occO P A N (kidOccs P A N true x)
  have hVl : V.length < Usize.max := by omega
  have hfV : (V.filterMap prodF).length ≤ V.length := List.length_filterMap_le _ _
  have hpr : prods.val.length = (V.filterMap prodF).length := by
    have := congrArg List.length hprods; simpa using this
  -- the producer
  have hprods1 : (if b then alloc.vec.Vec.push prods k.frames else ok prods) ⦃ p1 =>
      p1.val.map (·.val) = ((V ++ [x]).filterMap prodF).map cl ⦄ := by
    rw [List.filterMap_append]
    cases hxp : x.prod
    · have : prodF x = none := by simp [prodF, hxp]
      rw [hb, hxp]
      simp [this, hprods]
    · have : prodF x = some x.F := by simp [prodF, hxp]
      rw [hb, hxp]
      simp only [↓reduceIte]
      step with alloc.vec.Vec.push_spec prods k.frames (by omega) as ⟨p1, hp1⟩
      rw [hp1]
      simp [this, hprods, hk.2.2]
  apply spec_bind hprods1
  intro prods1 hp1
  step with pushes_spec hk.1 hnode k.ann x.a hk.2.1 as ⟨body, hbody⟩
  have hpl' : x.e.parts.length ≤ Usize.max := by
    have := hasExpr_parts_28 hrep hhas
    scalar_tac
  step with kids_of_spec P A N true hin k x hk hpl' as ⟨kids, hkids⟩
  have hkdl := hkids.length_eq
  have hS'len := hst.length_eq
  simp only [List.length_take] at hS'len
  step with shape_kids_spec rp ra P A N k x hk hhas node hnode body hbody kids hkids stack t1 S' hst
    (by omega) (by omega) as ⟨stack1, top2, htop2, htop2l, hst2⟩
  refine ⟨((S' ++ kidOccs P A N true x).flatMap (occO P A N true)).length, ?_,
    V ++ [x], S' ++ kidOccs P A N true x, htop2l, hst2, ?_, happs, hp1, rfl⟩
  · simp only [List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    omega
  · refine List.Perm.trans ?_ hperm
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, List.singleton_append]
    rw [hxo]
    refine List.Perm.append_left V ?_
    exact List.perm_middle.symm

end Lemma.Link.RoomQ
