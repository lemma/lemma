module

public import Proofs.Query.WorldForce
public import Proofs.Steps.GivenAccess

/-! **`flows`** (`world.rs`) is `Place.Flows`, exactly: whether a place passes the value of a place
that it reads on as its own. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.QueryTable

variable {nodes : List ir.program.Node}

/-! ## Ids of expressions and frames -/

/-- Two ids of expressions are equal exactly when the expressions are. -/
theorem exprId_eq_iff (hwe : WfExprs nodes) {a b : Usize} {x y : Expr}
    (ha : ExprRep nodes a.val x) (hb : ExprRep nodes b.val y) : a = b ↔ x = y := by
  constructor
  · rintro rfl
    exact Lemma.Link.TMFun.exprFun ha y hb
  · rintro rfl
    exact UScalar.eq_of_val_eq (hwe.2.1 _ _ _ ha hb)

/-- Two ids of frames are equal exactly when the frames are. -/
theorem frameId_eq_iff {heap : eval.heap.Heap} (hw : WfHeap nodes heap) {a b : Usize}
    {Φ Ψ : Frame} (ha : FrameRep nodes heap a.val Φ) (hb : FrameRep nodes heap b.val Ψ) :
    a = b ↔ Φ = Ψ := by
  constructor
  · rintro rfl
    exact Lists.frameFun ha Ψ hb
  · rintro rfl
    exact UScalar.eq_of_val_eq (hw.2.2.2.2.2.2.1 _ _ _ ha hb)

/-! ## `flows` -/

/-- The loop of `flows` over the branches of a `choose`: whether a value of a branch from `k` on is
the expression `i`, or `hit`. -/
theorem flows_loop_spec (i : Usize) (bs : alloc.vec.Vec ir.program.Branch) (hit : Bool)
    (k : Usize) (hk : k.val ≤ bs.val.length) :
    eval.query.world.flows_loop i bs hit k ⦃ r =>
      r = (hit || (bs.val.drop k.val).any fun b => decide (b.value = i)) ⦄ := by
  unfold eval.query.world.flows_loop
  apply loop.spec_decr_nat
    (measure := fun q : Bool × Usize => bs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ bs.val.length ∧
      (q.1 || (bs.val.drop q.2.val).any fun b => decide (b.value = i)) =
        (hit || (bs.val.drop k.val).any fun b => decide (b.value = i)))
  · rintro ⟨h1, k1⟩ ⟨hk1, hinv⟩
    dsimp only at hk1 hinv ⊢
    unfold eval.query.world.flows_loop.body
    cases h1 with
    | true =>
      simp only [↓reduceIte, spec_ok]
      rw [← hinv]
      simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k1 < alloc.vec.Vec.len bs
      · have hlt' : k1.val < bs.val.length := by scalar_tac
        simp only [hlt, ↓reduceIte]
        step as ⟨b, hb⟩
        step as ⟨k2, hk2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [← hinv, hk2, List.drop_eq_getElem_cons hlt']
        simp only [Bool.false_or, List.any_cons]
        rw [hb]
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : bs.val.length ≤ k1.val := by scalar_tac
        rw [← hinv, List.drop_eq_nil_of_le this]
        simp
  · exact ⟨hk, rfl⟩

/-- The values of the branches: an id is one exactly when its expression is one of the Lean. -/
theorem branches_value_iff (hwe : WfExprs nodes) {bs : List ir.program.Branch}
    {bl : List (Expr × Expr)} (hb : BranchesRep nodes bs bl) {i : Usize} {y : Expr}
    (hi : ExprRep nodes i.val y) :
    (bs.any fun b => decide (b.value = i)) = true ↔ y ∈ bl.map (·.2) := by
  induction bs generalizing bl with
  | nil => cases hb; simp
  | cons b bs ih =>
    cases hb with
    | cons hc hv hr =>
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.map_cons, List.mem_cons]
    rw [ih hr, exprId_eq_iff hwe hv hi]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

/-- A frame that `extend` makes: the frame extended and the operator. -/
theorem extend_exists_iff {I : Instance} {t : Thunk} {n : Nat} {e : Expr}
    {bl : List ((Thunk × Nat) × Expr)} {ol : Option Nat} {Φ : Frame} {op : Expr} :
    (∃ t' j', Frame.mk I (((t, n), e) :: bl) ol = Φ.extend op t' j') ↔
      Frame.mk I bl ol = Φ ∧ e = op := by
  obtain ⟨I', bl', ol'⟩ := Φ
  constructor
  · rintro ⟨t', j', h⟩
    simp only [Frame.extend] at h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, rfl⟩
    cases h
    exact ⟨t, n, rfl⟩

/-- The tail of `flows` at an operator that passes on one operand in its own frame. -/
theorem flows_one_spec (hwe : WfExprs nodes) {pi rho : eval.outcome.Place} {Φ Ψ : Frame}
    {y x0 : Expr} {a : Usize} (hF : rho.frame = pi.frame ↔ Ψ = Φ)
    (hre : ExprRep nodes rho.expr.val y) (hx : ExprRep nodes a.val x0) :
    (if rho.frame = pi.frame then ok (decide (rho.expr = a)) else ok false : Result Bool) ⦃ b =>
      (b = true ↔ (⟨Ψ, y⟩ : Place) = ⟨Φ, x0⟩) ⦄ := by
  have ha := exprId_eq_iff hwe hre hx
  by_cases hfe : rho.frame = pi.frame
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfe), spec_ok, decide_eq_true_eq, ha]
    simp [hF.mp hfe]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfe), spec_ok]
    simp only [Bool.false_eq_true, false_iff, Place.mk.injEq, not_and]
    intro h2
    exact absurd (hF.mpr h2) hfe

/-- The tail of `flows` at an operator that passes on two operands in its own frame. -/
theorem flows_two_spec (hwe : WfExprs nodes) {pi rho : eval.outcome.Place} {Φ Ψ : Frame}
    {y x0 y0 : Expr} {a b : Usize} (hF : rho.frame = pi.frame ↔ Ψ = Φ)
    (hre : ExprRep nodes rho.expr.val y) (hx : ExprRep nodes a.val x0)
    (hy : ExprRep nodes b.val y0) :
    (if rho.frame = pi.frame then (if rho.expr = a then ok true else ok (decide (rho.expr = b)))
      else ok false : Result Bool) ⦃ r =>
      (r = true ↔ (⟨Ψ, y⟩ : Place) = ⟨Φ, x0⟩ ∨ (⟨Ψ, y⟩ : Place) = ⟨Φ, y0⟩) ⦄ := by
  have ha := exprId_eq_iff hwe hre hx
  have hb := exprId_eq_iff hwe hre hy
  by_cases hfe : rho.frame = pi.frame
  · have e := hF.mp hfe
    subst e
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfe)]
    by_cases hea : rho.expr = a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hea), spec_ok]
      simp [ha.mp hea]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hea), spec_ok, decide_eq_true_eq, hb]
      have hne : ¬ y = x0 := fun e => hea (ha.mpr e)
      simp [hne]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfe), spec_ok]
    simp only [Bool.false_eq_true, false_iff, Place.mk.injEq, not_or, not_and]
    exact ⟨fun h2 => absurd (hF.mpr h2) hfe, fun h2 => absurd (hF.mpr h2) hfe⟩

/-- A spec of a Boolean by an iff, as `decide`. -/
theorem spec_decide_of_iff {m : Result Bool} {P Q : Prop} [Decidable Q] (h : m ⦃ b => (b = true ↔ P) ⦄)
    (hPQ : P ↔ Q) : m ⦃ b => b = decide Q ⦄ :=
  spec_mono h fun b hb => by
    rw [Bool.eq_iff_iff, hb, decide_eq_true_eq]
    exact hPQ

/-- **`flows`** is `Place.Flows`: the places read by the rule of `pi` whose value the rule puts in
its own value. -/
theorem flows_spec (hwe : WfExprs nodes) {ctx : eval.context.Ctx}
    (hN : ctx.program.exprs.nodes.val = nodes) {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {pi rho : eval.outcome.Place} {π ρ : Place} (hp : PlaceRep nodes heap pi π)
    (hr : PlaceRep nodes heap rho ρ) :
    eval.query.world.flows ctx heap pi rho ⦃ b => b = decide (Place.Flows π ρ) ⦄ := by
  obtain ⟨Φ, x⟩ := π
  obtain ⟨Ψ, y⟩ := ρ
  obtain ⟨hpf, hpe⟩ := hp
  obtain ⟨hrf, hre⟩ := hr
  dsimp only at hpf hpe hrf hre
  have hF : rho.frame = pi.frame ↔ Ψ = Φ := frameId_eq_iff hw hrf hpf
  have hn : ∀ n, nodes[pi.expr.val]? = some n →
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node)
        ctx.program.exprs.nodes pi.expr = ok n := fun n h => s1_node_index ctx pi n (hN ▸ h)
  unfold eval.query.world.flows
  cases hpe with
  | boolean h =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | number h hv hq hs =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | text h hp =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | @givenNone _ u l h hl =>
    rw [hn _ h, bind_ok]
    dsimp only
    step with gv_frame_instance hpf as ⟨i, hi⟩
    step with gv_instance_argument hi u as ⟨o, ho⟩
    rw [hl.1] at ho
    cases o with
    | none =>
      dsimp only
      rw [spec_ok]
      refine (decide_eq_false ?_).symm
      simp [Place.Flows, ho]
    | some t =>
      obtain ⟨T, hT, ht⟩ := ho
      dsimp only
      step with pending_place_spec ht as ⟨o1, hr1, hp1⟩
      cases T with
      | ready v =>
        rw [hr1 v rfl]
        dsimp only
        rw [spec_ok]
        refine (decide_eq_false ?_).symm
        simp [Place.Flows, hT]
      | pending e Ψ' =>
        obtain ⟨p, rfl, hpp⟩ := hp1 e Ψ' rfl
        dsimp only
        have hpF := frameId_eq_iff hw hpp.1 hrf
        have hpE := exprId_eq_iff hwe hpp.2 hre
        by_cases h1 : p.frame = rho.frame
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), spec_ok, Bool.eq_iff_iff, decide_eq_true_eq,
            decide_eq_true_eq, hpE]
          have e1 : Ψ' = Ψ := hpF.mp h1
          subst e1
          simp only [Place.Flows, hT, Option.some.injEq, Thunk.pending.injEq, Place.mk.injEq]
          constructor
          · rintro rfl
            exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
          · rintro ⟨e', Ψ'', ⟨rfl, rfl⟩, -, rfl⟩
            rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), spec_ok]
          refine (decide_eq_false ?_).symm
          simp only [Place.Flows, hT, Option.some.injEq, Thunk.pending.injEq, Place.mk.injEq,
            not_exists, not_and]
          rintro e' Ψ'' ⟨rfl, rfl⟩ rfl -
          exact h1 (hpF.mpr rfl)
  | @givenSome _ u j l e0 h hl he =>
    rw [hn _ h, bind_ok]
    dsimp only
    step with gv_frame_instance hpf as ⟨i, hi⟩
    step with gv_instance_argument hi u as ⟨o, ho⟩
    rw [hl.1] at ho
    cases o with
    | none =>
      dsimp only
      rw [spec_ok]
      refine (decide_eq_false ?_).symm
      simp [Place.Flows, ho]
    | some t =>
      obtain ⟨T, hT, ht⟩ := ho
      dsimp only
      step with pending_place_spec ht as ⟨o1, hr1, hp1⟩
      cases T with
      | ready v =>
        rw [hr1 v rfl]
        dsimp only
        rw [spec_ok]
        refine (decide_eq_false ?_).symm
        simp [Place.Flows, hT]
      | pending e Ψ' =>
        obtain ⟨p, rfl, hpp⟩ := hp1 e Ψ' rfl
        dsimp only
        have hpF := frameId_eq_iff hw hpp.1 hrf
        have hpE := exprId_eq_iff hwe hpp.2 hre
        by_cases h1 : p.frame = rho.frame
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), spec_ok, Bool.eq_iff_iff, decide_eq_true_eq,
            decide_eq_true_eq, hpE]
          have e1 : Ψ' = Ψ := hpF.mp h1
          subst e1
          simp only [Place.Flows, hT, Option.some.injEq, Thunk.pending.injEq, Place.mk.injEq]
          constructor
          · rintro rfl
            exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
          · rintro ⟨e', Ψ'', ⟨rfl, rfl⟩, -, rfl⟩
            rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), spec_ok]
          refine (decide_eq_false ?_).symm
          simp only [Place.Flows, hT, Option.some.injEq, Thunk.pending.injEq, Place.mk.injEq,
            not_exists, not_and]
          rintro e' Ψ'' ⟨rfl, rfl⟩ rfl -
          exact h1 (hpF.mpr rfl)
  | self h =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | «name» h hl =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_true (by simp [Place.Flows])).symm
  | binder h hk =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_true (by simp [Place.Flows])).symm
  | project h he hl hs ht =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | apply h hd hn' ha =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | unit h hf =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | prim h he =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | range h hx hy =>
    rw [hn _ h, bind_ok]
    dsimp only
    exact spec_decide_of_iff (flows_two_spec hwe hF hre hx hy) (by simp [Place.Flows])
  | lower h hx =>
    rw [hn _ h, bind_ok]
    dsimp only
    exact spec_decide_of_iff (flows_one_spec hwe hF hre hx) (by simp [Place.Flows])
  | upper h hx =>
    rw [hn _ h, bind_ok]
    dsimp only
    exact spec_decide_of_iff (flows_one_spec hwe hF hre hx) (by simp [Place.Flows])
  | isVeto h _ | member h _ _ =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | and h he =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | or h he =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | choose h hd hb ht =>
    rw [hn _ h, bind_ok]
    dsimp only
    step with flows_loop_spec rho.expr _ _ 0#usize (by simp) as ⟨hit, hhit⟩
    simp only [List.drop_zero] at hhit
    have hd' := exprId_eq_iff hwe hre hd
    have hbv := branches_value_iff hwe hb hre
    by_cases hfe : rho.frame = pi.frame
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfe), spec_ok, Bool.eq_iff_iff, decide_eq_true_eq, hhit,
        Bool.or_eq_true, decide_eq_true_eq, hd', hbv]
      simp [Place.Flows, hF.mp hfe]
    · have hne : ¬ Ψ = Φ := fun e => hfe (hF.mpr e)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hfe), spec_ok]
      refine (decide_eq_false ?_).symm
      simp [Place.Flows, hne]
  | violate h hg he ht =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | list h he ht =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | append h hx hy =>
    rw [hn _ h, bind_ok]
    dsimp only
    exact spec_decide_of_iff (flows_two_spec hwe hF hre hx hy) (by simp [Place.Flows])
  | map h hx hy =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | filter h hx hy =>
    rw [hn _ h, bind_ok]
    dsimp only
    exact spec_decide_of_iff (flows_one_spec hwe hF hre hx) (by simp [Place.Flows])
  | sort h hx hy =>
    rw [hn _ h, bind_ok]
    dsimp only
    exact spec_decide_of_iff (flows_one_spec hwe hF hre hx) (by simp [Place.Flows])
  | find h hx hy =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | any h hx hy =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | all h hx hy =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | sum h hx hy ht =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | @product _ a b x0 y0 h hx hy =>
    rw [hn _ h, bind_ok]
    dsimp only
    have hb := exprId_eq_iff hwe hre hy
    have hpe : ExprRep nodes pi.expr.val (.product _ _) := ExprRep.product h hx hy
    by_cases heb : rho.expr = b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heb)]
      have hy' := hb.mp heb
      subst hy'
      cases hrf with
      | root hc hj ho =>
        rw [given_index_cell heap _ _ hc, bind_ok]
        dsimp only
        rw [spec_ok]
        refine (decide_eq_false ?_).symm
        simp [Place.Flows, Frame.extend]
      | @cons _ j0 p0 o0 bnd I0 bl0 ol0 t0 n0 e0 hc hj ho ht hnn he hpp =>
        rw [given_index_cell heap _ _ hc, bind_ok]
        dsimp only
        have hP := frameId_eq_iff hw hpp hpf
        have hE := exprId_eq_iff hwe he hpe
        by_cases h1 : p0 = pi.frame
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), spec_ok, Bool.eq_iff_iff, decide_eq_true_eq,
            decide_eq_true_eq, hE]
          simp only [Place.Flows, extend_exists_iff, true_and]
          simp [hP.mp h1]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), spec_ok]
          refine (decide_eq_false ?_).symm
          simp only [Place.Flows, extend_exists_iff, true_and, not_and]
          intro h2
          exact absurd (hP.mpr h2) h1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heb), spec_ok]
      have hne : ¬ y = y0 := fun e => heb (hb.mpr e)
      refine (decide_eq_false ?_).symm
      simp [Place.Flows, hne]
  | top h hx hy =>
    rw [hn _ h, bind_ok]
    dsimp only
    exact spec_decide_of_iff (flows_one_spec hwe hF hre hx) (by simp [Place.Flows])
  | first h hx =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | last h hx =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | unique h hx =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | index h hx =>
    rw [hn _ h, bind_ok]
    dsimp only
    exact spec_decide_of_iff (flows_one_spec hwe hF hre hx) (by simp [Place.Flows])
  | lookup h hx he =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm
  | sizeOf h hm hu =>
    rw [hn _ h, bind_ok, spec_ok]
    exact (decide_eq_false (by simp [Place.Flows])).symm

end Lemma.Link.WorldEnsure
