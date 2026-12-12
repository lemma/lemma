module
public import Proofs.Query.RustWorldElemsEnd

/-! Part C9c of goal 5, run 2: **`flows`** (`world.rs`) is `Place.Flows`, exactly, and
**`pass_elements`** (`ElemFromE.pass`) against `passSrc` (QueryRecord.lean): over the places read,
each one that the place passes on (`Place.Flows`) recalled, the elements and families of its record
added. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## Ids of expressions and frames -/

/-- Two ids of expressions are equal exactly when the expressions are. -/
theorem exprId_eq_iff (hwe : WfExprs nodes) {a b : Usize} {x y : Expr}
    (ha : ExprRep nodes a.val x) (hb : ExprRep nodes b.val y) : a = b ↔ x = y := by
  constructor
  · rintro rfl
    exact Lists.exprFun ha y hb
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
  | member h hx hy =>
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

/-! ## `pass_elements` -/

/-- The places read, among the first `k` ids of the reads `xs` (places of `ps0`), that `π` passes
on. -/
def PassAt (ps0 : List Place) (xs : List Nat) (π : Place) (k : Nat) (ρ : Place) : Prop :=
  ∃ x ∈ xs.take k, ps0[x]? = some ρ ∧ Place.Flows π ρ

theorem passAt_succ {ps0 : List Place} {xs : List Nat} {π : Place} {k : Nat} (hk : k < xs.length)
    (ρ : Place) :
    PassAt ps0 xs π (k + 1) ρ ↔ PassAt ps0 xs π k ρ ∨ (ps0[xs[k]]? = some ρ ∧ Place.Flows π ρ) := by
  unfold PassAt
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨x, hx | rfl, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr h
  · rintro (⟨x, hx, h⟩ | h)
    · exact ⟨x, Or.inl hx, h⟩
    · exact ⟨_, Or.inr rfl, h⟩

/-- The fixed data of the loop of `pass_elements`: from the world `W0` (the heap `heap0`, the places
`ps0`), the load bound `B0` at the start, the ids `xs` of the reads, the place `π`, and the elements
and families standing for `E0` and `F0` before it. -/
structure PassCtx where
  T : List Key
  W0 : eval.query.world.World
  heap0 : eval.heap.Heap
  ps0 : List Place
  B0 : Nat
  xs : List Nat
  π : Place
  E0 : Thunk → Prop
  F0 : Place → Prop

/-- The invariant of the loop of `pass_elements` after `k` ids. -/
def PassInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : PassCtx)
    (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  StpR nodes w wid c.T c.W0 c.heap0 c.ps0 Wk hk ps ∧ k ≤ c.xs.length ∧
    load Wk hk ps ≤ (elsStep g)^[k] c.B0 ∧ (CellsSmall c.heap0 → CellsSmall hk) ∧
    (∀ ρ, PassAt c.ps0 c.xs c.π k ρ → ∃ a, FinRec nodes Wk hk ps ρ a) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      PassAt c.ps0 c.xs c.π k ρ ∧ t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      PassAt c.ps0 c.xs c.π k ρ ∧ σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `pass_elements`. -/
def PassPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : PassCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  ∃ ps', StpR nodes w wid c.T c.W0 c.heap0 c.ps0 q.2.1 q.2.2.1 ps' ∧
    load q.2.1 q.2.2.1 ps' ≤ (elsStep g)^[c.xs.length] c.B0 ∧
    (CellsSmall c.heap0 → CellsSmall q.2.2.1) ∧
    (q.1 = .Ok () →
      (∀ ρ, PassAt c.ps0 c.xs c.π c.xs.length ρ → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' ρ a) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨ ∃ ρ,
        PassAt c.ps0 c.xs c.π c.xs.length ρ ∧ t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨ ∃ ρ,
        PassAt c.ps0 c.xs c.π c.xs.length ρ ∧ σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      PassAt c.ps0 c.xs c.π c.xs.length σ)

/-- The post of a turn of the loop of `pass_elements` from `k` ids. -/
def PassTurn (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : PassCtx)
    (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => PassPost nodes w wid g c y
  | .cont x' => (∃ ps, PassInv nodes w wid g c ps x'.1 x'.2.1 x'.2.2.1 x'.2.2.2.val) ∧
      c.xs.length - x'.2.2.2.val < c.xs.length - k

/-- `PassAt` at the map of a later world, for places finished: the same. -/
theorem passAt_congr {R R' : Place → ARec} {L : Place → Prop} (he : ∀ ρ, L ρ → R' ρ = R ρ)
    {P : ARec → Prop} : (∃ ρ, L ρ ∧ P (R' ρ)) ↔ (∃ ρ, L ρ ∧ P (R ρ)) := by
  constructor
  · rintro ⟨ρ, hm, hp⟩
    rw [he ρ hm] at hp
    exact ⟨ρ, hm, hp⟩
  · rintro ⟨ρ, hm, hp⟩
    rw [← he ρ hm] at hp
    exact ⟨ρ, hm, hp⟩

/-- The invariant after `k` ids at a world after it, but the load. -/
theorem passInv_stable {c : PassCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : PassInv nodes w wid g c ps Wk hk ek k) {W' : eval.query.world.World}
    {h' : eval.heap.Heap} {ps' : List Place} (hS : StpR nodes w wid c.T Wk hk ps W' h' ps') :
    StpR nodes w wid c.T c.W0 c.heap0 c.ps0 W' h' ps' ∧
    (∀ ρ, PassAt c.ps0 c.xs c.π k ρ → ∃ a, FinRec nodes W' h' ps' ρ a) ∧
    ThunksOf nodes h' ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      PassAt c.ps0 c.xs c.π k ρ ∧ t ∈ (recOf nodes W' h' ps' ρ).elems) ∧
    PlacesOf ps' ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      PassAt c.ps0 c.xs c.π k ρ ∧ σ ∈ (recOf nodes W' h' ps' ρ).families) := by
  obtain ⟨hSk, -, -, -, hFin, hEk, hFk⟩ := h
  have hrk := hSk.1.rep
  obtain ⟨hFin', hrec'⟩ := fin_stable hrk hS (L := PassAt c.ps0 c.xs c.π k) hFin
  refine ⟨hSk.trans hS, hFin', ?_, ?_⟩
  · refine thunksOf_iff (thunksOf_mono hS.1.ext hEk) fun t => ?_
    exact or_congr Iff.rfl (passAt_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => t ∈ x.elems) hrec').symm
  · refine placesOf_iff (placesOf_mono hS.1.pre hFk) fun σ => ?_
    exact or_congr Iff.rfl (passAt_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => σ ∈ x.families) hrec').symm

theorem passTurn_cont_of {c : PassCtx} {k : Nat} {W : eval.query.world.World}
    {h : eval.heap.Heap} {e : eval.query.world.Elems} {k' : Usize} (hk' : k'.val = k + 1)
    (hlt : k + 1 ≤ c.xs.length) (hi : ∃ ps, PassInv nodes w wid g c ps W h e (k + 1)) :
    PassTurn nodes w wid g c k (.cont (W, h, e, k')) := by
  refine ⟨?_, ?_⟩
  · show ∃ ps, PassInv nodes w wid g c ps W h e k'.val
    rw [hk']
    exact hi
  · show c.xs.length - k'.val < c.xs.length - k
    omega

/-- A turn of the loop of `pass_elements`. -/
theorem pass_body_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {c : PassCtx} (hN : c.W0.ctx.program.exprs.nodes.val = nodes) {pi : eval.outcome.Place}
    (hpi : PlaceRep nodes c.heap0 pi c.π) {reads : eval.query.table.IdSet}
    (hxs : IdSetRep reads c.xs) (hxl : ∀ x ∈ c.xs, x < c.ps0.length)
    (hroom : 2 * (elsStep g)^[c.xs.length] c.B0 + 3 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize} (h : PassInv nodes w wid g c ps Wk hk ek k.val) :
    eval.query.world.World.pass_elements_loop.body pi reads c.W0.ctx.program c.W0.ctx.annotations
      c.W0.ctx.tables c.W0.ctx.request Wk hk ek k ⦃ PassTurn nodes w wid g c k.val ⦄ := by
  have hSk := h.1
  have hkv := h.2.1
  have hlk := h.2.2.1
  have hcsk := h.2.2.2.1
  have hrk := hSk.1.rep
  have hwk := hSk.1.wf
  have hRf := grows_recF hg
  have hlen := idSetRep_length hxs
  have hBf : ∀ j, j ≤ c.xs.length → (elsStep g)^[j] c.B0 ≤ (elsStep g)^[c.xs.length] c.B0 :=
    fun j hj => iterate_le_iterate (grows_elsStep hg) hj _
  have hck : hk.cells.val.length + ps.length ≤ load Wk hk ps := by unfold load; omega
  unfold eval.query.world.World.pass_elements_loop.body
  dsimp only
  split_ifs with hlt
  · have hkl : k.val < c.xs.length := by scalar_tac
    have hkm : k.val + 1 ≤ Usize.max := by scalar_tac
    obtain ⟨u, hu⟩ : ∃ u, reads.items.val[k.val]? = some u :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hux : u.val = c.xs[k.val] := by
      have := congrArg (·[k.val]?) hxs.1
      simp only [List.getElem?_map, hu, Option.map_some, List.getElem?_eq_getElem hkl,
        Option.some.injEq] at this
      exact this
    rw [vec_index_ok hu, bind_ok]
    obtain ⟨ρ, hρ0⟩ : ∃ ρ, c.ps0[c.xs[k.val]]? = some ρ :=
      ⟨_, List.getElem?_eq_getElem (hxl _ (List.getElem_mem hkl))⟩
    have hρ : ps[u.val]? = some ρ := by rw [hux]; exact getElem?_of_prefix hSk.1.pre hρ0
    step with placeTable_place_spec hrk.table hρ as ⟨rho, hrho, hrho2⟩
    have hpik : PlaceRep nodes hk pi c.π := heapExtends_place hSk.1.ext hpi
    have hctx : (⟨c.W0.ctx.program, c.W0.ctx.annotations, c.W0.ctx.tables, c.W0.ctx.request⟩ :
        eval.context.Ctx) = c.W0.ctx := rfl
    rw [hctx]
    step with flows_spec hwe hN hwk hpik hrho as ⟨b, hb⟩
    by_cases hfl : Place.Flows c.π ρ
    · have hbt : b = true := by rw [hb]; exact decide_eq_true hfl
      simp only [hbt, ↓reduceIte]
      have hrec : recF g (load Wk hk ps) ≤ (elsStep g)^[k.val + 1] c.B0 := by
        rw [Function.iterate_succ_apply']
        exact hRf.1 (by omega)
      have hB1 := hBf (k.val + 1) hkl
      step with hR Wk hk ps c.T rho ρ hwk hrk hrho (by omega)
        as ⟨r, W2, h2, ps2, hS2, hm2, hl2, hok2, herr2, hfo2, hcs2⟩
      have hS02 := hSk.trans hS2
      have hmem : PassAt c.ps0 c.xs c.π c.xs.length ρ := by
        refine ⟨c.xs[k.val], ?_, hρ0, hfl⟩
        rw [List.take_length]
        exact List.getElem_mem hkl
      cases r with
      | Err e =>
        obtain ⟨rfl, hu2⟩ := herr2 _ rfl
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨ps2, hS02, ?_, fun x => hcs2 (hcsk x), fun hc => by simp at hc, ?_⟩
        · show load W2 h2 ps2 ≤ _
          omega
        intro e' he'
        have he : e = e' := by simpa using he'
        subst he
        exact ⟨ρ, heapExtends_place hS2.1.ext hrho, hu2, hmem⟩
      | Ok val =>
        obtain ⟨a2, hra2, hF2⟩ := hok2 val rfl
        rw [branch_ok', bind_ok]
        obtain ⟨-, hFin2, hE2, hFm2⟩ := passInv_stable h hS2
        have hR2 : recOf nodes W2 h2 ps2 ρ = a2 := recOf_eq hS2.1.rep.table.2.1 hF2
        have hc2 : h2.cells.val.length + ps2.length ≤ load W2 h2 ps2 := by unfold load; omega
        step with elems_add_spec hE2 hFm2 hra2 (by omega) (by omega) as ⟨el2, hE3, hF3⟩
        step as ⟨k', hk'⟩
        refine passTurn_cont_of hk' hkl ⟨ps2, hS02, hkl, by omega, fun x => hcs2 (hcsk x),
          fun σ hσ => ?_, ?_, ?_⟩
        · rcases (passAt_succ hkl σ).mp hσ with hσ | ⟨hσ, -⟩
          · exact hFin2 σ hσ
          · rw [hρ0] at hσ
            cases hσ
            exact ⟨a2, hF2⟩
        · refine thunksOf_iff hE3 fun t => ?_
          rw [or_assoc]
          refine or_congr Iff.rfl ?_
          constructor
          · rintro (⟨σ, hσ, ht⟩ | ht)
            · exact ⟨σ, (passAt_succ hkl σ).mpr (Or.inl hσ), ht⟩
            · exact ⟨ρ, (passAt_succ hkl ρ).mpr (Or.inr ⟨hρ0, hfl⟩), by rw [hR2]; exact ht⟩
          · rintro ⟨σ, hσ, ht⟩
            rcases (passAt_succ hkl σ).mp hσ with hσ | ⟨hσ, -⟩
            · exact Or.inl ⟨σ, hσ, ht⟩
            · rw [hρ0] at hσ
              cases hσ
              rw [hR2] at ht
              exact Or.inr ht
        · refine placesOf_iff hF3 fun τ => ?_
          rw [or_assoc]
          refine or_congr Iff.rfl ?_
          constructor
          · rintro (⟨σ, hσ, ht⟩ | ht)
            · exact ⟨σ, (passAt_succ hkl σ).mpr (Or.inl hσ), ht⟩
            · exact ⟨ρ, (passAt_succ hkl ρ).mpr (Or.inr ⟨hρ0, hfl⟩), by rw [hR2]; exact ht⟩
          · rintro ⟨σ, hσ, ht⟩
            rcases (passAt_succ hkl σ).mp hσ with hσ | ⟨hσ, -⟩
            · exact Or.inl ⟨σ, hσ, ht⟩
            · rw [hρ0] at hσ
              cases hσ
              rw [hR2] at ht
              exact Or.inr ht
    · have hbf : b = false := by rw [hb]; exact decide_eq_false hfl
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      step as ⟨k', hk'⟩
      obtain ⟨hSk', hFin, hE, hF⟩ := passInv_stable h (StpR.refl hwk hrk)
      have hiff : ∀ σ, PassAt c.ps0 c.xs c.π (k.val + 1) σ ↔ PassAt c.ps0 c.xs c.π k.val σ :=
        fun σ => by
          rw [passAt_succ hkl σ]
          constructor
          · rintro (hσ | ⟨hσ, hf⟩)
            · exact hσ
            · rw [hρ0] at hσ
              cases hσ
              exact absurd hf hfl
          · exact Or.inl
      have h4 := elsStep_ge hg ((elsStep g)^[k.val] c.B0)
      refine passTurn_cont_of hk' hkl ⟨ps, hSk, hkl, ?_, hcsk, fun σ hσ => hFin σ
        ((hiff σ).mp hσ), ?_, ?_⟩
      · rw [Function.iterate_succ_apply']
        omega
      · exact thunksOf_iff hE fun t => or_congr Iff.rfl
          (exists_congr fun σ => and_congr (hiff σ).symm Iff.rfl)
      · exact placesOf_iff hF fun τ => or_congr Iff.rfl
          (exists_congr fun σ => and_congr (hiff σ).symm Iff.rfl)
  · simp only [spec_ok]
    have hke : k.val = c.xs.length := by scalar_tac
    obtain ⟨-, -, -, -, hFin, hE, hF⟩ := h
    rw [hke] at hFin hE hF hlk
    exact ⟨ps, hSk, hlk, hcsk, fun _ => ⟨hFin, hE, hF⟩, fun e he => nomatch he⟩

/-- **The loop of `pass_elements`.** -/
theorem pass_loop_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {c : PassCtx} (hN : c.W0.ctx.program.exprs.nodes.val = nodes) {pi : eval.outcome.Place}
    (hpi : PlaceRep nodes c.heap0 pi c.π) {reads : eval.query.table.IdSet}
    (hxs : IdSetRep reads c.xs) (hxl : ∀ x ∈ c.xs, x < c.ps0.length)
    (hroom : 2 * (elsStep g)^[c.xs.length] c.B0 + 3 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, PassInv nodes w wid g c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    loop (fun (s1, h1, e1, k1) => eval.query.world.World.pass_elements_loop.body pi reads
      c.W0.ctx.program c.W0.ctx.annotations c.W0.ctx.tables c.W0.ctx.request s1 h1 e1 k1) x ⦃
      PassPost nodes w wid g c ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.xs.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, PassInv nodes w wid g c ps q.1 q.2.1 q.2.2.1 q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (pass_body_spec hR hg hwe hN hpi hxs hxl hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-- The places read that `π` passes on are `passSrc`. -/
theorem passAt_iff {ps0 : List Place} {xs : List Nat} {rd : List Place} {π : Place}
    (hrd : ∀ σ, σ ∈ rd ↔ ∃ x ∈ xs, ps0[x]? = some σ) (ρ : Place) :
    PassAt ps0 xs π xs.length ρ ↔ ρ ∈ passSrc π rd := by
  unfold PassAt passSrc
  rw [List.take_length, List.mem_filter, hrd, decide_eq_true_iff]
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨⟨x, hx, h1⟩, h2⟩
  · rintro ⟨⟨x, hx, h1⟩, h2⟩
    exact ⟨x, hx, h1, h2⟩

/-- **`pass_elements`** (`ElemFromE.pass`): over the places read (`PlacesOf ps reads (· ∈ rd)`),
each one that `π` passes on (`Place.Flows`) recalled and finished, the elements and families of its
record added (`passSrc`); on `Err`, one of these, not finished. -/
theorem pass_elements_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) {reads : eval.query.table.IdSet} {rd : List Place}
    (hrd : PlacesOf ps reads (· ∈ rd)) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    {F0 : Place → Prop} (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hroom : 2 * elsF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.pass_elements W heap p reads el ⦃ ElemsPost nodes w wid T W heap ps
      (elsF g (load W heap ps)) (fun _ => passSrc π rd) (fun _ => passSrc π rd) E0 F0
      (fun _ σ => σ ∈ passSrc π rd) ⦄ := by
  obtain ⟨xs, hxs, hxl, hrdi⟩ := hrd
  have hxlen : xs.length ≤ load W heap ps := by
    have := placesOf_length hxs hxl
    unfold load
    omega
  have hRf := grows_recF hg
  have hn := hRf.2 (load W heap ps)
  have hit : (elsStep g)^[xs.length] (load W heap ps) ≤ elsF g (load W heap ps) := by
    unfold elsF
    exact (iterate_mono (grows_elsStep hg) _ hn).trans
      (iterate_le_iterate (grows_elsStep hg) (hxlen.trans hn) _)
  have hiff := passAt_iff (π := π) (fun σ => hrdi σ)
  unfold eval.query.world.World.pass_elements eval.query.world.World.pass_elements_loop
  refine spec_mono (pass_loop_spec (c := ⟨T, W, heap, ps, load W heap ps, xs, π, E0, F0⟩)
    hR hg hwe hN hp hxs hxl (by dsimp only; omega) (W, heap, el, 0#usize)
    ⟨ps, StpR.refl hw h, Nat.zero_le _, le_refl _, id, fun ρ hρ => ?_, ?_, ?_⟩) ?_
  · obtain ⟨x, hx, -⟩ := hρ
    simp at hx
  · refine thunksOf_iff hE fun t => ?_
    simp [PassAt]
  · refine placesOf_iff hF fun σ => ?_
    simp [PassAt]
  · rintro q ⟨ps', hS, hl, hcs, hok, herr⟩
    refine ⟨ps', hS, hl.trans hit, hcs, fun hq1 => ?_, fun e he => ?_⟩
    · obtain ⟨hFin, hE', hF'⟩ := hok hq1
      refine ⟨fun σ hσ => hFin σ ((hiff σ).mpr hσ), thunksOf_iff hE' fun t => ?_,
        placesOf_iff hF' fun σ => ?_⟩
      · exact or_congr Iff.rfl (exists_congr fun ρ => and_congr (hiff ρ) Iff.rfl)
      · exact or_congr Iff.rfl (exists_congr fun ρ => and_congr (hiff ρ) Iff.rfl)
    · obtain ⟨σ, h1, h2, h3⟩ := herr e he
      exact ⟨σ, h1, h2, (hiff σ).mp h3⟩

end Lemma.Link.QueryWorld
