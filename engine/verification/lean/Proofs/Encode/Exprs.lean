module
public import Proofs.Encode.Named
public import Proofs.Heap.Nodes
public import Proofs.Plan.SameRational
public import Proofs.Heap.Same

/-! The table of the expressions of a program: `same_node` says `true` exactly when two valid nodes
are equal, `find` and `intern` keep the table well formed (`WfExprs`), and `Exprs::new` is the empty
table. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem lift_eq_usize (a b : Usize) :
    lift (core.cmp.impls.PartialEqUsize.eq a b) ⦃ r => r = true ↔ a = b ⦄ := by
  simp [lift, core.cmp.impls.PartialEqUsize.eq]

/-- A comparison that is a conjunction of two. -/
theorem and_step {P Q : Prop} {m n : Result Bool} (hm : m ⦃ r => r = true ↔ P ⦄)
    (hn : P → n ⦃ r => r = true ↔ Q ⦄) :
    (do let b ← m; if b = true then n else ok false) ⦃ r => r = true ↔ P ∧ Q ⦄ := by
  refine spec_bind hm ?_
  intro b hb
  by_cases hbt : b = true
  · have hp := hb.mp hbt
    simp only [hbt, ↓reduceIte]
    apply spec_mono (hn hp)
    intro r hr; rw [hr]; exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
  · have hbf : b = false := by simpa using hbt
    subst hbf
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    constructor
    · intro h; cases h
    · intro h; have := hb.mpr h.1; cases this

theorem same_node_Number (x : math.rationals.Rational) (hx : Rational.Wf x)
    (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Number x) c ⦃ r => r = true ↔ (ir.program.Node.Number x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals try (simp [spec_ok]; done)
  rename_i y
  refine spec_mono (same_rational_spec hx hc) ?_
  intro r hr
  rw [hr]
  constructor
  · intro h; rw [h]
  · intro h; injection h

theorem same_node_Boolean (x : Bool) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Boolean x) c ⦃ r => r = true ↔ (ir.program.Node.Boolean x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals simp [spec_ok]

theorem same_node_Text (x : alloc.vec.Vec U32) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Text x) c ⦃ r => r = true ↔ (ir.program.Node.Text x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (same_words_spec _ _) ?_; intro r hr; rw [hr]; simp [vec_eq_iff])

theorem same_node_Given (l : Usize) (f : Option Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Given l f) c ⦃ r => r = true ↔ (ir.program.Node.Given l f) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => same_option_spec _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_SelfInstance  (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.SelfInstance) c ⦃ r => r = true ↔ (ir.program.Node.SelfInstance) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals simp [spec_ok]

theorem same_node_Name (x : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Name x) c ⦃ r => r = true ↔ (ir.program.Node.Name x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Binder (x : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Binder x) c ⦃ r => r = true ↔ (ir.program.Node.Binder x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Project (e : Usize) (l : Usize) (s : alloc.vec.Vec Usize) (t : ir.syntax.Ty) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Project e l s t) c ⦃ r => r = true ↔ (ir.program.Node.Project e l s t) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => and_step (lift_eq_usize _ _)
          fun _ => and_step (same_ids_spec _ _) fun _ => same_ty_spec _ _) ?_; intro r hr; rw [hr]; simp [vec_eq_iff])

theorem same_node_Apply (d : Usize) (n : Usize) (x : alloc.vec.Vec ir.program.Argument) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Apply d n x) c ⦃ r => r = true ↔ (ir.program.Node.Apply d n x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => and_step (lift_eq_usize _ _)
          fun _ => same_arguments_spec _ _) ?_; intro r hr; rw [hr]; simp [vec_eq_iff])

theorem same_node_Unit (x : alloc.vec.Vec ir.program.Factor) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Unit x) c ⦃ r => r = true ↔ (ir.program.Node.Unit x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (same_factors_spec _ _) ?_; intro r hr; rw [hr]; simp [vec_eq_iff])

theorem same_node_Prim (o : ir.syntax.Op) (x : alloc.vec.Vec Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Prim o x) c ⦃ r => r = true ↔ (ir.program.Node.Prim o x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (same_op_spec _ _) fun _ => same_ids_spec _ _) ?_; intro r hr; rw [hr]; simp [vec_eq_iff])

theorem same_node_Range (a : Usize) (b : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Range a b) c ⦃ r => r = true ↔ (ir.program.Node.Range a b) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Lower (x : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Lower x) c ⦃ r => r = true ↔ (ir.program.Node.Lower x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Upper (x : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Upper x) c ⦃ r => r = true ↔ (ir.program.Node.Upper x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Member (a : Usize) (b : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Member a b) c ⦃ r => r = true ↔ (ir.program.Node.Member a b) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_And (x : alloc.vec.Vec Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.And x) c ⦃ r => r = true ↔ (ir.program.Node.And x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (same_ids_spec _ _) ?_; intro r hr; rw [hr]; simp [vec_eq_iff])

theorem same_node_Or (x : alloc.vec.Vec Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Or x) c ⦃ r => r = true ↔ (ir.program.Node.Or x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (same_ids_spec _ _) ?_; intro r hr; rw [hr]; simp [vec_eq_iff])

theorem same_node_Choose (d : Usize) (x : alloc.vec.Vec ir.program.Branch) (t : ir.syntax.Ty) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Choose d x t) c ⦃ r => r = true ↔ (ir.program.Node.Choose d x t) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => and_step (same_branches_spec _ _)
          fun _ => same_ty_spec _ _) ?_; intro r hr; rw [hr]; simp [vec_eq_iff])

theorem same_node_Violate (g : Usize) (x : alloc.vec.Vec Usize) (t : ir.syntax.Ty) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Violate g x t) c ⦃ r => r = true ↔ (ir.program.Node.Violate g x t) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => and_step (same_ids_spec _ _)
          fun _ => same_ty_spec _ _) ?_; intro r hr; rw [hr]; simp [vec_eq_iff])

theorem same_node_List (x : alloc.vec.Vec Usize) (t : ir.syntax.Elem) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.List x t) c ⦃ r => r = true ↔ (ir.program.Node.List x t) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (same_ids_spec _ _) fun _ => same_elem_spec _ _) ?_; intro r hr; rw [hr]; simp [vec_eq_iff])

theorem same_node_Append (a : Usize) (b : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Append a b) c ⦃ r => r = true ↔ (ir.program.Node.Append a b) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Map (a : Usize) (b : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Map a b) c ⦃ r => r = true ↔ (ir.program.Node.Map a b) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Filter (a : Usize) (b : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Filter a b) c ⦃ r => r = true ↔ (ir.program.Node.Filter a b) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Sort (a : Usize) (b : Usize) (d : ir.syntax.Direction) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Sort a b d) c ⦃ r => r = true ↔ (ir.program.Node.Sort a b d) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => and_step (lift_eq_usize _ _)
          fun _ => same_direction_spec _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Find (a : Usize) (b : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Find a b) c ⦃ r => r = true ↔ (ir.program.Node.Find a b) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Any (a : Usize) (b : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Any a b) c ⦃ r => r = true ↔ (ir.program.Node.Any a b) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_All (a : Usize) (b : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.All a b) c ⦃ r => r = true ↔ (ir.program.Node.All a b) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Sum (a : Usize) (b : Usize) (t : ir.syntax.Elem) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Sum a b t) c ⦃ r => r = true ↔ (ir.program.Node.Sum a b t) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => and_step (lift_eq_usize _ _)
          fun _ => same_elem_spec _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Product (a : Usize) (b : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Product a b) c ⦃ r => r = true ↔ (ir.program.Node.Product a b) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Top (a : Usize) (b : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Top a b) c ⦃ r => r = true ↔ (ir.program.Node.Top a b) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_First (x : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.First x) c ⦃ r => r = true ↔ (ir.program.Node.First x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Last (x : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Last x) c ⦃ r => r = true ↔ (ir.program.Node.Last x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Unique (x : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Unique x) c ⦃ r => r = true ↔ (ir.program.Node.Unique x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Index (x : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Index x) c ⦃ r => r = true ↔ (ir.program.Node.Index x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_Lookup (t : Usize) (x : alloc.vec.Vec Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.Lookup t x) c ⦃ r => r = true ↔ (ir.program.Node.Lookup t x) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => same_ids_spec _ _) ?_; intro r hr; rw [hr]; simp [vec_eq_iff])

theorem same_node_SizeOf (a : Usize) (b : Usize) (c : ir.program.Node) (hc : NodeValid c) :
    ir.program.same_node (ir.program.Node.SizeOf a b) c ⦃ r => r = true ↔ (ir.program.Node.SizeOf a b) = c ⦄ := by
  unfold ir.program.same_node
  cases c <;> dsimp only
  all_goals first
    | (simp [spec_ok]; done)
    | (refine spec_mono (and_step (lift_eq_usize _ _) fun _ => lift_eq_usize _ _) ?_; intro r hr; rw [hr]; simp)

theorem same_node_spec (a b : ir.program.Node) (ha : NodeValid a) (hb : NodeValid b) :
    ir.program.same_node a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | Boolean _ => exact same_node_Boolean _ b hb
  | Number  => exact same_node_Number _ ha  b hb
  | Text _ => exact same_node_Text _ b hb
  | Given _ _ => exact same_node_Given _ _ b hb
  | SelfInstance  => exact same_node_SelfInstance  b hb
  | Name _ => exact same_node_Name _ b hb
  | Binder _ => exact same_node_Binder _ b hb
  | Project _ _ _ _ => exact same_node_Project _ _ _ _ b hb
  | Apply _ _ _ => exact same_node_Apply _ _ _ b hb
  | Unit _ => exact same_node_Unit _ b hb
  | Prim _ _ => exact same_node_Prim _ _ b hb
  | Range _ _ => exact same_node_Range _ _ b hb
  | Lower _ => exact same_node_Lower _ b hb
  | Upper _ => exact same_node_Upper _ b hb
  | Member _ _ => exact same_node_Member _ _ b hb
  | And _ => exact same_node_And _ b hb
  | Or _ => exact same_node_Or _ b hb
  | Choose _ _ _ => exact same_node_Choose _ _ _ b hb
  | Violate _ _ _ => exact same_node_Violate _ _ _ b hb
  | List _ _ => exact same_node_List _ _ b hb
  | Append _ _ => exact same_node_Append _ _ b hb
  | Map _ _ => exact same_node_Map _ _ b hb
  | Filter _ _ => exact same_node_Filter _ _ b hb
  | «Sort» _ _ _ => exact same_node_Sort _ _ _ b hb
  | Find _ _ => exact same_node_Find _ _ b hb
  | Any _ _ => exact same_node_Any _ _ b hb
  | All _ _ => exact same_node_All _ _ b hb
  | Sum _ _ _ => exact same_node_Sum _ _ _ b hb
  | Product _ _ => exact same_node_Product _ _ b hb
  | Top _ _ => exact same_node_Top _ _ b hb
  | First _ => exact same_node_First _ b hb
  | Last _ => exact same_node_Last _ b hb
  | Unique _ => exact same_node_Unique _ b hb
  | Index _ => exact same_node_Index _ b hb
  | Lookup _ _ => exact same_node_Lookup _ _ b hb
  | SizeOf _ _ => exact same_node_SizeOf _ _ b hb

/-! ## The hash of a node -/

open HeapSpec in
@[step]
theorem mix_arguments_loop_spec (a : Slice ir.program.Argument) (r i : Usize) :
    ir.program.mix_arguments_loop a r i ⦃ _ => True ⦄ := by
  unfold ir.program.mix_arguments_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => a.val.length - q.2.val)
    (inv := fun _ => True)
  · rintro ⟨r, j⟩ -
    unfold ir.program.mix_arguments_loop.body
    by_cases hlt : j < Slice.len a
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < a.val.length := by have := Slice.len_val a; scalar_tac
      step*
    · simp [hlt]
  · trivial

open HeapSpec in
@[step]
theorem mix_factors_loop_spec (a : Slice ir.program.Factor) (r i : Usize) :
    ir.program.mix_factors_loop a r i ⦃ _ => True ⦄ := by
  unfold ir.program.mix_factors_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => a.val.length - q.2.val)
    (inv := fun _ => True)
  · rintro ⟨r, j⟩ -
    unfold ir.program.mix_factors_loop.body
    by_cases hlt : j < Slice.len a
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < a.val.length := by have := Slice.len_val a; scalar_tac
      step*
    · simp [hlt]
  · trivial

open HeapSpec in
@[step]
theorem mix_branches_loop_spec (a : Slice ir.program.Branch) (r i : Usize) :
    ir.program.mix_branches_loop a r i ⦃ _ => True ⦄ := by
  unfold ir.program.mix_branches_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => a.val.length - q.2.val)
    (inv := fun _ => True)
  · rintro ⟨r, j⟩ -
    unfold ir.program.mix_branches_loop.body
    by_cases hlt : j < Slice.len a
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < a.val.length := by have := Slice.len_val a; scalar_tac
      step*
    · simp [hlt]
  · trivial

open HeapSpec in
@[step]
theorem mix_arguments_spec (h : Usize) (a : Slice ir.program.Argument) :
    ir.program.mix_arguments h a ⦃ _ => True ⦄ := by
  unfold ir.program.mix_arguments; step*

open HeapSpec in
@[step]
theorem mix_factors_spec (h : Usize) (a : Slice ir.program.Factor) :
    ir.program.mix_factors h a ⦃ _ => True ⦄ := by
  unfold ir.program.mix_factors; step*

open HeapSpec in
@[step]
theorem mix_branches_spec (h : Usize) (a : Slice ir.program.Branch) :
    ir.program.mix_branches h a ⦃ _ => True ⦄ := by
  unfold ir.program.mix_branches; step*

@[step]
theorem number_draft_spec (q : math.rationals.Rational) :
    eval.heap.number_draft q ⦃ _ => True ⦄ := by
  unfold eval.heap.number_draft
  cases q <;> simp

open HeapSpec in
/-- Every node has a hash. -/
@[step]
theorem hash_node_spec (n : ir.program.Node) : ir.program.hash_node n ⦃ _ => True ⦄ := by
  unfold ir.program.hash_node
  cases n <;> step*

theorem hash_node_ok (n : ir.program.Node) : ∃ h, ir.program.hash_node n = ok h := by
  obtain ⟨h, hh, -⟩ := spec_imp_exists (hash_node_spec n)
  exact ⟨h, hh⟩

/-! ## `find` and `intern` -/

/-- What the probe of `find` gives: the id of a node equal to `node`, or none when no node is. -/
def FindHit (nodes : List ir.program.Node) (node : ir.program.Node) :
    Option Usize → Prop
  | some k => nodes[k.val]? = some node
  | none => ∀ (j : Nat) (m : ir.program.Node), nodes[j]? = some m → m ≠ node

/-- What `find` says of a table of valid nodes: the first index of a node equal to `node`. -/
def FindSays (nodes : List ir.program.Node) (node : ir.program.Node) :
    Option Usize → Prop
  | some k => nodes[k.val]? = some node ∧ ∀ j, j < k.val → nodes[j]? ≠ some node
  | none => ∀ (j : Nat) (m : ir.program.Node), nodes[j]? = some m → m ≠ node

/-- A node that is at one index of the table at most is at the first index where it is. -/
theorem findSays_of_hit {nodes : List ir.program.Node} {node : ir.program.Node} {o : Option Usize}
    (hu : ∀ i j : Nat, nodes[i]? = some node → nodes[j]? = some node → i = j)
    (h : FindHit nodes node o) : FindSays nodes node o := by
  cases o with
  | none => exact h
  | some k =>
    refine ⟨h, fun j hj hjn => ?_⟩
    have := hu j k.val hjn h
    omega

/-- The slots probed from the slot of the hash `H` before the step `s` hold ids of nodes that are
not `node`. -/
def ExprsProbed (E : ir.program.Exprs) (node : ir.program.Node) (H s : Nat) : Prop :=
  ∀ t < s, ∃ x : Usize, E.slots.val[(H + t) % E.slots.val.length]? = some x ∧
    x.val ≠ 0 ∧ ∀ m, E.nodes.val[x.val - 1]? = some m → m ≠ node

/-- No node is `node` when the probe met an empty slot or probed every slot. -/
theorem findSays_none {E : ir.program.Exprs} {node : ir.program.Node} (hx : ExprsIndexAgrees E)
    {H : Usize} (hH : ir.program.hash_node node = ok H) {s : Nat} (hp : ExprsProbed E node H.val s)
    (hend : s = E.slots.val.length ∨
      E.slots.val[(H.val + s) % E.slots.val.length]? = some 0#usize) :
    FindHit E.nodes.val node none := by
  intro i m hm e
  subst e
  obtain ⟨H', hH', D, x, hD, hxs, hxi, hbefore⟩ := hx.2.2.2 i m hm
  rw [hH, ok.injEq] at hH'
  subst hH'
  have hfalse : ∀ t < s, t ≠ D := by
    intro t ht e
    subst e
    obtain ⟨y, hy, -, hne⟩ := hp t ht
    rw [hxs] at hy
    cases hy
    exact hne m (by rw [hxi]; simpa using hm) rfl
  rcases hend with rfl | h0
  · exact hfalse D hD rfl
  · rcases Nat.lt_trichotomy D s with hlt | rfl | hgt
    · exact hfalse D hlt rfl
    · rw [hxs] at h0; cases h0; simp at hxi
    · obtain := hbefore s hgt 0#usize h0
      simp_all

open HeapSpec in
theorem exprs_find_loop_spec (E : ir.program.Exprs) (node : ir.program.Node)
    (hE : ∀ n ∈ E.nodes.val, NodeValid n) (hn : NodeValid node) (hx : ExprsIndexAgrees E)
    {H : Usize} (hH : ir.program.hash_node node = ok H) (k : Usize) (steps : Usize)
    (hs : steps.val ≤ E.slots.val.length)
    (hk : k.val = (H.val + steps.val) % E.slots.val.length)
    (hp : ExprsProbed E node H.val steps.val) :
    ir.program.Exprs.find_loop E.nodes E.slots node (alloc.vec.Vec.len E.slots) k none steps
      ⦃ o => FindHit E.nodes.val node o ⦄ := by
  have hn0 : 0 < E.slots.val.length := by have := hx.1; omega
  unfold ir.program.Exprs.find_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Option Usize × Usize => E.slots.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ E.slots.val.length ∧
      q.1.val = (H.val + q.2.2.val) % E.slots.val.length ∧
      match q.2.1 with
      | none => ExprsProbed E node H.val q.2.2.val
      | some id => FindHit E.nodes.val node (some id))
  · rintro ⟨k, found, steps⟩ ⟨hs, hk, hf⟩
    unfold ir.program.Exprs.find_loop.body
    cases found with
    | some id =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact hf
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hlen : (alloc.vec.Vec.len E.slots).val = E.slots.val.length :=
        alloc.vec.Vec.len_val _
      by_cases hlt : steps < alloc.vec.Vec.len E.slots
      · simp only [hlt, ↓reduceIte]
        have hlt' : steps.val < E.slots.val.length := by scalar_tac
        have hkl : k.val < E.slots.val.length := by rw [hk]; exact Nat.mod_lt _ hn0
        obtain ⟨x, hxk⟩ : ∃ x, E.slots.val[k.val]? = some x :=
          ⟨_, List.getElem?_eq_getElem hkl⟩
        rw [vec_index_ok hxk, bind_ok]
        by_cases hx0 : x = 0#usize
        · subst hx0
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
          exact findSays_none hx hH hf (Or.inr (by rw [← hk]; exact hxk))
        · have hx0' : x.val ≠ 0 := fun h => hx0 (usize_ext (by simp [h]))
          simp only [bne_iff_ne, ne_eq, hx0, not_false_eq_true, ↓reduceIte]
          have hxle := hx.2.1 _ _ hxk
          obtain ⟨id, hid, hidv⟩ := usize_sub_ok (x := x) (y := 1#usize) (by simp; omega)
          rw [hid, bind_ok]
          obtain ⟨m, hm⟩ : ∃ m, E.nodes.val[id.val]? = some m :=
            ⟨_, List.getElem?_eq_getElem (by simp at hidv; omega)⟩
          rw [vec_index_ok hm, bind_ok]
          have hmv : NodeValid m := hE m (List.mem_of_getElem? hm)
          obtain ⟨b, hb, hbe⟩ := spec_imp_exists (same_node_spec m node hmv hn)
          rw [hb, bind_ok]
          obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
          have hi1v' : i1.val = k.val + 1 := by simpa using hi1v
          have ek : (if i1 = alloc.vec.Vec.len E.slots then (0#usize : Usize) else i1).val =
              (H.val + (steps.val + 1)) % E.slots.val.length := by
            rw [← Nat.add_assoc, ← mod_step hn0, ← hk]
            by_cases e : i1 = alloc.vec.Vec.len E.slots
            · have : k.val + 1 = E.slots.val.length := by
                have := congrArg UScalar.val e; rw [hlen] at this; omega
              simp [e, this]
            · have : k.val + 1 ≠ E.slots.val.length := by
                intro h'; apply e; apply usize_ext; rw [hlen]; omega
              simp [e, this, hi1v']
          obtain ⟨s1, hs1, hs1v⟩ := usize_add_ok (x := steps) (y := 1#usize) (by simp; scalar_tac)
          have hs1v' : s1.val = steps.val + 1 := by simpa using hs1v
          by_cases hbt : b = true
          · simp only [hbt, ↓reduceIte, bind_ok, hi1, hs1]
            split
            · rename_i e; simp only [bind_ok, spec_ok]
              refine ⟨⟨by simp at hs1v; omega, ?_, ?_⟩, by simp at hs1v; omega⟩
              · have := ek; rw [ite_eq_left e] at this; rw [this, hs1v']
              · show E.nodes.val[id.val]? = some node
                rw [hm, hbe.mp hbt]
            · rename_i e; simp only [bind_ok, spec_ok]
              refine ⟨⟨by simp at hs1v; omega, ?_, ?_⟩, by simp at hs1v; omega⟩
              · have := ek; rw [ite_eq_right e] at this; rw [this, hs1v']
              · show E.nodes.val[id.val]? = some node
                rw [hm, hbe.mp hbt]
          · simp only [hbt, Bool.false_eq_true, ↓reduceIte, bind_ok, hi1, hs1]
            have hp' : ExprsProbed E node H.val (steps.val + 1) := by
              intro t ht
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
              · exact hf t ht
              · refine ⟨x, by rw [← hk]; exact hxk, hx0', fun m' hm' e => hbt ?_⟩
                have : x.val - 1 = id.val := by simp at hidv; omega
                rw [this, hm] at hm'
                cases hm'
                exact hbe.mpr e
            split
            · rename_i e; simp only [bind_ok, spec_ok]
              refine ⟨⟨by simp at hs1v; omega, ?_, ?_⟩, by simp at hs1v; omega⟩
              · have := ek; rw [ite_eq_left e] at this; rw [this, hs1v']
              · simp only [hs1v]; simpa using hp'
            · rename_i e; simp only [bind_ok, spec_ok]
              refine ⟨⟨by simp at hs1v; omega, ?_, ?_⟩, by simp at hs1v; omega⟩
              · have := ek; rw [ite_eq_right e] at this; rw [this, hs1v']
              · simp only [hs1v]; simpa using hp'
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hge : steps.val = E.slots.val.length := by scalar_tac
        exact findSays_none hx hH hf (Or.inl hge)
  · exact ⟨hs, hk, hp⟩

open HeapSpec in
/-- `Exprs::find` gives the first index of a node equal to `node`, or none when no node is, when
no two nodes of the table are equal to `node`. -/
theorem exprs_find_spec (E : ir.program.Exprs) (node : ir.program.Node)
    (hE : ∀ n ∈ E.nodes.val, NodeValid n) (hn : NodeValid node) (hx : ExprsIndexAgrees E)
    (hu : ∀ i j : Nat, E.nodes.val[i]? = some node → E.nodes.val[j]? = some node → i = j) :
    ir.program.Exprs.find E node ⦃ r => FindSays E.nodes.val node r ⦄ := by
  have hn0 : 0 < E.slots.val.length := by have := hx.1; omega
  unfold ir.program.Exprs.find
  obtain ⟨H, hH⟩ := hash_node_ok node
  rw [hH, bind_ok]
  obtain ⟨k, hk, hkv⟩ := usize_rem_ok (x := H) (y := alloc.vec.Vec.len E.slots)
    (by have := alloc.vec.Vec.len_val E.slots; simp only [alloc.vec.Vec.length] at this; omega)
  rw [hk, bind_ok]
  exact spec_mono (exprs_find_loop_spec E node hE hn hx hH k 0#usize (by simp) (by rw [hkv]; simp)
    (fun t ht => absurd ht (by simp))) (fun o ho => findSays_of_hit hu ho)

/-! ## Growing the index -/

/-- The slots `slots` index the first `i` nodes as `ExprsIndexAgrees` says. -/
def ExprSlotsFor (nodes : List ir.program.Node) (slots : List Usize) (i : Nat) : Prop :=
  (∀ (k : Nat) (x : Usize), slots[k]? = some x → x.val ≤ i) ∧
  (∀ (k k' : Nat) (x : Usize), slots[k]? = some x → slots[k']? = some x → x.val ≠ 0 → k = k') ∧
  ∀ j < i, ∀ (n : ir.program.Node), nodes[j]? = some n →
    ∃ H : Usize, ir.program.hash_node n = ok H ∧
      ∃ (D : Nat) (x : Usize), D < slots.length ∧ slots[(H.val + D) % slots.length]? = some x ∧
        x.val = j + 1 ∧ ∀ d' < D, ∀ y : Usize,
          slots[(H.val + d') % slots.length]? = some y → y.val ≠ 0

open HeapSpec in
/-- The id of the node `i` plus one placed at the first empty slot from its hash. -/
theorem exprSlotsFor_insert (nodes : List ir.program.Node) (slots : List Usize) (i : Nat)
    (hs : ExprSlotsFor nodes slots i) {n : ir.program.Node} (hn : nodes[i]? = some n)
    {H : Usize} (hH : ir.program.hash_node n = ok H) {k : Nat} (hk : EmptyFrom slots H.val k)
    (u : Usize) (hu : u.val = i + 1) : ExprSlotsFor nodes (slots.set k u) (i + 1) := by
  obtain ⟨hle, hd, hcl⟩ := hs
  obtain ⟨D, hD, rfl, hz, hb⟩ := hk
  have hn0 : 0 < slots.length := by omega
  have hK : (H.val + D) % slots.length < slots.length := Nat.mod_lt _ hn0
  have hset := getElem?_set_eq slots hK u
  have hne : ∀ (j : Nat) (y : Usize), slots[j]? = some y → y.val ≠ 0 →
      (H.val + D) % slots.length ≠ j := by
    intro j y hy hy0 e
    rw [← e, hz] at hy
    cases hy
    exact hy0 rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j x hx
    rw [hset] at hx
    split at hx
    · cases hx; omega
    · have := hle j x hx; omega
  · intro j j' x h1 h2 hx0
    rw [hset] at h1 h2
    split at h1 <;> split at h2
    · rename_i e1 e2; rw [← e1, ← e2]
    · cases h1; have := hle _ _ h2; omega
    · cases h2; have := hle _ _ h1; omega
    · exact hd j j' x h1 h2 hx0
  · intro j hj n' hn'
    simp only [List.length_set]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · obtain ⟨H', hH', D', x, hD', hx, hxv, hb'⟩ := hcl j hj n' hn'
      refine ⟨H', hH', D', x, hD', ?_, hxv, ?_⟩
      · rw [hset, ite_eq_right (hne _ _ hx (by omega))]; exact hx
      · intro d' hd' y hy
        rw [hset] at hy
        split at hy
        · cases hy; omega
        · exact hb' d' hd' y hy
    · rw [hn] at hn'
      cases hn'
      refine ⟨H, hH, D, u, hD, by rw [hset, ite_eq_left rfl], hu, ?_⟩
      intro d' hd' y hy
      obtain ⟨y', hy', hy0⟩ := hb d' hd'
      rw [hset, ite_eq_right (hne _ _ hy' hy0), hy'] at hy
      cases hy
      exact hy0

open HeapSpec in
theorem exprs_grow_loop_spec (nodes : alloc.vec.Vec ir.program.Node)
    (slots : alloc.vec.Vec Usize) (i : Usize) (hi : i.val ≤ nodes.val.length)
    (hlen : nodes.val.length < slots.val.length) (hs : ExprSlotsFor nodes.val slots.val i.val) :
    ir.program.Exprs.grow_loop nodes slots i ⦃ s =>
      s.val.length = slots.val.length ∧ ExprSlotsFor nodes.val s.val nodes.val.length ⦄ := by
  unfold ir.program.Exprs.grow_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => nodes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ nodes.val.length ∧ q.1.val.length = slots.val.length ∧
      ExprSlotsFor nodes.val q.1.val q.2.val)
  · rintro ⟨sl, i⟩ ⟨hi, hl, hs⟩
    dsimp only at hi hl hs ⊢
    unfold ir.program.Exprs.grow_loop.body
    by_cases hlt : i < alloc.vec.Vec.len nodes
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < nodes.val.length := by scalar_tac
      obtain ⟨n, hn⟩ : ∃ n, nodes.val[i.val]? = some n :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hn, bind_ok]
      obtain ⟨H, hH⟩ := hash_node_ok n
      rw [hH, bind_ok]
      have hz : ∃ j : Nat, (alloc.vec.Vec.deref sl).val[j]? = some 0#usize := by
        rw [deref_val]; exact exists_zero_slot sl.val i.val (by omega) hs.1 hs.2.1
      obtain ⟨k, hk, hkp⟩ := spec_imp_exists (empty_slot_spec (alloc.vec.Vec.deref sl) H hz)
      rw [deref_val] at hkp
      rw [hk, bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
      have hkl : k.val < sl.val.length := by
        obtain ⟨D, -, e, -, -⟩ := hkp; rw [e]; exact Nat.mod_lt _ (by omega)
      obtain ⟨x0, hx0⟩ : ∃ x, sl.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hkl⟩
      simp only [hi3, bind_ok, vec_index_mut_ok hx0]
      show (ok (cont (sl.set k i3, i3)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, by simp [hl], ?_⟩, by omega⟩
      simp only [alloc.vec.Vec.set_val_eq]
      rw [hi3v']
      exact exprSlotsFor_insert nodes.val sl.val i.val hs hn hH hkp i3 hi3v'
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = nodes.val.length := by scalar_tac
      exact ⟨hl, this ▸ hs⟩
  · exact ⟨hi, rfl, hs⟩

theorem exprsIndexAgrees_of_slotsFor {E : ir.program.Exprs}
    (hl : E.nodes.val.length < E.slots.val.length)
    (hs : ExprSlotsFor E.nodes.val E.slots.val E.nodes.val.length) : ExprsIndexAgrees E :=
  ⟨hl, hs.1, hs.2.1, fun i n hn => hs.2.2 i (List.getElem?_eq_some_iff.mp hn).1 n hn⟩

open HeapSpec in
/-- Slots of a size above the nodes that index them all: those of `grow_loop` from empty slots. -/
theorem exists_exprSlots (nodes : alloc.vec.Vec ir.program.Node) (size : Usize)
    (hlen : nodes.val.length < size.val) :
    ∃ s : alloc.vec.Vec Usize, s.val.length = size.val ∧
      ExprSlotsFor nodes.val s.val nodes.val.length := by
  obtain ⟨sl, -, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize size (by rfl))
  have hs0 : ExprSlotsFor nodes.val sl.val (0#usize : Usize).val := by
    refine ⟨?_, ?_, fun j hj => absurd hj (by simp)⟩
    · intro k x hk
      rw [hslv] at hk
      simp only [List.getElem?_replicate] at hk
      split at hk <;> simp at hk
      subst hk; simp
    · intro k k' x hk _ hx0
      rw [hslv] at hk
      simp only [List.getElem?_replicate] at hk
      split at hk <;> simp at hk
      subst hk; simp at hx0
  obtain ⟨s, -, hsl', hsf⟩ := spec_imp_exists (exprs_grow_loop_spec nodes sl 0#usize (by simp)
    (by rw [hslv]; simp; omega) hs0)
  exact ⟨s, by rw [hsl', hslv]; simp, hsf⟩

open HeapSpec in
/-- `Exprs::grow` gives the table with an index of more slots than the nodes and one more, that
agrees with the nodes. -/
theorem exprs_grow_spec (E : ir.program.Exprs) (hx : ExprsIndexAgrees E)
    (hroom : E.nodes.val.length + 2 ≤ Usize.max) :
    ir.program.Exprs.grow E ⦃ E' => ∃ s : alloc.vec.Vec Usize,
      E' = { E with slots := s } ∧ E.nodes.val.length + 1 < s.val.length ∧
      ExprsIndexAgrees E' ⦄ := by
  have hn := hx.1
  have hlen : (alloc.vec.Vec.len E.slots).val = E.slots.val.length :=
    alloc.vec.Vec.len_val _
  unfold ir.program.Exprs.grow
  obtain ⟨half, hhalf, hhv⟩ := UScalar.div_spec core.num.Usize.MAX (y := 2#usize) (by simp)
  rw [hhalf, bind_ok]
  obtain ⟨size, hsize, hsv⟩ : ∃ size : Usize,
      (if alloc.vec.Vec.len E.slots ≤ half then alloc.vec.Vec.len E.slots * 2#usize
        else ok core.num.Usize.MAX) = ok size ∧ E.nodes.val.length + 1 < size.val := by
    split
    · rename_i hle
      have hle' : E.slots.val.length ≤ Usize.max / 2 := by
        have : half.val ≤ Usize.max / 2 := by rw [hhv]; simp [core.num.Usize.MAX]
        scalar_tac
      obtain ⟨z, hz, hv⟩ := spec_imp_exists (UScalar.mul_spec (x := alloc.vec.Vec.len E.slots)
        (y := 2#usize) (by scalar_tac))
      exact ⟨z, hz, by simp at hv; omega⟩
    · exact ⟨_, rfl, by simp [core.num.Usize.MAX]; omega⟩
  rw [hsize, bind_ok]
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize size (by rfl))
  rw [hsl, bind_ok]
  have hs0 : ExprSlotsFor E.nodes.val sl.val (0#usize : Usize).val := by
    refine ⟨?_, ?_, fun j hj => absurd hj (by simp)⟩
    · intro k x hk
      rw [hslv] at hk
      simp only [List.getElem?_replicate] at hk
      split at hk <;> simp at hk
      subst hk; simp
    · intro k k' x hk _ hx0
      rw [hslv] at hk
      simp only [List.getElem?_replicate] at hk
      split at hk <;> simp at hk
      subst hk; simp at hx0
  obtain ⟨s, hs, hsl', hsf⟩ := spec_imp_exists (exprs_grow_loop_spec E.nodes sl 0#usize
    (by simp) (by rw [hslv]; simp; omega) hs0)
  rw [hs, bind_ok, spec_ok]
  have hsl2 : E.nodes.val.length + 1 < s.val.length := by rw [hsl', hslv]; simp; omega
  exact ⟨s, rfl, hsl2, exprsIndexAgrees_of_slotsFor (by dsimp only; omega) hsf⟩

/-- What `intern` gives: the id of the equal node that the table had, or of the node that it
added at the end, when the table had none equal to it; the index of the table agrees with it. -/
def InternSays (E : ir.program.Exprs) (node : ir.program.Node) (r : Usize × ir.program.Exprs) :
    Prop :=
  ((r.2.nodes.val = E.nodes.val ∧ E.nodes.val[r.1.val]? = some node ∧
      ∀ j, j < r.1.val → E.nodes.val[j]? ≠ some node) ∨
  (r.2.nodes.val = E.nodes.val ++ [node] ∧ r.1.val = E.nodes.val.length ∧
      ∀ (j : Nat) (m : ir.program.Node), E.nodes.val[j]? = some m → m ≠ node)) ∧
  ExprsIndexAgrees r.2

open HeapSpec in
theorem exprs_intern_spec (E : ir.program.Exprs) (node : ir.program.Node)
    (hE : ∀ n ∈ E.nodes.val, NodeValid n) (hn : NodeValid node) (hx : ExprsIndexAgrees E)
    (hu : ∀ i j : Nat, E.nodes.val[i]? = some node → E.nodes.val[j]? = some node → i = j)
    (hcap : E.nodes.val.length + 2 ≤ Usize.max) :
    ir.program.Exprs.intern E node ⦃ r => InternSays E node r ⦄ := by
  unfold ir.program.Exprs.intern
  refine spec_bind (exprs_find_spec E node hE hn hx hu) ?_
  intro o ho
  cases o with
  | some k =>
    dsimp only
    rw [spec_ok]
    exact ⟨Or.inl ⟨rfl, ho.1, ho.2⟩, hx⟩
  | none =>
    dsimp only
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := alloc.vec.Vec.len E.nodes) (y := 1#usize)
      (by simp; omega)
    obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec (alloc.vec.Vec.len E.slots)
      (y := 2#usize) (by simp)
    rw [hi1, bind_ok, hi3, bind_ok]
    refine spec_bind (Pₘ := fun E1 : ir.program.Exprs => E1.nodes = E.nodes ∧
      ExprsIndexAgrees E1 ∧ E.nodes.val.length + 1 < E1.slots.val.length) ?_ ?_
    · split
      · refine spec_mono (exprs_grow_spec E hx hcap) ?_
        rintro E' ⟨s, rfl, hlt, hix⟩
        exact ⟨rfl, hix, hlt⟩
      · rename_i hng
        rw [spec_ok]
        refine ⟨rfl, hx, ?_⟩
        have hng' : ¬ (i3.val < i1.val) := hng
        have := hx.1
        have e1 : (1#usize : Usize).val = 1 := rfl
        have e2 : (2#usize : Usize).val = 2 := rfl
        have hsl : (alloc.vec.Vec.len E.slots).val = E.slots.val.length :=
          alloc.vec.Vec.len_val _
        have hnl : (alloc.vec.Vec.len E.nodes).val = E.nodes.val.length :=
          alloc.vec.Vec.len_val _
        rw [e1, hnl] at hi1v
        rw [e2, hsl] at hi3v
        omega
    rintro E1 ⟨hn1, hix1, hlt1⟩
    obtain ⟨H, hH⟩ := hash_node_ok node
    rw [hH, bind_ok]
    have hcl : E1.nodes.val.length < Usize.max := by rw [hn1]; omega
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec E1.nodes node hcl)
    rw [hv, bind_ok]
    have hvl : (alloc.vec.Vec.len v).val = E.nodes.val.length + 1 := by
      have e : (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val v
      rw [e, hvv, hn1]
      simp
    obtain ⟨id, hid, hidv⟩ := usize_sub_ok (x := alloc.vec.Vec.len v) (y := 1#usize)
      (by rw [hvl]; simp)
    have hid' : id.val = E.nodes.val.length := by rw [hidv, hvl]; simp
    rw [hid, bind_ok]
    have hz : ∃ j : Nat, (alloc.vec.Vec.deref E1.slots).val[j]? = some 0#usize := by
      rw [deref_val]
      exact exists_zero_slot E1.slots.val E1.nodes.val.length (by rw [hn1]; omega) hix1.2.1
        hix1.2.2.1
    obtain ⟨k, hk, hkp⟩ := spec_imp_exists (empty_slot_spec _ H hz)
    rw [deref_val] at hkp
    rw [hk, bind_ok]
    obtain ⟨i5, hi5, hi5v⟩ := usize_add_ok (x := id) (y := 1#usize) (by simp; omega)
    have hi5v' : i5.val = E.nodes.val.length + 1 := by rw [hi5v, hid']; simp
    have hkl : k.val < E1.slots.val.length := by
      obtain ⟨D, -, e, -, -⟩ := hkp
      rw [e]
      exact Nat.mod_lt _ (by omega)
    obtain ⟨x0, hx0⟩ : ∃ x, E1.slots.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [hi5, bind_ok, vec_index_mut_ok hx0, bind_ok]
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    have hnodes : v.val = E.nodes.val ++ [node] := by rw [hvv, hn1]
    refine ⟨Or.inr ⟨hnodes, hid', ho⟩, ?_⟩
    dsimp only
    have hs1 : ExprSlotsFor v.val E1.slots.val E.nodes.val.length := by
      refine ⟨fun k x hk => by have := hix1.2.1 k x hk; rw [hn1] at this; exact this,
        hix1.2.2.1, fun j hj n hn => ?_⟩
      have hj' : E1.nodes.val[j]? = some n := by
        rw [hn1]; rw [hnodes, List.getElem?_append_left hj] at hn; exact hn
      exact hix1.2.2.2 j n hj'
    have hcn : v.val[E.nodes.val.length]? = some node := by rw [hnodes]; simp
    have hs := exprSlotsFor_insert v.val E1.slots.val E.nodes.val.length hs1 hcn hH hkp i5 hi5v'
    refine exprsIndexAgrees_of_slotsFor (E := { nodes := v, slots := alloc.vec.Vec.set E1.slots k i5 }) ?_ ?_
    · show v.val.length < (alloc.vec.Vec.set E1.slots k i5).val.length
      rw [alloc.vec.Vec.set_val_eq, List.length_set, hnodes]; simp; omega
    · show ExprSlotsFor v.val (alloc.vec.Vec.set E1.slots k i5).val v.val.length
      rw [alloc.vec.Vec.set_val_eq, hnodes]
      rw [hnodes] at hs
      simpa using hs

/-- No two nodes of the table are equal: the table is hash-consed at the level of the Rust data. -/
def DistinctNodes (L : List ir.program.Node) : Prop :=
  ∀ (i j : Nat) (n : ir.program.Node), L[i]? = some n → L[j]? = some n → i = j

theorem DistinctNodes.nil : DistinctNodes [] := fun i _ n h => by simp at h

/-- `intern` keeps the nodes of the table distinct. -/
theorem InternSays.distinct {E : ir.program.Exprs} {node : ir.program.Node} {r : Usize × ir.program.Exprs}
    (h : InternSays E node r) (hd : DistinctNodes E.nodes.val) : DistinctNodes r.2.nodes.val := by
  rcases h.1 with ⟨h1, -⟩ | ⟨h1, _, h3⟩
  · rw [h1]; exact hd
  · rw [h1]
    intro i j n hi hj
    by_cases hli : i < E.nodes.val.length <;> by_cases hlj : j < E.nodes.val.length
    · rw [List.getElem?_append_left hli] at hi
      rw [List.getElem?_append_left hlj] at hj
      exact hd i j n hi hj
    · have hj' : j = E.nodes.val.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        simp at this; omega
      subst hj'
      simp at hj
      subst hj
      rw [List.getElem?_append_left hli] at hi
      exact absurd rfl (h3 i _ hi)
    · have hi' : i = E.nodes.val.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simp at this; omega
      subst hi'
      simp at hi
      subst hi
      rw [List.getElem?_append_left hlj] at hj
      exact absurd rfl (h3 j _ hj)
    · have hi' : i = E.nodes.val.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simp at this; omega
      have hj' : j = E.nodes.val.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        simp at this; omega
      rw [hi', hj']

theorem exprs_new_spec : ir.program.Exprs.new ⦃ E => E.nodes.val = [] ∧ ExprsIndexAgrees E ⦄ := by
  unfold ir.program.Exprs.new
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize 16#usize (by rfl))
  rw [hsl, bind_ok, spec_ok]
  refine ⟨rfl, ?_, ?_, ?_, fun i n hn => by simp [alloc.vec.Vec.new] at hn⟩
  · show ([] : List ir.program.Node).length < sl.val.length
    rw [hslv]; simp
  · intro k x hk
    have hk' : sl.val[k]? = some x := hk
    rw [hslv, List.getElem?_replicate] at hk'
    split at hk' <;> simp at hk'
    subst hk'
    simp
  · intro k k' x hk _ hx0
    have hk' : sl.val[k]? = some x := hk
    rw [hslv, List.getElem?_replicate] at hk'
    split at hk' <;> simp at hk'
    subst hk'
    simp at hx0

end Lemma.Link.Encode
