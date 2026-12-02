module
public import Proofs.Encode.Named
public import Proofs.Heap.Nodes
public import Proofs.Plan.SameRational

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
  all_goals first
    | (simp [spec_ok]; done)
    | (simp [core.cmp.impls.PartialEqBool.eq])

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

/-! ## `find` and `intern` -/

/-- What `find` says of a table of valid nodes: the first index of a node equal to `node`. -/
def FindSays (nodes : List ir.program.Node) (node : ir.program.Node) :
    Option Usize → Prop
  | some k => nodes[k.val]? = some node ∧ ∀ j, j < k.val → nodes[j]? ≠ some node
  | none => ∀ (j : Nat) (m : ir.program.Node), nodes[j]? = some m → m ≠ node

theorem exprs_find_spec (E : ir.program.Exprs) (node : ir.program.Node)
    (hE : ∀ n ∈ E.nodes.val, NodeValid n) (hn : NodeValid node) :
    ir.program.Exprs.find E node ⦃ r => FindSays E.nodes.val node r ⦄ := by
  unfold ir.program.Exprs.find ir.program.Exprs.find_loop
  apply loop.spec_decr_nat (measure := fun (q : Option Usize × Usize) => E.nodes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ E.nodes.val.length ∧
      (∀ k, q.1 = some k → k.val < q.2.val ∧ FindSays E.nodes.val node (some k)) ∧
      (q.1 = none → ∀ j, j < q.2.val → ∀ m, E.nodes.val[j]? = some m → m ≠ node))
  · rintro ⟨found, i⟩ ⟨hi, hk, hnone⟩
    simp only at hi hk hnone ⊢
    unfold ir.program.Exprs.find_loop.body
    cases hf : found with
    | some k =>
      subst hf
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, spec_ok]
      obtain ⟨h1, h2⟩ := hk k rfl
      exact h2
    | none =>
      subst hf
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      split_ifs with h
      · have hlt : i.val < E.nodes.val.length := by scalar_tac
        step as ⟨m, hm⟩
        have hm' : E.nodes.val[i.val]? = some m := by
          rw [hm]; exact List.getElem?_eq_getElem hlt
        have hmv : NodeValid m := hE m (List.mem_of_getElem? hm')
        step with same_node_spec m node hmv hn as ⟨b, hb⟩
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte, bind_ok]
          step as ⟨i2, hi2⟩
          have hmn : m = node := hb.mp hbt
          subst hmn
          refine ⟨by omega, ?_, fun h => (by cases h), by omega⟩
          intro k hk
          cases hk
          refine ⟨by omega, hm', fun j hj hj' => ?_⟩
          exact hnone rfl j hj m hj' rfl
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte, bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, fun k hk => (by cases hk), fun _ j hj m' hm'' => ?_, by omega⟩
          rcases Nat.lt_or_ge j i.val with hl | hl
          · exact hnone rfl j hl m' hm''
          · have hji : j = i.val := by omega
            subst hji
            rw [hm'] at hm''
            injection hm'' with h
            subst h
            exact fun h => hbt (hb.mpr h)
      · simp only [spec_ok]
        intro j m hj
        have hl : i.val = E.nodes.val.length := by scalar_tac
        have : j < i.val := by
          by_contra hc
          have := (List.getElem?_eq_none (l := E.nodes.val) (i := j) (by omega : E.nodes.val.length ≤ j))
          rw [this] at hj; cases hj
        exact hnone rfl j this m hj
  · exact ⟨by simp, by simp, fun _ j hj => by simp at hj⟩

/-- What `intern` gives: the id of the equal node that the table had, or of the node that it
added at the end, when the table had none equal to it. -/
def InternSays (E : ir.program.Exprs) (node : ir.program.Node) (r : Usize × ir.program.Exprs) :
    Prop :=
  (r.2.nodes.val = E.nodes.val ∧ E.nodes.val[r.1.val]? = some node ∧
      ∀ j, j < r.1.val → E.nodes.val[j]? ≠ some node) ∨
  (r.2.nodes.val = E.nodes.val ++ [node] ∧ r.1.val = E.nodes.val.length ∧
      ∀ (j : Nat) (m : ir.program.Node), E.nodes.val[j]? = some m → m ≠ node)

theorem exprs_intern_spec (E : ir.program.Exprs) (node : ir.program.Node)
    (hE : ∀ n ∈ E.nodes.val, NodeValid n) (hn : NodeValid node)
    (hcap : E.nodes.val.length < Usize.max) :
    ir.program.Exprs.intern E node ⦃ r => InternSays E node r ⦄ := by
  unfold ir.program.Exprs.intern
  step with exprs_find_spec E node hE hn as ⟨o, ho⟩
  cases o with
  | some k =>
    simp only [spec_ok]
    exact Or.inl ⟨rfl, ho.1, ho.2⟩
  | none =>
    step as ⟨v, hv⟩
    simp only [alloc.vec.Vec.len]
    step as ⟨id, hid⟩
    refine Or.inr ⟨hv, ?_, ho⟩
    have : v.val.length = E.nodes.val.length + 1 := by rw [hv]; simp
    scalar_tac

/-- No two nodes of the table are equal: the table is hash-consed at the level of the Rust data. -/
def DistinctNodes (L : List ir.program.Node) : Prop :=
  ∀ (i j : Nat) (n : ir.program.Node), L[i]? = some n → L[j]? = some n → i = j

theorem DistinctNodes.nil : DistinctNodes [] := fun i _ n h => by simp at h

/-- `intern` keeps the nodes of the table distinct. -/
theorem InternSays.distinct {E : ir.program.Exprs} {node : ir.program.Node} {r : Usize × ir.program.Exprs}
    (h : InternSays E node r) (hd : DistinctNodes E.nodes.val) : DistinctNodes r.2.nodes.val := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _, h3⟩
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

theorem exprs_new_spec : ir.program.Exprs.new ⦃ E => E.nodes.val = [] ⦄ := by
  unfold ir.program.Exprs.new
  simp [spec_ok, alloc.vec.Vec.new]

end Lemma.Link.Encode
