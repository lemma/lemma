module
public import Proofs.Plan.PremisesRep

/-! A node of the table stands for one expression: `ExprRep` is functional. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- The hypothesis of the induction. -/
def PremIH (nodes : List ir.program.Node) (i : Nat) : Prop :=
  ∀ j, j < i → ∀ e e', ExprRep nodes j e → ExprRep nodes j e' → e = e'

theorem PremInv_Boolean {nodes : List ir.program.Node} {i : Nat} {e : Expr} {b : Bool}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Boolean b)) :
    e = .boolean b := by
  cases h <;> simp_all

theorem PremFun_Boolean {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {b : Bool}
    
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Boolean b)) : e = e' := by
  rw [PremInv_Boolean h hn, PremInv_Boolean h' hn]

theorem PremInv_Number {nodes : List ir.program.Node} {i : Nat} {e : Expr} {r : math.rationals.Rational}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Number r)) :
    e = .number (Rational.toQ r) := by
  cases h <;> simp_all

theorem PremFun_Number {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {r : math.rationals.Rational}
    
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Number r)) : e = e' := by
  rw [PremInv_Number h hn, PremInv_Number h' hn]

theorem PremInv_Text {nodes : List ir.program.Node} {i : Nat} {e : Expr} {v : alloc.vec.Vec U32}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Text v)) :
    e = .text (v.val.map (·.val)) := by
  cases h <;> simp_all

theorem PremFun_Text {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {v : alloc.vec.Vec U32}
    
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Text v)) : e = e' := by
  rw [PremInv_Text h hn, PremInv_Text h' hn]

theorem PremInv_SelfInstance {nodes : List ir.program.Node} {i : Nat} {e : Expr} 
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.SelfInstance)) :
    e = .self := by
  cases h <;> simp_all

theorem PremFun_SelfInstance {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} 
    
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.SelfInstance)) : e = e' := by
  rw [PremInv_SelfInstance h hn, PremInv_SelfInstance h' hn]

theorem PremInv_Name {nodes : List ir.program.Node} {i : Nat} {e : Expr} {u : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Name u)) :
    e = .name u.val := by
  cases h <;> simp_all [NatRep]

theorem PremFun_Name {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {u : Usize}
    
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Name u)) : e = e' := by
  rw [PremInv_Name h hn, PremInv_Name h' hn]

theorem PremInv_Binder {nodes : List ir.program.Node} {i : Nat} {e : Expr} {u : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Binder u)) :
    e = .binder u.val := by
  cases h <;> simp_all [NatRep]

theorem PremFun_Binder {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {u : Usize}
    
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Binder u)) : e = e' := by
  rw [PremInv_Binder h hn, PremInv_Binder h' hn]

theorem PremInv_SizeOf {nodes : List ir.program.Node} {i : Nat} {e : Expr} {m u : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.SizeOf m u)) :
    e = .sizeOf m.val u.val := by
  cases h <;> simp_all [NatRep]

theorem PremFun_SizeOf {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {m u : Usize}
    
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.SizeOf m u)) : e = e' := by
  rw [PremInv_SizeOf h hn, PremInv_SizeOf h' hn]

theorem PremFun_GivenNone {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {u : Usize}
    
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Given u none)) : e = e' := by
  rw [PremGiven_none_inv h hn, PremGiven_none_inv h' hn]

theorem PremInv_IsVeto {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.IsVeto a)) :
    ∃ x, ExprRep nodes a.val x ∧ e = .isVeto x := by
  cases h <;> simp_all

theorem PremFun_IsVeto {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.IsVeto a), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.IsVeto a)) : e = e' := by
  obtain ⟨x, hx, rfl⟩ := PremInv_IsVeto h hn
  obtain ⟨x', hx', rfl⟩ := PremInv_IsVeto h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx']

theorem PremInv_Lower {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Lower a)) :
    ∃ x, ExprRep nodes a.val x ∧ e = .lower x := by
  cases h <;> simp_all

theorem PremFun_Lower {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Lower a), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Lower a)) : e = e' := by
  obtain ⟨x, hx, rfl⟩ := PremInv_Lower h hn
  obtain ⟨x', hx', rfl⟩ := PremInv_Lower h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx']

theorem PremInv_Upper {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Upper a)) :
    ∃ x, ExprRep nodes a.val x ∧ e = .upper x := by
  cases h <;> simp_all

theorem PremFun_Upper {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Upper a), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Upper a)) : e = e' := by
  obtain ⟨x, hx, rfl⟩ := PremInv_Upper h hn
  obtain ⟨x', hx', rfl⟩ := PremInv_Upper h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx']

theorem PremInv_First {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.First a)) :
    ∃ x, ExprRep nodes a.val x ∧ e = .first x := by
  cases h <;> simp_all

theorem PremFun_First {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.First a), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.First a)) : e = e' := by
  obtain ⟨x, hx, rfl⟩ := PremInv_First h hn
  obtain ⟨x', hx', rfl⟩ := PremInv_First h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx']

theorem PremInv_Last {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Last a)) :
    ∃ x, ExprRep nodes a.val x ∧ e = .last x := by
  cases h <;> simp_all

theorem PremFun_Last {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Last a), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Last a)) : e = e' := by
  obtain ⟨x, hx, rfl⟩ := PremInv_Last h hn
  obtain ⟨x', hx', rfl⟩ := PremInv_Last h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx']

theorem PremInv_Unique {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Unique a)) :
    ∃ x, ExprRep nodes a.val x ∧ e = .unique x := by
  cases h <;> simp_all

theorem PremFun_Unique {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Unique a), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Unique a)) : e = e' := by
  obtain ⟨x, hx, rfl⟩ := PremInv_Unique h hn
  obtain ⟨x', hx', rfl⟩ := PremInv_Unique h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx']

theorem PremInv_Index {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Index a)) :
    ∃ x, ExprRep nodes a.val x ∧ e = .index x := by
  cases h <;> simp_all

theorem PremFun_Index {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Index a), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Index a)) : e = e' := by
  obtain ⟨x, hx, rfl⟩ := PremInv_Index h hn
  obtain ⟨x', hx', rfl⟩ := PremInv_Index h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx']

theorem PremInv_Range {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Range a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ e = .range x y := by
  cases h <;> simp_all

theorem PremFun_Range {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Range a b), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Range a b)) : e = e' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := PremInv_Range h hn
  obtain ⟨x', y', hx', hy', rfl⟩ := PremInv_Range h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy']

theorem PremInv_Member {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Member a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ e = .member x y := by
  cases h <;> simp_all

theorem PremFun_Member {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Member a b), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Member a b)) : e = e' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := PremInv_Member h hn
  obtain ⟨x', y', hx', hy', rfl⟩ := PremInv_Member h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy']

theorem PremInv_Append {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Append a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ e = .append x y := by
  cases h <;> simp_all

theorem PremFun_Append {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Append a b), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Append a b)) : e = e' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := PremInv_Append h hn
  obtain ⟨x', y', hx', hy', rfl⟩ := PremInv_Append h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy']

theorem PremInv_Map {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Map a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ e = .map x y := by
  cases h <;> simp_all

theorem PremFun_Map {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Map a b), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Map a b)) : e = e' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := PremInv_Map h hn
  obtain ⟨x', y', hx', hy', rfl⟩ := PremInv_Map h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy']

theorem PremInv_Filter {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Filter a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ e = .filter x y := by
  cases h <;> simp_all

theorem PremFun_Filter {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Filter a b), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Filter a b)) : e = e' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := PremInv_Filter h hn
  obtain ⟨x', y', hx', hy', rfl⟩ := PremInv_Filter h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy']

theorem PremInv_Find {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Find a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ e = .find x y := by
  cases h <;> simp_all

theorem PremFun_Find {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Find a b), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Find a b)) : e = e' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := PremInv_Find h hn
  obtain ⟨x', y', hx', hy', rfl⟩ := PremInv_Find h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy']

theorem PremInv_Any {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Any a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ e = .any x y := by
  cases h <;> simp_all

theorem PremFun_Any {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Any a b), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Any a b)) : e = e' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := PremInv_Any h hn
  obtain ⟨x', y', hx', hy', rfl⟩ := PremInv_Any h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy']

theorem PremInv_All {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.All a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ e = .all x y := by
  cases h <;> simp_all

theorem PremFun_All {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.All a b), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.All a b)) : e = e' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := PremInv_All h hn
  obtain ⟨x', y', hx', hy', rfl⟩ := PremInv_All h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy']

theorem PremInv_Product {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Product a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ e = .product x y := by
  cases h <;> simp_all

theorem PremFun_Product {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Product a b), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Product a b)) : e = e' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := PremInv_Product h hn
  obtain ⟨x', y', hx', hy', rfl⟩ := PremInv_Product h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy']

theorem PremInv_Top {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Top a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ e = .top x y := by
  cases h <;> simp_all

theorem PremFun_Top {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Top a b), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Top a b)) : e = e' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := PremInv_Top h hn
  obtain ⟨x', y', hx', hy', rfl⟩ := PremInv_Top h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy']

theorem PremInv_Sort {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize} {d : ir.syntax.Direction}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Sort a b d)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ e = .sort x y (directionIr d) := by
  cases h <;> simp_all

theorem PremFun_Sort {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize} {d : ir.syntax.Direction}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Sort a b d), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Sort a b d)) : e = e' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := PremInv_Sort h hn
  obtain ⟨x', y', hx', hy', rfl⟩ := PremInv_Sort h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy']

theorem PremInv_Sum {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize} {t : ir.syntax.Elem}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Sum a b t)) :
    ∃ x y ty, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧ ElemRep t ty ∧ e = .sum x y ty := by
  cases h <;> simp_all

theorem PremFun_Sum {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {a b : Usize} {t : ir.syntax.Elem}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Sum a b t), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Sum a b t)) : e = e' := by
  obtain ⟨x, y, ty, hx, hy, ht, rfl⟩ := PremInv_Sum h hn
  obtain ⟨x', y', ty', hx', hy', ht', rfl⟩ := PremInv_Sum h' hn
  rw [ih _ (hlt a.val (by simp [nodeParts])) x x' hx hx', ih _ (hlt b.val (by simp [nodeParts])) y y' hy hy',
    Lemma.Link.TMFun.elemRep_fun ht ht']

theorem PremFun_GivenSome {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {u k : Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Given u (some k)), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Given u (some k))) : e = e' := by
  obtain ⟨x, hx, rfl⟩ := PremGiven_some_inv2 h hn
  obtain ⟨x', hx', rfl⟩ := PremGiven_some_inv2 h' hn
  rw [ih _ (hlt k.val (by simp [nodeParts])) x x' hx hx']

theorem PremInv_Prim {nodes : List ir.program.Node} {i : Nat} {e : Expr} {o : ir.syntax.Op} {v : alloc.vec.Vec Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Prim o v)) :
    ∃ es, List.Forall₂ (ExprRep nodes) (ids v) es ∧ e = .prim (opIr o) es := by
  cases h <;> simp_all

theorem PremFun_Prim {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {o : ir.syntax.Op} {v : alloc.vec.Vec Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Prim o v), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Prim o v)) : e = e' := by
  obtain ⟨es, hes, rfl⟩ := PremInv_Prim h hn
  obtain ⟨es', hes', rfl⟩ := PremInv_Prim h' hn
  rw [PremF2_unique hes hes' (fun x hx p q hp hq => ih x (hlt x (by simpa [nodeParts] using hx)) p q hp hq)]

theorem PremInv_And {nodes : List ir.program.Node} {i : Nat} {e : Expr} {v : alloc.vec.Vec Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.And v)) :
    ∃ es, List.Forall₂ (ExprRep nodes) (ids v) es ∧ e = .and es := by
  cases h <;> simp_all

theorem PremFun_And {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {v : alloc.vec.Vec Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.And v), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.And v)) : e = e' := by
  obtain ⟨es, hes, rfl⟩ := PremInv_And h hn
  obtain ⟨es', hes', rfl⟩ := PremInv_And h' hn
  rw [PremF2_unique hes hes' (fun x hx p q hp hq => ih x (hlt x (by simpa [nodeParts] using hx)) p q hp hq)]

theorem PremInv_Or {nodes : List ir.program.Node} {i : Nat} {e : Expr} {v : alloc.vec.Vec Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Or v)) :
    ∃ es, List.Forall₂ (ExprRep nodes) (ids v) es ∧ e = .or es := by
  cases h <;> simp_all

theorem PremFun_Or {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {v : alloc.vec.Vec Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Or v), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Or v)) : e = e' := by
  obtain ⟨es, hes, rfl⟩ := PremInv_Or h hn
  obtain ⟨es', hes', rfl⟩ := PremInv_Or h' hn
  rw [PremF2_unique hes hes' (fun x hx p q hp hq => ih x (hlt x (by simpa [nodeParts] using hx)) p q hp hq)]

theorem PremInv_Violate {nodes : List ir.program.Node} {i : Nat} {e : Expr} {g : Usize} {v : alloc.vec.Vec Usize} {t : ir.syntax.Ty}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Violate g v t)) :
    ∃ es ty, List.Forall₂ (ExprRep nodes) (ids v) es ∧ TyRep t ty ∧ e = .violate g.val es ty := by
  cases h <;> simp_all [NatRep]

theorem PremFun_Violate {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {g : Usize} {v : alloc.vec.Vec Usize} {t : ir.syntax.Ty}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Violate g v t), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Violate g v t)) : e = e' := by
  obtain ⟨es, ty, hes, ht, rfl⟩ := PremInv_Violate h hn
  obtain ⟨es', ty', hes', ht', rfl⟩ := PremInv_Violate h' hn
  rw [PremF2_unique hes hes' (fun x hx p q hp hq => ih x (hlt x (by simpa [nodeParts] using hx)) p q hp hq),
    Lemma.Link.TMFun.tyRep_fun ht ht']

theorem PremInv_List {nodes : List ir.program.Node} {i : Nat} {e : Expr} {v : alloc.vec.Vec Usize} {t : ir.syntax.Elem}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.List v t)) :
    ∃ es ty, List.Forall₂ (ExprRep nodes) (ids v) es ∧ ElemRep t ty ∧ e = .list es ty := by
  cases h <;> simp_all

theorem PremFun_List {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {v : alloc.vec.Vec Usize} {t : ir.syntax.Elem}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.List v t), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.List v t)) : e = e' := by
  obtain ⟨es, ty, hes, ht, rfl⟩ := PremInv_List h hn
  obtain ⟨es', ty', hes', ht', rfl⟩ := PremInv_List h' hn
  rw [PremF2_unique hes hes' (fun x hx p q hp hq => ih x (hlt x (by simpa [nodeParts] using hx)) p q hp hq),
    Lemma.Link.TMFun.elemRep_fun ht ht']

theorem PremInv_Lookup {nodes : List ir.program.Node} {i : Nat} {e : Expr} {t : Usize} {v : alloc.vec.Vec Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Lookup t v)) :
    ∃ x es, ExprRep nodes t.val x ∧ List.Forall₂ (ExprRep nodes) (ids v) es ∧ e = .lookup x es := by
  cases h <;> simp_all

theorem PremFun_Lookup {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {t : Usize} {v : alloc.vec.Vec Usize}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Lookup t v), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Lookup t v)) : e = e' := by
  obtain ⟨x, es, hx, hes, rfl⟩ := PremInv_Lookup h hn
  obtain ⟨x', es', hx', hes', rfl⟩ := PremInv_Lookup h' hn
  rw [ih _ (hlt t.val (by simp [nodeParts])) x x' hx hx',
    PremF2_unique hes hes' (fun y hy p q hp hq => ih y (hlt y (by simp [nodeParts, hy])) p q hp hq)]

theorem PremInv_Project {nodes : List ir.program.Node} {i : Nat} {e : Expr} {k u : Usize} {ds : alloc.vec.Vec Usize} {t : ir.syntax.Ty}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Project k u ds t)) :
    ∃ x s ty, ExprRep nodes k.val x ∧ SetRep ds s ∧ TyRep t ty ∧ e = .project x u.val s ty := by
  cases h <;> simp_all [NatRep]

theorem PremFun_Project {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {k u : Usize} {ds : alloc.vec.Vec Usize} {t : ir.syntax.Ty}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Project k u ds t), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Project k u ds t)) : e = e' := by
  obtain ⟨x, s, ty, hx, hs, ht, rfl⟩ := PremInv_Project h hn
  obtain ⟨x', s', ty', hx', hs', ht', rfl⟩ := PremInv_Project h' hn
  rw [ih _ (hlt k.val (by simp [nodeParts])) x x' hx hx', hs.2.2, hs'.2.2, Lemma.Link.TMFun.tyRep_fun ht ht']

theorem PremArgsRep_fun {nodes : List ir.program.Node} {i : Nat} (ih : PremIH nodes i) :
    ∀ (args : List ir.program.Argument) {x y : List (Nat × Expr)},
      (∀ a ∈ args, a.expr.val < i) → ArgsRep nodes args x → ArgsRep nodes args y → x = y := by
  intro args
  induction args with
  | nil => intro x y _ h1 h2; cases h1; cases h2; rfl
  | cons a rest ihr =>
    intro x y hb h1 h2
    cases h1 with
    | cons hl he hr =>
      cases h2 with
      | cons hl' he' hr' =>
        rw [← hl.1, ← hl'.1, ihr (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) hr hr',
          ih _ (hb a List.mem_cons_self) _ _ he he']

theorem PremFactorsRep_fun {nodes : List ir.program.Node} {i : Nat} (ih : PremIH nodes i) :
    ∀ (fs : List ir.program.Factor) {x y : List (Expr × Nat × Nat × Int)},
      (∀ f ∈ fs, f.instance.val < i) → FactorsRep nodes fs x → FactorsRep nodes fs y → x = y := by
  intro fs
  induction fs with
  | nil => intro x y _ h1 h2; cases h1; cases h2; rfl
  | cons f rest ihr =>
    intro x y hb h1 h2
    cases h1 with
    | cons he hm hu hz hr =>
      cases h2 with
      | cons he' hm' hu' hz' hr' =>
        rw [← hm.1, ← hm'.1, ← hu.1, ← hu'.1, ← hz.1, ← hz'.1,
          ihr (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) hr hr',
          ih _ (hb f List.mem_cons_self) _ _ he he']

theorem PremBranchesRep_fun {nodes : List ir.program.Node} {i : Nat} (ih : PremIH nodes i) :
    ∀ (bs : List ir.program.Branch) {x y : List (Expr × Expr)},
      (∀ b ∈ bs, b.condition.val < i ∧ b.value.val < i) → BranchesRep nodes bs x →
      BranchesRep nodes bs y → x = y := by
  intro bs
  induction bs with
  | nil => intro x y _ h1 h2; cases h1; cases h2; rfl
  | cons b rest ihr =>
    intro x y hb h1 h2
    cases h1 with
    | cons hc hv hr =>
      cases h2 with
      | cons hc' hv' hr' =>
        rw [ihr (fun c hc'' => hb c (List.mem_cons_of_mem _ hc'')) hr hr',
          ih _ (hb b List.mem_cons_self).1 _ _ hc hc',
          ih _ (hb b List.mem_cons_self).2 _ _ hv hv']

theorem PremInv_Apply {nodes : List ir.program.Node} {i : Nat} {e : Expr} {d n : Usize} {args : alloc.vec.Vec ir.program.Argument}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Apply d n args)) :
    ∃ ars, ArgsRep nodes args.val ars ∧ e = .apply d.val n.val ars := by
  cases h <;> simp_all [NatRep]

theorem PremFun_Apply {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {d n : Usize} {args : alloc.vec.Vec ir.program.Argument}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Apply d n args), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Apply d n args)) : e = e' := by
  obtain ⟨ars, hars, rfl⟩ := PremInv_Apply h hn
  obtain ⟨ars', hars', rfl⟩ := PremInv_Apply h' hn
  rw [PremArgsRep_fun ih args.val (fun a ha => hlt _ (by simp [nodeParts]; exact ⟨a, ha, rfl⟩)) hars hars']

theorem PremInv_Unit {nodes : List ir.program.Node} {i : Nat} {e : Expr} {fs : alloc.vec.Vec ir.program.Factor}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Unit fs)) :
    ∃ fl, FactorsRep nodes fs.val fl ∧ e = .unit fl := by
  cases h <;> simp_all

theorem PremFun_Unit {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {fs : alloc.vec.Vec ir.program.Factor}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Unit fs), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Unit fs)) : e = e' := by
  obtain ⟨fl, hfl, rfl⟩ := PremInv_Unit h hn
  obtain ⟨fl', hfl', rfl⟩ := PremInv_Unit h' hn
  rw [PremFactorsRep_fun ih fs.val (fun f hf => hlt _ (by simp [nodeParts]; exact ⟨f, hf, rfl⟩)) hfl hfl']

theorem PremInv_Choose {nodes : List ir.program.Node} {i : Nat} {e : Expr} {d : Usize} {bs : alloc.vec.Vec ir.program.Branch} {t : ir.syntax.Ty}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (ir.program.Node.Choose d bs t)) :
    ∃ x bl ty, ExprRep nodes d.val x ∧ BranchesRep nodes bs.val bl ∧ TyRep t ty ∧ e = .choose x bl ty := by
  cases h <;> simp_all

theorem PremFun_Choose {nodes : List ir.program.Node} {i : Nat} {e e' : Expr} {d : Usize} {bs : alloc.vec.Vec ir.program.Branch} {t : ir.syntax.Ty}
    (ih : PremIH nodes i) (hlt : ∀ j ∈ nodeParts (ir.program.Node.Choose d bs t), j < i)
    (h : ExprRep nodes i e) (h' : ExprRep nodes i e') (hn : nodes[i]? = some (ir.program.Node.Choose d bs t)) : e = e' := by
  obtain ⟨x, bl, ty, hx, hbl, ht, rfl⟩ := PremInv_Choose h hn
  obtain ⟨x', bl', ty', hx', hbl', ht', rfl⟩ := PremInv_Choose h' hn
  rw [ih _ (hlt d.val (by simp [nodeParts])) x x' hx hx',
    PremBranchesRep_fun ih bs.val (fun b hb => ⟨hlt _ (by simp [nodeParts]; exact Or.inr ⟨b, hb, Or.inl rfl⟩),
      hlt _ (by simp [nodeParts]; exact Or.inr ⟨b, hb, Or.inr rfl⟩)⟩) hbl hbl', Lemma.Link.TMFun.tyRep_fun ht ht']


theorem PremRep_functional {nodes : List ir.program.Node}
    (hwf : ∀ i n, nodes[i]? = some n → ∀ j ∈ nodeParts n, j < i) :
    ∀ i e e', ExprRep nodes i e → ExprRep nodes i e' → e = e' := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro e e' h h'
  have ih' : PremIH nodes i := fun j hj e e' => ih j hj e e'
  obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node h
  have hlt := hwf i n hn
  cases n with
  | Boolean _ => exact PremFun_Boolean h h' hn
  | Number _ => exact PremFun_Number h h' hn
  | Text _ => exact PremFun_Text h h' hn
  | Given u o =>
    cases o with
    | none => exact PremFun_GivenNone h h' hn
    | some k => exact PremFun_GivenSome ih' hlt h h' hn
  | SelfInstance => exact PremFun_SelfInstance h h' hn
  | Name _ => exact PremFun_Name h h' hn
  | Binder _ => exact PremFun_Binder h h' hn
  | Project _ _ _ _ => exact PremFun_Project ih' hlt h h' hn
  | Apply _ _ _ => exact PremFun_Apply ih' hlt h h' hn
  | Unit _ => exact PremFun_Unit ih' hlt h h' hn
  | Prim _ _ => exact PremFun_Prim ih' hlt h h' hn
  | Range _ _ => exact PremFun_Range ih' hlt h h' hn
  | Member _ _ => exact PremFun_Member ih' hlt h h' hn
  | Append _ _ => exact PremFun_Append ih' hlt h h' hn
  | Map _ _ => exact PremFun_Map ih' hlt h h' hn
  | Filter _ _ => exact PremFun_Filter ih' hlt h h' hn
  | Find _ _ => exact PremFun_Find ih' hlt h h' hn
  | Any _ _ => exact PremFun_Any ih' hlt h h' hn
  | All _ _ => exact PremFun_All ih' hlt h h' hn
  | Product _ _ => exact PremFun_Product ih' hlt h h' hn
  | Top _ _ => exact PremFun_Top ih' hlt h h' hn
  | Lower _ => exact PremFun_Lower ih' hlt h h' hn
  | IsVeto _ => exact PremFun_IsVeto ih' hlt h h' hn
  | Upper _ => exact PremFun_Upper ih' hlt h h' hn
  | And _ => exact PremFun_And ih' hlt h h' hn
  | Or _ => exact PremFun_Or ih' hlt h h' hn
  | Choose _ _ _ => exact PremFun_Choose ih' hlt h h' hn
  | Violate _ _ _ => exact PremFun_Violate ih' hlt h h' hn
  | List _ _ => exact PremFun_List ih' hlt h h' hn
  | «Sort» _ _ _ => exact PremFun_Sort ih' hlt h h' hn
  | Sum _ _ _ => exact PremFun_Sum ih' hlt h h' hn
  | First _ => exact PremFun_First ih' hlt h h' hn
  | Last _ => exact PremFun_Last ih' hlt h h' hn
  | Unique _ => exact PremFun_Unique ih' hlt h h' hn
  | Index _ => exact PremFun_Index ih' hlt h h' hn
  | Lookup _ _ => exact PremFun_Lookup ih' hlt h h' hn
  | SizeOf _ _ => exact PremFun_SizeOf h h' hn
end Lemma.Link
