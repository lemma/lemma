module
public import Proofs.Heap.NumericIndex
public import Proofs.Steps.SimpleSameHeap
public import Proofs.Heap.NumericGraph

/-! The exact operation store uses the full ordered key for every lookup. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.NumericStorage

theorem op_code (a : ir.syntax.Op) :
    ∃ k, ir.syntax.op_number a = ok k ∧ k.val ≤ 27 := by
  cases a <;> exact ⟨_,rfl,by decide⟩

theorem op_inj {a b : ir.syntax.Op} {x y : Usize}
    (ha : ir.syntax.op_number a = ok x) (hb : ir.syntax.op_number b = ok y)
    (eq : x.val = y.val) : a = b := by
  have h := s1_same_op a b
  unfold ir.syntax.same_op at h
  rw [ha,bind_ok,hb,bind_ok,spec_ok] at h
  exact h.mp (by simp [UScalar.eq_of_val_eq eq])

open HeapSpec eval.numeric

def Code (k : Key) : Node → Prop
  | .Leaf a => k = (0#usize,a,0#usize)
  | .Power a b => k = (1#usize,a,b)
  | .Unary op a => ∃ c, ir.syntax.op_number op = ok c ∧
      k.1.val = 2 + 2 * c.val ∧ k.2 = (a,0#usize)
  | .Binary op a b => ∃ c, ir.syntax.op_number op = ok c ∧
      k.1.val = 3 + 2 * c.val ∧ k.2 = (a,b)

theorem key_spec (a : Node) : a.key ⦃ k => Code k a ⦄ := by
  cases a with
  | Leaf | Power => simp [Node.key, Code]
  | Unary op child | Binary op child right =>
    obtain ⟨k,hk,hval⟩ := op_code op
    obtain ⟨m,hm,mv⟩ := spec_imp_exists
      (UScalar.mul_spec (x := 2#usize) (y := k) (by scalar_tac))
    simp only [Node.key,hk,bind_ok,hm,Code]
    step; scalar_tac

theorem key_inj (a b : Node) (k : Key) (ha : a.key = ok k) (hb : b.key = ok k) :
    a = b := by
  have x := key_spec a
  have y := key_spec b
  rw [ha,spec_ok] at x
  rw [hb,spec_ok] at y
  cases a <;> cases b <;> simp only [Code] at x y
  all_goals try subst k
  all_goals try obtain ⟨c,hc,ct,cs⟩ := x
  all_goals try obtain ⟨d,hd,dt,ds⟩ := y
  all_goals simp_all only [Prod.mk.injEq, Node.Unary.injEq,
    Node.Binary.injEq, UScalar.ofNatCore_val_eq]
  all_goals first | omega | (have := op_inj hc hd (by omega); grind)

abbrev Valid (g : Graph) := Indexed Node.key g.nodes.val g.index

theorem new_spec : Graph.new ⦃ g => Valid g ∧ g.nodes.val = [] ⦄ := by
  obtain ⟨t,ht,ix⟩ := spec_imp_exists (Indexed.empty Node.key)
  rw [Graph.new,ht,bind_ok,spec_ok]
  exact ⟨ix,rfl⟩

theorem read {g : Graph} {i : Usize} {a : Node} (atI : g.nodes.val[i.val]? = some a) :
    g.node i = ok a := by
  unfold Graph.node
  exact vec_index_ok atI

def Interned (g : Graph) (a : Node) (out : Usize × Graph) : Prop :=
  Valid out.2 ∧ ((out.2 = g ∧ g.nodes.val[out.1.val]? = some a) ∨
    (a ∉ g.nodes.val ∧ out.2.nodes.val = g.nodes.val ++ [a] ∧ out.1.val = g.nodes.val.length))

theorem intern (g : Graph) (a : Node) (ix : Valid g)
    (room : a ∉ g.nodes.val → g.nodes.val.length + 1 ≤ Usize.max) :
    g.intern a ⦃ r => Interned g a r ⦄ := by
  obtain ⟨k,hk,_⟩ := spec_imp_exists (key_spec a)
  obtain ⟨r,hr,found⟩ := spec_imp_exists (ix.lookup key_inj hk)
  rw [Graph.intern,hk,bind_ok,hr,bind_ok]
  cases r with
  | some id => rw [spec_ok]; exact ⟨ix,Or.inl ⟨rfl,found⟩⟩
  | none =>
    obtain ⟨absent,fresh⟩ := found
    have size := room absent
    have len : (alloc.vec.Vec.len g.nodes).val = g.nodes.val.length := by simp
    obtain ⟨⟨b,t⟩,ht,_,index⟩ := spec_imp_exists (ix.append hk len fresh size)
    obtain ⟨v,hv,items⟩ := spec_imp_exists (alloc.vec.Vec.push_spec g.nodes a (by omega))
    simp only [ht,bind_ok,hv]
    change ok (g.nodes.len, (⟨v,t⟩ : Graph)) ⦃ r => Interned g a r ⦄
    rw [spec_ok]
    exact ⟨show Indexed Node.key v.val t from items.symm ▸ index, Or.inr ⟨absent,items,len⟩⟩

end Lemma.Link.NumericStorage
