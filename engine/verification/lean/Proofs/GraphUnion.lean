module
public import Proofs.QueryClosureGraph

/-! Union of key graphs with cycles. Each component keeps its own start
node so returning to it cannot switch components. -/

@[expose] public section

namespace Lemma.Ir.KeyGraph

open Closure

def copyEdges (f : Nat → Nat) (g : KeyGraph) : List (Nat × SegPat × Nat) :=
  g.edges.map (fun e => (f e.1,e.2.1,f e.2.2)) ++
    (g.edges.filter (fun e => e.1 == 0)).map (fun e => (0,e.2.1,f e.2.2))

def leftNode (i : Nat) := 2*i+1
def rightNode (i : Nat) := 2*i+2

def union (a b : KeyGraph) : KeyGraph where
  nodes := 2 * max a.nodes b.nodes + 1
  edges := copyEdges leftNode a ++ copyEdges rightNode b
  ends := (if 0 ∈ a.ends ∨ 0 ∈ b.ends then [0] else []) ++ a.ends.map leftNode ++ b.ends.map rightNode

private theorem edge_copy (g : KeyGraph) (f : Nat → Nat) (n : Nat) (p : SegPat) (y : Nat) :
    (n,p,y) ∈ copyEdges f g ↔
      ∃ i j, (i,p,j) ∈ g.edges ∧ (n = f i ∨ (n = 0 ∧ i = 0)) ∧ y = f j := by
  simp only [copyEdges,List.mem_append,List.mem_map,Prod.exists,Prod.mk.injEq,List.mem_filter,
    beq_iff_eq]
  grind

private theorem union_edges (a b : KeyGraph) (n : Nat) (p : SegPat) (y : Nat) :
    (n,p,y) ∈ (a.union b).edges ↔
      (∃ i j, (i,p,j) ∈ a.edges ∧ (n = leftNode i ∨ (n = 0 ∧ i = 0)) ∧ y = leftNode j) ∨
      (∃ i j, (i,p,j) ∈ b.edges ∧ (n = rightNode i ∨ (n = 0 ∧ i = 0)) ∧ y = rightNode j) :=
  List.mem_append.trans (or_congr (edge_copy ..) (edge_copy ..))

private theorem end_cases (a b : KeyGraph) (n : Nat) :
    n ∈ (a.union b).ends ↔
      (n = 0 ∧ (0 ∈ a.ends ∨ 0 ∈ b.ends)) ∨
      (∃ i ∈ a.ends, n = leftNode i) ∨ (∃ i ∈ b.ends, n = rightNode i) := by
  simp only [union,List.mem_append,List.mem_map]
  split <;> simp_all [eq_comm,or_assoc]

private theorem at_copy (a b : KeyGraph) (k : Key) (n : Nat) :
    ((a.union b).From (leftNode n) k ↔ a.From n k) ∧
    ((a.union b).From (rightNode n) k ↔ b.From n k) := by
  induction k generalizing n with
  | nil =>
    simp only [from_iff _ _ [],end_cases,leftNode,rightNode]
    grind
  | cons s k ih =>
    constructor
    · constructor
      · intro h
        cases h with
        | @edge _ y p _ _ he hs hk =>
          rcases (union_edges ..).mp he with ⟨i,j,hij,eq,rfl⟩ | ⟨i,j,hij,eq,rfl⟩
          · have : n = i := by unfold leftNode at eq; omega
            subst i
            exact .edge hij hs ((ih j).1.mp hk)
          · unfold leftNode rightNode at eq; omega
      · intro h
        cases h with
        | edge he hs hk => exact .edge ((union_edges ..).mpr (.inl ⟨_,_,he,.inl rfl,rfl⟩)) hs ((ih _).1.mpr hk)
    · constructor
      · intro h
        cases h with
        | @edge _ y p _ _ he hs hk =>
          rcases (union_edges ..).mp he with ⟨i,j,hij,eq,rfl⟩ | ⟨i,j,hij,eq,rfl⟩
          · unfold leftNode rightNode at eq; omega
          · have : n = i := by unfold rightNode at eq; omega
            subst i
            exact .edge hij hs ((ih j).2.mp hk)
      · intro h
        cases h with
        | edge he hs hk => exact .edge ((union_edges ..).mpr (.inr ⟨_,_,he,.inl rfl,rfl⟩)) hs ((ih _).2.mpr hk)

theorem union_spells (a b : KeyGraph) (k : Key) :
    (a.union b).Spells k ↔ a.Spells k ∨ b.Spells k := by
  unfold Spells
  constructor
  · intro h
    cases h with
    | stop h =>
      rcases (end_cases ..).mp h with ⟨_,ha | hb⟩ | ⟨i,_,eq⟩ | ⟨i,_,eq⟩
      · exact .inl (.stop ha)
      · exact .inr (.stop hb)
      · unfold leftNode at eq; omega
      · unfold rightNode at eq; omega
    | edge he hs hk =>
      rcases (union_edges ..).mp he with ⟨i,j,hij,eq,rfl⟩ | ⟨i,j,hij,eq,rfl⟩
      · have : i = 0 := by unfold leftNode at eq; omega
        subst i
        exact .inl (.edge hij hs ((at_copy ..).1.mp hk))
      · have : i = 0 := by unfold rightNode at eq; omega
        subst i
        exact .inr (.edge hij hs ((at_copy ..).2.mp hk))
  · rintro (ha | hb)
    · cases ha with
      | stop h => exact .stop ((end_cases ..).mpr (.inl ⟨rfl,.inl h⟩))
      | edge he hs hk => exact .edge ((union_edges ..).mpr (.inl ⟨_,_,he,.inr ⟨rfl,rfl⟩,rfl⟩)) hs ((at_copy ..).1.mpr hk)
    · cases hb with
      | stop h => exact .stop ((end_cases ..).mpr (.inl ⟨rfl,.inr h⟩))
      | edge he hs hk => exact .edge ((union_edges ..).mpr (.inr ⟨_,_,he,.inr ⟨rfl,rfl⟩,rfl⟩)) hs ((at_copy ..).2.mpr hk)

end Lemma.Ir.KeyGraph
