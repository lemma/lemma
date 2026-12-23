module
public import Specification.Ir.QueryWorld

/-! Owner-scoped arguments on supplied recursive rows. -/

@[expose] public section

namespace Lemma.Ir.RecursiveRows

/-- Bindings at a list declaration, indexed by definition and member. -/
abbrev Bindings := Nat → Nat → List (Nat × Expr)

/-- The target is a given of the row definition. Arguments are checked
in the declaring scope, including the scope of every nested operator. -/
def Admitted (P : Program) (A : Annotations) (B : Bindings) : Prop :=
  ∀ d l, B d l ≠ [] → ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧
    m.ty = .list (.row d) ∧ m.expr.IsGiven ∧ ((B d l).map Prod.fst).Nodup ∧
    ∀ a ∈ B d l, a.1 ∉ D.key ∧ ∃ t, D.member a.1 = some t ∧ t.expr.IsGiven ∧
      (∀ r, t.ty ≠ .list (.row r)) ∧ P.Resolves ⟨d, []⟩ a.2 ∧ Typed P ⟨d, []⟩ a.2 t.ty ∧
      ∀ Γ f name args, P.InScope ⟨d, []⟩ a.2 Γ (.apply f name args) →
        ∃ b ann, (Expr.apply f name args, b, ann) ∈ D.occs A d

/-- Positions in the IR start at one. Only the owner frame is captured. -/
def child (B : Bindings) (i : Instance) (l j : Nat) : Instance :=
  .mk i.definition (i.path ++ [.label l, .position j])
    ((B i.definition l).map fun a => (a.1, Thunk.pending a.2 (i.frame l)))

def children (B : Bindings) (i : Instance) (l n : Nat) : List Thunk :=
  (List.range n).map fun k => .ready (.inst (child B i l (k + 1)))

/-- A witness for an actual supplied edge, independent of any arithmetic
performed on data held at the nodes. -/
def Supplied (c : Ctx) (B : Bindings) (j i : Instance) : Prop :=
  ∃ l n, c.req (i.path ++ [.label l]) = some (.rows n) ∧
    Thunk.ready (.inst j) ∈ children B i l n

/-- Each component of the dependency graph has a static rank. Within a
component, recursive reads either inherit inputs or aggregate children.
An ordinary read within the same instance must decrease the local layer. -/
structure Site where
  instanceOf : Instance
  component : Nat
  layer : Nat

inductive Reads (c : Ctx) (B : Bindings) (inherits : Nat → Bool) : Site → Site → Prop where
  | lower {a b : Site} (h : a.component < b.component) : Reads c B inherits a b
  | localRead {i r a b} (h : a < b) : Reads c B inherits ⟨i,r,a⟩ ⟨i,r,b⟩
  | owner {i j r a b} (h : inherits r = true) (row : Supplied c B j i) :
      Reads c B inherits ⟨i,r,a⟩ ⟨j,r,b⟩
  | total {i j r a b} (h : inherits r = false) (row : Supplied c B j i) :
      Reads c B inherits ⟨j,r,a⟩ ⟨i,r,b⟩

end Lemma.Ir.RecursiveRows
