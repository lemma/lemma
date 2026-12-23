module
public import Specification.Ir.PathDemand

@[expose] public section

namespace Lemma.Ir

/-- A root Boolean input is shared by all occurrences of its name,
including names evaluated in the frames of other members. -/
structure RootGuard (c : Ctx) (D : Definition) (l : Nat) (m : MemberDecl) : Prop where
  definition : c.prog.definitions[c.prog.root]? = some D
  member : D.member l = some m
  input : m.expr = .given l none
  boolean : m.ty = .elem .boolean

/-- The shared condition occurs at a choice which every successful
evaluation must reach, possibly under strict operations and names. -/
inductive ForcesGuard (D : Definition) (l : Nat) : Expr → Prop where
  | choice {d body ty} : ForcesGuard D l (.choose d [(.name l,body)] ty)
  | strict {expr arg} (part : arg ∈ Expr.strictParts expr) (child : ForcesGuard D l arg) :
      ForcesGuard D l expr
  | reference {j n} (member : D.member j = some n) (child : ForcesGuard D l n.expr) :
      ForcesGuard D l (.name j)

/-- An independently realizable path for one assignment to a repeated
condition. Every input occurrence uses one common assignment. Only
selected arms need a derivation. Primitive success is checked at the
chosen values and precision, including both sides of strict operators. -/
inductive GuardedTree (c : Ctx) (D : Definition) (l : Nat) (b : Bool)
    (assign : Nat → ReqVal) : Expr → List Nat → Value → Prop where
  | literal (q : ℚ) : GuardedTree c D l b assign (.number q) [] (.num q)
  | numeric {j n q} (member : D.member j = some n) (input : n.expr = .given j none)
      (ty : n.ty = .elem .number) (assigned : assign j = .num q) (fits : Fits q) :
      GuardedTree c D l b assign (.name j) [j] (.num q)
  | boolean {j n x} (member : D.member j = some n) (input : n.expr = .given j none)
      (ty : n.ty = .elem .boolean) (assigned : assign j = .bool x) :
      GuardedTree c D l b assign (.name j) [j] (.bool x)
  | reference {j n uses v} (member : D.member j = some n)
      (child : GuardedTree c D l b assign n.expr uses v) :
      GuardedTree c D l b assign (.name j) uses v
  | choice {d body ty uses v}
      (selected : GuardedTree c D l b assign (if b then body else d) uses v) :
      GuardedTree c D l b assign (.choose d [(.name l,body)] ty) (l :: uses) v
  | binary {op : Op} {a d xs ys x y v}
      (left : GuardedTree c D l b assign a xs x)
      (right : GuardedTree c D l b assign d ys y)
      (total : op.apply c.δ [x,y] = some (.ok v)) :
      GuardedTree c D l b assign (.prim op [a,d]) (xs ++ ys) v

/-- A structural obstruction independent of which decision was made.
The last test has highest priority even if there are other branches. -/
inductive FailsStrictly (D : Definition) : Expr → Prop where
  | stated {goal args ty} : FailsStrictly D (.violate goal args ty)
  | strict {expr arg} (part : arg ∈ Expr.strictParts expr) (child : FailsStrictly D arg) :
      FailsStrictly D expr
  | reference {j n} (member : D.member j = some n) (child : FailsStrictly D n.expr) :
      FailsStrictly D (.name j)
  | test {d bs test body ty} (child : FailsStrictly D test) :
      FailsStrictly D (.choose d (bs ++ [(test,body)]) ty)

/-- On the fixed decision an impossible child can block an entire
strict expression, including a sibling with missing inputs. -/
inductive GuardedFailure (D : Definition) (l : Nat) (b : Bool) : Expr → Prop where
  | failed {expr} (failure : FailsStrictly D expr) : GuardedFailure D l b expr
  | strict {expr arg} (part : arg ∈ Expr.strictParts expr) (child : GuardedFailure D l b arg) :
      GuardedFailure D l b expr
  | reference {j n} (member : D.member j = some n) (child : GuardedFailure D l b n.expr) :
      GuardedFailure D l b (.name j)
  | choice {d body ty} (child : GuardedFailure D l b (if b then body else d)) :
      GuardedFailure D l b (.choose d [(.name l,body)] ty)

/-- A decision may have no success. A successful decision can read
the same input repeatedly, but needs it supplied only once. -/
inductive GuardedArm (c : Ctx) (D : Definition) (l : Nat) (b : Bool) (expr : Expr) :
    Option (List Nat) → Prop where
  | success {assign uses v} (assigned : assign l = ReqVal.bool b)
      (tree : GuardedTree c D l b assign expr uses v) : GuardedArm c D l b expr (some uses)
  | failure (tree : GuardedFailure D l b expr) : GuardedArm c D l b expr none

end Lemma.Ir
