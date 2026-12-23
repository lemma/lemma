module
public import Specification.Ir.Query

@[expose] public section

namespace Lemma.Ir

/-- A structural fragment with one independent scalar input at the
root. Every use shares its label and supplied value. A derivation
records whether the input is read and the value produced at the
chosen assignment. Each strict operation needs its own successful
primitive equation, including in the arms of nested choices. -/
inductive ScalarTree (c : Ctx) (D : Definition) (l : Nat) (m : MemberDecl)
    (givenValue : ReqVal) : Expr → Bool → Value → Prop where
  | number (q : ℚ) : ScalarTree c D l m givenValue (.number q) false (.num q)
  | boolean {b} (ty : m.ty = .elem .boolean) (assigned : givenValue = .bool b) :
      ScalarTree c D l m givenValue (.name l) true (.bool b)
  | numeric {q} (ty : m.ty = .elem .number) (assigned : givenValue = .num q) (fits : Fits q) :
      ScalarTree c D l m givenValue (.name l) true (.num q)
  | reference {j n uses v} (member : D.member j = some n)
      (tree : ScalarTree c D l m givenValue n.expr uses v) :
      ScalarTree c D l m givenValue (.name j) uses v
  | choice {b d body ty useD useBody x y}
      (guard : m.ty = .elem .boolean) (assigned : givenValue = .bool b)
      (left : ScalarTree c D l m givenValue d useD x)
      (right : ScalarTree c D l m givenValue body useBody y) :
      ScalarTree c D l m givenValue (.choose d [(.name l,body)] ty) true
        (if b then y else x)
  | binary {op : Op} {a b useA useB x y v}
      (left : ScalarTree c D l m givenValue a useA x)
      (right : ScalarTree c D l m givenValue b useB y)
      (total : op.apply c.δ [x,y] = some (.ok v)) :
      ScalarTree c D l m givenValue (.prim op [a,b]) (useA || useB) v

end Lemma.Ir
