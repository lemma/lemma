module
public import Specification.Ir.Soundness

/-! What the world of a query (`QueryWorld.lean`) is measured by, of a program and of values alone:
the occurrences of an expression with the operators around it (`OccR`), which tie a place to its
frame; and the types of values in the world (`ValTyW`, `ThunkTyW`, `InstTyW`, `FrameTyW`), which
type the frames of the places that the world orders. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Occurrences tied to their operators -/

/-- `Occ` with what the ranking needs of the way down to the expression: the rank and the layer of
the operand of each list operator around it, the nearest first (`Ranked`), the operators themselves,
and the member whose expression it is in (none for a size). A place holds an occurrence of this kind
only when the operators are the ones its frame binds (`Frame.operators`) and the member is the owner
of its frame (`Frame.owner`), so that the rank of a place is that of the expression where it is. -/
inductive OccR (P : Program) (A : Annotations) :
    Nat → Scope → List (Nat × Nat) → List Expr → Option Nat → Expr → Ann → Prop where
  | member {d : Nat} {D : Definition} {m : MemberDecl} (hD : P.definitions[d]? = some D)
      (hm : m ∈ D.members) :
      OccR P A d ⟨d, []⟩ [] [] (some m.label) m.expr (A.member d m.label)
  | size {d : Nat} {D : Definition} {t : Table} {r : UnitRow} (hD : P.definitions[d]? = some D)
      (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
      OccR P A d ⟨d, []⟩ [] [] none r.size (A.size d t.measure r.name)
  | sizeOf {d : Nat} {D : Definition} {t : Table} {r : UnitRow} (hD : P.definitions[d]? = some D)
      (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
      OccR P A d ⟨d, []⟩ [] [] none (.sizeOf t.measure r.name) (.node 0 0 [])
  | part {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e p : Expr} {a pa : Ann}
      (ho : OccR P A d Γ ops oe ow e a) (hp : (p, pa) ∈ e.parts.zip a.parts)
      (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) : OccR P A d Γ ops oe ow p pa
  | operand {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e l b : Expr} {a al ab : Ann}
      (ho : OccR P A d Γ ops oe ow e a) (hb : e.bodyOp? = some (l, b))
      (hp : a.parts = [al, ab]) : OccR P A d Γ ops oe ow l al
  | body {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e l b : Expr} {a al ab : Ann} {E : Elem}
      (ho : OccR P A d Γ ops oe ow e a) (hb : e.bodyOp? = some (l, b))
      (hp : a.parts = [al, ab]) (hT : Typed P Γ l (.list E)) {T₀ : Ty}
      (hty : Typed P (Γ.push (.elem E)) b T₀)
      (hrb : Ranked P A (Γ.push (.elem E)) ((al.rank, al.layer) :: ops) b ab) :
      OccR P A d (Γ.push (.elem E)) ((al.rank, al.layer) :: ops) (e :: oe) ow b ab
  | fallback {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {l : Nat} {fb : Option Expr} {a pa : Ann} {f : Expr}
      (ho : OccR P A d Γ ops oe ow (.given l fb) a) (hp : (f, pa) ∈ fb.toList.zip a.parts) :
      OccR P A d Γ ops oe ow f pa

/-! ## Types in the world

As `ValTy`, `ThunkTy`, `InstTy` and `FrameTy` (`Soundness.lean`), with three differences that the
world needs: a row may be at the position `0` (the row that a request may yet give); a binder at the
position `0` is bound to its list (the unknown element); and the parts of a key of a table are not
typed, as a key place may have any rigid value. A value that a place has out of nothing is rigid and
of no type. -/

/-- The row of the instance of `Φ` at any position, the position `0` included: an instance of its
definition at the path of a member whose type is a list of its rows; or the instance of its
definition that stands for the rows that a request may yet give (`rowPath`). -/
def RowOfW (P : Program) (Φ : Frame) (i : Instance) : Prop :=
  (∃ (D : Definition) (m : MemberDecl) (j : Nat),
    P.definitions[Φ.instance.definition]? = some D ∧ m ∈ D.members ∧
    m.ty = .list (.row Φ.instance.definition) ∧
    i = .mk Φ.instance.definition (Φ.instance.path ++ [.label m.label, .position j]) []) ∨
  i = .mk Φ.instance.definition [.position 0] []

mutual

/-- A value has the type `T` in the frame `Φ` in the world: a scalar of its element type; a list of
thunks of its element type; a table of distinct rows of well-typed instances of its definitions,
each with as many key values as the table has key parts; an instance of one of its definitions; or a
row of the frame (`RowOfW`). -/
inductive ValTyW (P : Program) (A : Annotations) : Frame → Value → Ty → Prop where
  | scalar {Φ : Frame} {v : Value} {E : Elem} (h : v.OfElem E) : ValTyW P A Φ v (.elem E)
  | list {Φ : Frame} {ts : List Thunk} {E : Elem}
      (h : ∀ t ∈ ts, ThunkTyW P A Φ t (.elem E)) : ValTyW P A Φ (.list ts) (.list E)
  | keyed {Φ : Frame} {rows : List (Instance × List Value)} {S : Finset Nat} {ps : List KeyPart}
      (hd : Distinct rows)
      (hi : ∀ r ∈ rows, InstTyW P A r.1) (hs : ∀ r ∈ rows, r.1.definition ∈ S)
      (hk : ∀ r ∈ rows, r.2.length = ps.length) :
      ValTyW P A Φ (.keyed rows) (.keyed S ps)
  | keyedList {Φ : Frame} {rows : List (Instance × List Value)} {S : Finset Nat}
      (hi : ∀ r ∈ rows, InstTyW P A r.1)
      (hs : ∀ r ∈ rows, r.1.definition ∈ S) : ValTyW P A Φ (.keyed rows) (.list (.inst S))
  | inst {Φ : Frame} {i : Instance} {S : Finset Nat} (hi : InstTyW P A i)
      (hs : i.definition ∈ S) : ValTyW P A Φ (.inst i) (.elem (.inst S))
  | row {Φ : Frame} {i : Instance} {D : Nat} (hi : InstTyW P A i) (hd : i.definition = D)
      (hr : RowOfW P Φ i) : ValTyW P A Φ (.inst i) (.elem (.row D))

/-- A thunk has the type `T` in the frame `Φ` in the world: a ready value of that type, or an
expression that is an occurrence in the scope of its well-typed frame, of a type that becomes `T`
in `Φ` (`Transports`). -/
inductive ThunkTyW (P : Program) (A : Annotations) : Frame → Thunk → Ty → Prop where
  | ready {Φ : Frame} {v : Value} {T : Ty} (h : ValTyW P A Φ v T) :
      ThunkTyW P A Φ (.ready v) T
  | pending {Φ Φ' : Frame} {Γ' : Scope} {d : Nat} {a : Ann} {e : Expr}
      {T' T : Ty} (hf : FrameTyW P A Φ' Γ') (ho : Occ P A d Γ' e a)
      (ht : Typed P Γ' e T') (htr : Transports Φ' Φ T' T) :
      ThunkTyW P A Φ (.pending e Φ') T

/-- An instance is well typed in the world: every argument binds a member with a `given`, and has
the type of the member in the frame of the member. -/
inductive InstTyW (P : Program) (A : Annotations) : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)}
      (hb : ∀ a ∈ args, ∃ (D : Definition) (m : MemberDecl),
        P.definitions[d]? = some D ∧ D.member a.1 = some m ∧ m.expr.IsGiven)
      (hs : ∀ a ∈ args, ∀ (D : Definition) (m : MemberDecl), P.definitions[d]? = some D →
        D.member a.1 = some m → ThunkTyW P A ((Instance.mk d p args).frame a.1) a.2 m.ty) :
      InstTyW P A (.mk d p args)

/-- A frame is well typed in the world for a scope: its instance is well typed and of the definition
of the scope, it has a binder for every type of the scope, a binder at a position of `1` or more is
bound to a thunk of its type, and a binder at the position `0` is bound to a list of the type of its
elements. -/
inductive FrameTyW (P : Program) (A : Annotations) : Frame → Scope → Prop where
  | mk {Φ : Frame} {Γ : Scope}
      (hw : ∀ T ∈ Γ.binders, T.WF P Γ.definition) (hi : InstTyW P A Φ.instance)
      (hd : Φ.instance.definition = Γ.definition) (hl : Φ.bound.length = Γ.binders.length)
      (hb : ∀ p ∈ Φ.bound.zip Γ.binders, p.1.1.2 ≠ 0 → ThunkTyW P A Φ p.1.1.1 p.2)
      (hz : ∀ p ∈ Φ.bound.zip Γ.binders, p.1.1.2 = 0 → ∀ E, p.2 = .elem E →
        ThunkTyW P A Φ p.1.1.1 (.list E)) :
      FrameTyW P A Φ Γ

end

end Lemma.Ir
