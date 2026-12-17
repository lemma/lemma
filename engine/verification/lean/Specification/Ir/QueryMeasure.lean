module
public import Specification.Ir.Soundness

/-! What the world of a query (`QueryWorld.lean`) is measured by, of a program and of values alone:
how deep thunks nest (`Thunk.DepthLE`); the
occurrences of an expression with the operators around it (`OccR`), which tie a place to its
frame; and the types of values in the world (`ValTyW`, `ThunkTyW`, `InstTyW`, `FrameTyW`), which
type the frames of the places that the world orders. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Depth of nesting -/

mutual

/-- A thunk nests at most `n` deep: a value as its value does, an expression one deeper than its
frame. -/
inductive Thunk.DepthLE : Nat → Thunk → Prop where
  | ready {n : Nat} {v : Value} (h : Value.DepthLE n v) : Thunk.DepthLE n (.ready v)
  | pending {n : Nat} {e : Expr} {Φ : Frame} (h : Frame.DepthLE n Φ) :
      Thunk.DepthLE (n + 1) (.pending e Φ)

/-- A value nests at most `n` deep: every thunk and instance in it does. -/
inductive Value.DepthLE : Nat → Value → Prop where
  | bool {n : Nat} {b : Bool} : Value.DepthLE n (.bool b)
  | num {n : Nat} {q : ℚ} : Value.DepthLE n (.num q)
  | amt {n : Nat} {q : ℚ} {m : Meas} : Value.DepthLE n (.amt q m)
  | radical {n : Nat} {x : Radical} {d : Dimension} : Value.DepthLE n (.radical x d)
  | text {n : Nat} {s : List Nat} : Value.DepthLE n (.text s)
  | range {n : Nat} {a b : Value} (ha : Value.DepthLE n a) (hb : Value.DepthLE n b) :
      Value.DepthLE n (.range a b)
  | list {n : Nat} {ts : List Thunk} (h : ∀ t ∈ ts, Thunk.DepthLE n t) :
      Value.DepthLE n (.list ts)
  | inst {n : Nat} {i : Instance} (h : Instance.DepthLE n i) : Value.DepthLE n (.inst i)
  | keyed {n : Nat} {rows : List (Instance × List Value)}
      (hi : ∀ r ∈ rows, Instance.DepthLE n r.1) (hv : ∀ r ∈ rows, ∀ x ∈ r.2, Value.DepthLE n x) :
      Value.DepthLE n (.keyed rows)

/-- An instance nests at most `n` deep: its arguments do. -/
inductive Instance.DepthLE : Nat → Instance → Prop where
  | mk {n d : Nat} {p : Key} {args : List (Nat × Thunk)} (h : ∀ a ∈ args, Thunk.DepthLE n a.2) :
      Instance.DepthLE n (.mk d p args)

/-- A frame nests at most `n` deep: its instance and the thunks of its binders at a known position
do. A binder at the position `0` is bound to the unknown element of its list (`MayRead'.body`), a
thunk of the list in a frame outside: it is not counted, so that the frame of a body at the unknown
element nests no deeper than the frame of the body at an element of the list. -/
inductive Frame.DepthLE : Nat → Frame → Prop where
  | mk {n : Nat} {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
      (hi : Instance.DepthLE n i) (hb : ∀ b ∈ bs, b.1.2 ≠ 0 → Thunk.DepthLE n b.1.1) :
      Frame.DepthLE n (.mk i bs ow)

end

/-- An outcome nests at most `n` deep: a violation always, a value as it does. -/
def Outcome.DepthLE (n : Nat) : Outcome → Prop
  | .val v => Value.DepthLE n v
  | .violation .. => True

/-! ## Occurrences tied to their operators -/

/-- `Occ` with what the ranking needs of the way down to the expression: the rank and the layer of
the operand of each list operator around it, the nearest first (`Ranked`), the operators themselves,
and the member whose expression it is in (none for a size). A place holds an occurrence of this kind
only when the operators are the ones its frame binds (`Frame.operators`) and the member is the owner
of its frame (`Frame.owner`), so that the rank of a place is that of the expression where it is. -/
inductive OccR (P : Program) (A : Annotations) :
    Nat → Scope → List Nat → List (Nat × Nat) → List Expr → Option Nat → Expr → Ann → Prop where
  | member {d : Nat} {D : Definition} {m : MemberDecl} (hD : P.definitions[d]? = some D)
      (hm : m ∈ D.members) :
      OccR P A d ⟨d, []⟩ [] [] [] (some m.label) m.expr (A.member d m.label)
  | size {d : Nat} {D : Definition} {t : Table} {r : UnitRow} (hD : P.definitions[d]? = some D)
      (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
      OccR P A d ⟨d, []⟩ [] [] [] none r.size (A.size d t.measure r.name)
  | sizeOf {d : Nat} {D : Definition} {t : Table} {r : UnitRow} (hD : P.definitions[d]? = some D)
      (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
      OccR P A d ⟨d, []⟩ [] [] [] none (.sizeOf t.measure r.name) (.node 0 0 0 0 [])
  | part {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e p : Expr} {a pa : Ann}
      (ho : OccR P A d Γ ns ops oe ow e a) (hp : (p, pa) ∈ e.parts.zip a.parts)
      (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) : OccR P A d Γ ns ops oe ow p pa
  | operand {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e l b : Expr} {a al ab : Ann}
      (ho : OccR P A d Γ ns ops oe ow e a) (hb : e.bodyOp? = some (l, b))
      (hp : a.parts = [al, ab]) : OccR P A d Γ ns ops oe ow l al
  | body {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {e l b : Expr} {a al ab : Ann} {E : Elem}
      (ho : OccR P A d Γ ns ops oe ow e a) (hb : e.bodyOp? = some (l, b))
      (hp : a.parts = [al, ab]) (hT : Typed P Γ l (.list E)) {T₀ : Ty}
      (hty : Typed P (Γ.push (.elem E)) b T₀)
      (hrb : Ranked P A (Γ.push (.elem E)) ((al.rank, al.layer) :: ops) b ab) :
      OccR P A d (Γ.push (.elem E)) (0 :: ns) ((al.rank, al.layer) :: ops) (e :: oe) ow b ab
  | fallback {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
      {ow : Option Nat} {l : Nat} {fb : Option Expr} {a pa : Ann} {f : Expr}
      (ho : OccR P A d Γ ns ops oe ow (.given l fb) a) (hp : (f, pa) ∈ fb.toList.zip a.parts) :
      OccR P A d Γ ns ops oe ow f pa

/-! ## Types in the world

As `ValTy`, `ThunkTy`, `InstTy` and `FrameTy` (`Soundness.lean`), with three differences that the
world needs: a row may be at the position `0` (the row that a request may yet give); a binder at the
position `0` is bound to its list (the unknown element); and the parts of a key of a table are not
typed, as a key place may have any rigid value. A value that a place has out of nothing is rigid and
of no type. -/

/-- The row of the instance of `Φ` at any position, the position `0` included: an instance of its
definition at the path of a member whose type is a list of its rows. -/
def RowOfW (P : Program) (Φ : Frame) (i : Instance) : Prop :=
  ∃ (D : Definition) (m : MemberDecl) (j : Nat),
    P.definitions[Φ.instance.definition]? = some D ∧ m ∈ D.members ∧
    m.ty = .list (.row Φ.instance.definition) ∧
    i = .mk Φ.instance.definition (Φ.instance.path ++ [.label m.label, .position j]) []

mutual

/-- A value has the type `T` in the frame `Φ` in the world, within the length `n`: a scalar of its
element type; a list of at most `n` thunks of its element type, of length `0`; a table of at most
`n` distinct rows of well-typed instances of its definitions, each with as many key values as the
table has key parts; an instance of one of its definitions; or a row of the frame (`RowOfW`). -/
inductive ValTyW (P : Program) (A : Annotations) : Frame → Value → Ty → Nat → Prop where
  | scalar {Φ : Frame} {v : Value} {E : Elem} {n : Nat} (h : v.OfElem E) :
      ValTyW P A Φ v (.elem E) n
  | list {Φ : Frame} {ts : List Thunk} {E : Elem} {n : Nat} (hl : ts.length ≤ n)
      (h : ∀ t ∈ ts, ThunkTyW P A Φ t (.elem E) 0) : ValTyW P A Φ (.list ts) (.list E) n
  | keyed {Φ : Frame} {rows : List (Instance × List Value)} {S : Finset Nat} {ps : List KeyPart}
      {n : Nat} (hl : rows.length ≤ n) (hd : Distinct rows)
      (hi : ∀ r ∈ rows, InstTyW P A r.1) (hs : ∀ r ∈ rows, r.1.definition ∈ S)
      (hk : ∀ r ∈ rows, r.2.length = ps.length) :
      ValTyW P A Φ (.keyed rows) (.keyed S ps) n
  | keyedList {Φ : Frame} {rows : List (Instance × List Value)} {S : Finset Nat} {n : Nat}
      (hl : rows.length ≤ n) (hi : ∀ r ∈ rows, InstTyW P A r.1)
      (hs : ∀ r ∈ rows, r.1.definition ∈ S) : ValTyW P A Φ (.keyed rows) (.list (.inst S)) n
  | inst {Φ : Frame} {i : Instance} {S : Finset Nat} {n : Nat} (hi : InstTyW P A i)
      (hs : i.definition ∈ S) : ValTyW P A Φ (.inst i) (.elem (.inst S)) n
  | row {Φ : Frame} {i : Instance} {D n : Nat} (hi : InstTyW P A i) (hd : i.definition = D)
      (hr : RowOfW P Φ i) : ValTyW P A Φ (.inst i) (.elem (.row D)) n

/-- A thunk has the type `T` in the frame `Φ` in the world, within the length `n`: a ready value of
that type, or an expression that is an occurrence in the scope of its well-typed frame, of a type
that becomes `T` in `Φ` (`Transports`), within `n` when it is a sequence. -/
inductive ThunkTyW (P : Program) (A : Annotations) : Frame → Thunk → Ty → Nat → Prop where
  | ready {Φ : Frame} {v : Value} {T : Ty} {n : Nat} (h : ValTyW P A Φ v T n) :
      ThunkTyW P A Φ (.ready v) T n
  | pending {Φ Φ' : Frame} {Γ' : Scope} {ns : List Nat} {d : Nat} {a : Ann} {e : Expr}
      {T' T : Ty} {n : Nat} (hf : FrameTyW P A Φ' Γ' ns) (ho : Occ P A d Γ' ns e a)
      (ht : Typed P Γ' e T') (hl : T'.IsSeq → a.length ≤ n) (htr : Transports Φ' Φ T' T) :
      ThunkTyW P A Φ (.pending e Φ') T n

/-- An instance is well typed in the world: every argument binds a member with a `given`, and has
the type of the member in the frame of the member, within the length of its evidence. -/
inductive InstTyW (P : Program) (A : Annotations) : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)}
      (hb : ∀ a ∈ args, ∃ (D : Definition) (m : MemberDecl),
        P.definitions[d]? = some D ∧ D.member a.1 = some m ∧ m.expr.IsGiven)
      (hs : ∀ a ∈ args, ∀ (D : Definition) (m : MemberDecl), P.definitions[d]? = some D →
        D.member a.1 = some m → ThunkTyW P A ((Instance.mk d p args).frame a.1) a.2 m.ty
          (A.member d a.1).length) :
      InstTyW P A (.mk d p args)

/-- A frame is well typed in the world for a scope and the lengths of its binders: its instance is
well typed and of the definition of the scope, it has a binder for every type of the scope, a binder
at a position of `1` or more is bound to a thunk of its type within its length, and a binder at the
position `0` is bound to a list of the type of its elements, within `longest` (every length of a
plan is, `TooLarge`). -/
inductive FrameTyW (P : Program) (A : Annotations) : Frame → Scope → List Nat → Prop where
  | mk {Φ : Frame} {Γ : Scope} {ns : List Nat}
      (hw : ∀ T ∈ Γ.binders, T.WF P Γ.definition) (hi : InstTyW P A Φ.instance)
      (hd : Φ.instance.definition = Γ.definition) (hl : Φ.bound.length = Γ.binders.length)
      (hn : ns.length = Γ.binders.length)
      (hb : ∀ p ∈ Φ.bound.zip (Γ.binders.zip ns), p.1.1.2 ≠ 0 →
        ThunkTyW P A Φ p.1.1.1 p.2.1 p.2.2)
      (hz : ∀ p ∈ Φ.bound.zip (Γ.binders.zip ns), p.1.1.2 = 0 → ∀ E, p.2.1 = .elem E →
        ThunkTyW P A Φ p.1.1.1 (.list E) longest) :
      FrameTyW P A Φ Γ ns

end

end Lemma.Ir
