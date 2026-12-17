module
public import Proofs.AnswerFinal

/-! Theorem 2, the answer exists: what progress needs of the order `Lower`.

`step_exists` (`Proofs/Progress.lean`) proves that the rule of a framed place has a step from a memo
of typed outcomes, for any order `Lower` that has the facts of `ReadsLowerSpec`: one field for each
kind of place that a rule reads. A field says that the place a rule reads is lower than the place
that reads it. Each field is given the typing of the place that reads (`At`), the outcomes in the
memo that the read depends on, and their types, so that the order can use the ranking, the types and
the sites. The memo holds outcomes only at places below the place that reads (`MemoOk`), so a place
that has an outcome in it is lower. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A place `⟨Φ, e⟩` with its typing: the frame is well typed for a scope, the expression occurs in the
scope of its definition with its evidence, and it has a type there. -/
def At (c : Ctx) (A : Annotations) (Φ : Frame) (e : Expr) (d : Nat) (Γ : Scope) (ns : List Nat)
    (a : Ann) (T : Ty) : Prop :=
  FrameTyFor .structural c.prog A Φ Γ ns ∧ Occ c.prog A d Γ ns e a ∧ Typed c.prog Γ e T

/-- What a memo is when a place reads from it: it has outcomes only at places below that place, and
every outcome is of a framed place and typed. -/
def MemoOk (c : Ctx) (A : Annotations) (Lower : Place → Place → Prop) (π : Place) (M : Memo) :
    Prop :=
  (∀ π', ¬ Lower π' π → M π' = none) ∧ ∀ π' o, M π' = some o → FramedGFor .structural c A π' ∧ OkO c A π' o

/-- A value that the place `⟨Φ, l⟩`, an operand of an expression in the scope `Γ`, has in the memo, has
every type that the operand has, with its length. -/
def ValOk (c : Ctx) (A : Annotations) (Φ : Frame) (d : Nat) (Γ : Scope) (ns : List Nat) (l : Expr)
    (v : Value) : Prop :=
  ∀ (al : Ann) (T : Ty), Occ c.prog A d Γ ns l al → Typed c.prog Γ l T →
    ValTyFor .structural c.prog A Φ v T al.length

/-- A path that a supplied value names: it is in one of the amounts that the value holds. -/
def ReqVal.NamesKey (rv : ReqVal) (q : Key) : Prop :=
  ∃ (n : ℚ) (fs : List (Key × Nat × Nat × Int)), rv.HasAmount n fs ∧ q ∈ fs.map (·.1)

/-- A unit that a supplied value names, in the instance at a path. -/
def ReqVal.NamesUnit (rv : ReqVal) (q : Key) (m u : Nat) : Prop :=
  ∃ (n : ℚ) (fs : List (Key × Nat × Nat × Int)) (k : Int), rv.HasAmount n fs ∧ (q, m, u, k) ∈ fs

/-- The facts about the order `Lower` that progress needs: the places that a rule reads are lower than
the place that reads them. -/
structure ReadsLowerSpec (c : Ctx) (A : Annotations) (Lower : Place → Place → Prop)
    (Fr : Place → Prop) (Inv : Memo → Place → Prop) : Prop where
  /-- A part of an expression with no body that is no `given`, read in the same frame: the operands of
  a primitive, a range, `member`, `and`, `or`, a `choose` (its conditions, branches and default), a
  `violate`, an `append`, `top`, `first`, `last`, `unique`, `index`, a `lookup`, a unit (its
  instances) and a projection (its operand). -/
  part : ∀ (Φ : Frame) (e p : Expr) (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann) (T : Ty)
    (M : Memo), Inv M ⟨Φ, e⟩ → (∀ π' o, M π' = some o → Inv M π') →
       At c A Φ e d Γ ns a T → e.bodyOp? = none → ¬ e.IsGiven → (∀ f n args, e ≠ .apply f n args) →
    p ∈ e.parts → Lower ⟨Φ, p⟩ ⟨Φ, e⟩ ∧ Fr ⟨Φ, p⟩
  /-- The list operand of an operator with a body: `map`, `filter`, `sort`, `find`, `any`, `all`,
  `sum`, `product`. -/
  operand : ∀ (Φ : Frame) (e l b : Expr) (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann) (T : Ty)
    (M : Memo), Inv M ⟨Φ, e⟩ → (∀ π' o, M π' = some o → Inv M π') →
       At c A Φ e d Γ ns a T → e.bodyOp? = some (l, b) → Lower ⟨Φ, l⟩ ⟨Φ, e⟩ ∧ Fr ⟨Φ, l⟩
  /-- The fallback of a `given`. -/
  fallback : ∀ (Φ : Frame) (l : Nat) (f : Expr) (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann)
    (T : Ty) (M : Memo), Inv M ⟨Φ, .given l (some f)⟩ → (∀ π' o, M π' = some o → Inv M π') → At c A Φ (.given l (some f)) d Γ ns a T →
    Φ.instance.argument l = none → c.req (Φ.instance.path ++ [.label l]) = none →
    Lower ⟨Φ, f⟩ ⟨Φ, .given l (some f)⟩ ∧ Fr ⟨Φ, f⟩
  /-- A member of the instance of the frame: the place of its expression. -/
  name : ∀ (Φ : Frame) (l : Nat) (D : Definition) (m : MemberDecl) (d : Nat) (Γ : Scope)
    (ns : List Nat) (a : Ann) (T : Ty) (M : Memo), Inv M ⟨Φ, .name l⟩ → (∀ π' o, M π' = some o → Inv M π') → At c A Φ (.name l) d Γ ns a T →
    c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    Lower ⟨Φ.instance.frame l, m.expr⟩ ⟨Φ, .name l⟩ ∧ Fr ⟨Φ.instance.frame l, m.expr⟩
  /-- A member of the instance that the operand of a projection has: its operand has the instance `j`
  as its value in the memo, and every type that the operand has. -/
  project : ∀ (Φ : Frame) (e : Expr) (l : Nat) (ds : Finset Nat) (ty : Ty) (d : Nat) (Γ : Scope)
    (ns : List Nat) (a : Ann) (T : Ty) (M : Memo), Inv M ⟨Φ, .project e l ds ty⟩ → (∀ π' o, M π' = some o → Inv M π') → ∀ (j : Instance) (D : Definition) (m : MemberDecl),
    At c A Φ (.project e l ds ty) d Γ ns a T → MemoOk c A Lower ⟨Φ, .project e l ds ty⟩ M →
    M ⟨Φ, e⟩ = some (.val (.inst j)) → InstTyFor .structural c.prog A j → ValOk c A Φ d Γ ns e (.inst j) →
    c.prog.definitions[j.definition]? = some D → D.member l = some m →
    Lower ⟨j.frame l, m.expr⟩ ⟨Φ, .project e l ds ty⟩ ∧ Fr ⟨j.frame l, m.expr⟩
  /-- The place of the thunk that a binder is bound to, when it is an expression. -/
  binder : ∀ (Φ : Frame) (k : Nat) (e' : Expr) (Φ' : Frame) (d : Nat) (Γ : Scope) (ns : List Nat)
    (a : Ann) (T Tb : Ty) (nb : Nat) (M : Memo), Inv M ⟨Φ, .binder k⟩ → (∀ π' o, M π' = some o → Inv M π') → At c A Φ (.binder k) d Γ ns a T →
    Φ.binders[k]? = some (.pending e' Φ') → Γ.binders[k]? = some Tb → ns[k]? = some nb →
    ThunkTyFor .structural c.prog A Φ (.pending e' Φ') Tb nb → Lower ⟨Φ', e'⟩ ⟨Φ, .binder k⟩ ∧ Fr ⟨Φ', e'⟩
  /-- The place of the argument that binds a member, when it is an expression. -/
  argument : ∀ (Φ : Frame) (l : Nat) (fb : Option Expr) (e' : Expr) (Φ' : Frame) (D : Definition)
    (m : MemberDecl) (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann) (T : Ty) (M : Memo), Inv M ⟨Φ, .given l fb⟩ → (∀ π' o, M π' = some o → Inv M π') →
       At c A Φ (.given l fb) d Γ ns a T → Φ.instance.argument l = some (.pending e' Φ') →
    c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    ThunkTyFor .structural c.prog A (Φ.instance.frame l) (.pending e' Φ') m.ty
      (A.member Φ.instance.definition l).length →
    Lower ⟨Φ', e'⟩ ⟨Φ, .given l fb⟩ ∧ Fr ⟨Φ', e'⟩
  /-- The place of an element of the list that `first`, `last`, `unique`, `index` or `find` reads, when
  the element is an expression. -/
  element : ∀ (Φ : Frame) (e l : Expr) (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann) (T : Ty)
    (M : Memo), Inv M ⟨Φ, e⟩ → (∀ π' o, M π' = some o → Inv M π') → ∀ (v : Value) (ts : List Thunk) (e' : Expr) (Φ' : Frame),
    At c A Φ e d Γ ns a T →
    (e = .first l ∨ e = .last l ∨ e = .unique l ∨ e = .index l ∨ ∃ cond, e = .find l cond) →
    MemoOk c A Lower ⟨Φ, e⟩ M → M ⟨Φ, l⟩ = some (.val v) → ValOk c A Φ d Γ ns l v →
    v.asList? = some ts → .pending e' Φ' ∈ ts → Lower ⟨Φ', e'⟩ ⟨Φ, e⟩ ∧ Fr ⟨Φ', e'⟩
  /-- The place of the body of an operator at an element: the element at the position `j + 1` of the
  list that the operand has in the memo, in the frame that the operator extends. -/
  body : ∀ (Φ : Frame) (e l b : Expr) (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann) (T : Ty)
    (M : Memo), Inv M ⟨Φ, e⟩ → (∀ π' o, M π' = some o → Inv M π') → ∀ (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat),
    At c A Φ e d Γ ns a T → e.bodyOp? = some (l, b) → MemoOk c A Lower ⟨Φ, e⟩ M →
    M ⟨Φ, l⟩ = some (.val v) → ValOk c A Φ d Γ ns l v → v.asList? = some ts → ts[j]? = some t →
    Lower ⟨Φ.extend e t (j + 1), b⟩ ⟨Φ, e⟩ ∧ Fr ⟨Φ.extend e t (j + 1), b⟩
  /-- The place of a member of the key of an element of the list that `unique` or `index` reads: the
  element is the instance `j`, forced from a thunk of the list. -/
  keyPlace : ∀ (Φ : Frame) (e l : Expr) (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann) (T : Ty)
    (M : Memo), Inv M ⟨Φ, e⟩ → (∀ π' o, M π' = some o → Inv M π') → ∀ (v : Value) (ts : List Thunk) (t : Thunk) (rt : List Place) (j : Instance)
    (ps : List Place) (p : Place),
    At c A Φ e d Γ ns a T → (e = .unique l ∨ e = .index l) → MemoOk c A Lower ⟨Φ, e⟩ M →
    M ⟨Φ, l⟩ = some (.val v) → ValOk c A Φ d Γ ns l v → v.asList? = some ts → t ∈ ts →
    Forces M t rt (.val (.inst j)) → InstTyFor .structural c.prog A j → keyPlaces c.prog j = some ps → p ∈ ps →
    Lower p ⟨Φ, e⟩ ∧ Fr p
  /-- The place of the size of a unit in an instance that a factor of a unit has as its value. -/
  unitSize : ∀ (Φ : Frame) (fs : List (Expr × Nat × Nat × Int)) (f : Expr × Nat × Nat × Int)
    (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann) (T : Ty) (M : Memo), Inv M ⟨Φ, .unit fs⟩ → (∀ π' o, M π' = some o → Inv M π') → ∀ (j : Instance),
    At c A Φ (.unit fs) d Γ ns a T → MemoOk c A Lower ⟨Φ, .unit fs⟩ M → f ∈ fs →
    M ⟨Φ, f.1⟩ = some (.val (.inst j)) → ValOk c A Φ d Γ ns f.1 (.inst j) → InstTyFor .structural c.prog A j →
    (∃ (D : Definition) (e : Expr), c.prog.definitions[j.definition]? = some D ∧
      D.size f.2.1 f.2.2.1 = some e) →
    Lower ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩ ⟨Φ, .unit fs⟩ ∧ Fr ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩
  /-- The place of the row of a size in the table of the definition of an instance. -/
  sizeRow : ∀ (j : Instance) (m u : Nat) (D : Definition) (e : Expr) (M : Memo), Inv M ⟨j.sizeFrame, .sizeOf m u⟩ → (∀ π' o, M π' = some o → Inv M π') → InstTyFor .structural c.prog A j →
    c.prog.definitions[j.definition]? = some D → D.size m u = some e →
    Lower ⟨j.sizeFrame, e⟩ ⟨j.sizeFrame, .sizeOf m u⟩ ∧ Fr ⟨j.sizeFrame, e⟩
  /-- The place of an application that the walk to an instance at a path that a supplied value names
  reads: the instance `i` at a path `p` of the walk (a path of which `p` followed by the application
  is a prefix of the path named). -/
  suppliedApp : ∀ (Φ : Frame) (l : Nat) (fb : Option Expr) (rv : ReqVal) (d : Nat) (Γ : Scope)
    (ns : List Nat) (a : Ann) (T : Ty) (M : Memo), Inv M ⟨Φ, .given l fb⟩ → (∀ π' o, M π' = some o → Inv M π') → ∀ (q p : Key) (i : Instance) (rs : List Place)
    (n : Nat) (l' : Option Nat) (f : Nat) (args : List (Nat × Expr)),
    At c A Φ (.given l fb) d Γ ns a T → MemoOk c A Lower ⟨Φ, .given l fb⟩ M →
    Φ.instance.argument l = none → c.req (Φ.instance.path ++ [.label l]) = some rv →
    rv.NamesKey q → (p ++ [.application n]) <+: q → InstanceAt c M p i rs → InstTyFor .structural c.prog A i →
    c.evidence.application i.definition n = some (l', .apply f n args) →
    Lower ⟨i.frameOf l', .apply f n args⟩ ⟨Φ, .given l fb⟩ ∧ Fr ⟨i.frameOf l', .apply f n args⟩
  /-- The place of the member of a row member that the walk reads: the member `l'` of the instance `i`
  at a path `p` of the walk (a path of which `p`, the label and a position is a prefix of the path
  named), when the request gives the member or the member is a `given` with no fallback. -/
  suppliedRow : ∀ (Φ : Frame) (l : Nat) (fb : Option Expr) (rv : ReqVal) (d : Nat) (Γ : Scope)
    (ns : List Nat) (a : Ann) (T : Ty) (M : Memo), Inv M ⟨Φ, .given l fb⟩ → (∀ π' o, M π' = some o → Inv M π') → ∀ (q p : Key) (i : Instance) (rs : List Place)
    (l' j : Nat) (D : Definition) (m : MemberDecl),
    At c A Φ (.given l fb) d Γ ns a T → MemoOk c A Lower ⟨Φ, .given l fb⟩ M →
    Φ.instance.argument l = none → c.req (Φ.instance.path ++ [.label l]) = some rv →
    rv.NamesKey q → (p ++ [.label l', .position j]) <+: q → InstanceAt c M p i rs →
    InstTyFor .structural c.prog A i → c.prog.definitions[i.definition]? = some D → D.member l' = some m →
    ((∃ k, c.req (p ++ [.label l']) = some (.rows k)) ∨
      (c.req (p ++ [.label l']) = none ∧ m.expr = .given l' none)) →
    i.argument l' = none →
    Lower ⟨i.frame l', m.expr⟩ ⟨Φ, .given l fb⟩ ∧ Fr ⟨i.frame l', m.expr⟩
  /-- The place of the size of a unit that a supplied value names, in the instance at the path it names:
  the unit ranks lower than the member (`Shape`). -/
  suppliedSize : ∀ (Φ : Frame) (l : Nat) (fb : Option Expr) (rv : ReqVal) (d : Nat) (Γ : Scope)
    (ns : List Nat) (a : Ann) (T : Ty) (M : Memo), Inv M ⟨Φ, .given l fb⟩ → (∀ π' o, M π' = some o → Inv M π') → ∀ (q : Key) (j : Instance) (rs : List Place)
    (m u dd : Nat) (e : Expr),
    At c A Φ (.given l fb) d Γ ns a T → MemoOk c A Lower ⟨Φ, .given l fb⟩ M →
    Φ.instance.argument l = none → c.req (Φ.instance.path ++ [.label l]) = some rv →
    rv.NamesUnit q m u → InstanceAt c M q j rs → InstTyFor .structural c.prog A j → c.evidence.site q = some dd →
    (c.prog.definitions[dd]?).bind (·.size m u) = some e →
    c.evidence.unit dd m u < c.evidence.member Φ.instance.definition l → j.definition = dd →
    Lower ⟨j.sizeFrame, .sizeOf m u⟩ ⟨Φ, .given l fb⟩ ∧ Fr ⟨j.sizeFrame, .sizeOf m u⟩

end Lemma.Ir
