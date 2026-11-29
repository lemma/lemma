module
public import Proofs.TypeSound.Defs

/-! The statements of the lemmas of the proof of type soundness. Each is a proposition; its proof is
in a file of its own. Nothing here is proven. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## What the local lemmas assume -/

/-- Every place that the memo `Mi` has an outcome for has a typed outcome, when its frame is typed
and its expression is typed in its scope (7.13). -/
def SoundIn (c : Ctx) (A : Annotations) (Mi : Memo) : Prop :=
  ∀ π o, Mi π = some o → ∀ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat) (T : Ty),
    FrameTy c.prog A π.frame Γ ns → Occ c.prog A d Γ ns π.expr a → Typed c.prog Γ π.expr T →
    OutcomeTy c.prog A π.frame T a.length o

/-- The memo gives the place of a literal number that number. Every answer does, because every entry
obeys the rule for numbers. -/
def LitMemo (Mi : Memo) : Prop :=
  ∀ (Φ : Frame) (q : ℚ) (o : Outcome), Mi ⟨Φ, .number q⟩ = some o → o = .val (.num q)

/-- The hypotheses of a local lemma: the plan and the request, a frame well typed for a scope, the
soundness of the memo of the earlier entries `Mi`, and that it gives the places of literals their
literals. -/
structure LocalHyp (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (Φ : Frame)
    (Γ : Scope) (ns : List Nat) : Prop where
  setup : Setup c A L
  frame : FrameTy c.prog A Φ Γ ns
  sound : SoundIn c A Mi
  lit : LitMemo Mi

/-! ## The lemmas about types, values and frames -/

/-- A value of a type has every larger type. -/
def ValTySub : Prop :=
  (∀ (P : Program) (A : Annotations) (Φ : Frame) (v : Value) (T T' : Ty) (n : Nat),
    ValTy P A Φ v T n → Ty.Sub T T' → ValTy P A Φ v T' n) ∧
  (∀ (P : Program) (A : Annotations) (Φ : Frame) (t : Thunk) (T T' : Ty) (n : Nat),
    ThunkTy P A Φ t T n → Ty.Sub T T' → ThunkTy P A Φ t T' n)

/-- A value within a length is within every larger length. -/
def ValTyMono : Prop :=
  (∀ (P : Program) (A : Annotations) (Φ : Frame) (v : Value) (T : Ty) (n n' : Nat),
    ValTy P A Φ v T n → n ≤ n' → ValTy P A Φ v T n') ∧
  (∀ (P : Program) (A : Annotations) (Φ : Frame) (t : Thunk) (T : Ty) (n n' : Nat),
    ThunkTy P A Φ t T n → n ≤ n' → ThunkTy P A Φ t T n')

/-- The type of a value, and of a thunk, at a frame depends on the instance of the frame only, and
only when the type is a row type. -/
def ValTyFrame : Prop :=
  (∀ (P : Program) (A : Annotations) (Φ Φ' : Frame) (v : Value) (T : Ty) (n : Nat),
    (Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D)) →
      ValTy P A Φ v T n → ValTy P A Φ' v T n) ∧
  (∀ (P : Program) (A : Annotations) (Φ Φ' : Frame) (t : Thunk) (T : Ty) (n : Nat),
    (Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D)) →
      ThunkTy P A Φ t T n → ThunkTy P A Φ' t T n)

/-- A well-typed instance is the instance frame, for any member and for a size, of a well-typed frame, for the scope of its
definition with no binders. -/
def FrameOfInstance : Prop :=
  ∀ (P : Program) (A : Annotations) (i : Instance),
    InstTy P A i → (∀ l, FrameTy P A (i.frame l) ⟨i.definition, []⟩ []) ∧
      FrameTy P A i.sizeFrame ⟨i.definition, []⟩ []

/-- A frame extended by a thunk of a type is well typed for the scope extended by that type, with the
length of the thunk. -/
def FrameExtend : Prop :=
  ∀ (P : Program) (A : Annotations) (Φ : Frame) (Γ : Scope) (ns : List Nat) (op : Expr) (t : Thunk)
    (T : Ty) (n j : Nat),
    FrameTy P A Φ Γ ns → ThunkTy P A Φ t T n → T.WF P Γ.definition →
    FrameTy P A (Φ.extend op t j) (Γ.push T) (n :: ns)

/-- A typed expression has a well-formed type, in a scope whose binders are well formed. -/
def TypedWF : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Γ : Scope) (e : Expr) (T : Ty),
    Setup c A L → (∀ T' ∈ Γ.binders, T'.WF c.prog Γ.definition) → Typed c.prog Γ e T →
    T.WF c.prog Γ.definition

/-- The scope of an occurrence is the scope of its definition. -/
def OccDefinition : Prop :=
  ∀ (P : Program) (A : Annotations) (d : Nat) (Γ : Scope) (ns : List Nat) (e : Expr) (a : Ann),
    Occ P A d Γ ns e a → Γ.definition = d

/-- An occurrence has the evidence of the lengths that the plan checked, with the lengths of its
binders. -/
def OccLong : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (d : Nat) (Γ : Scope) (ns : List Nat) (e : Expr)
    (a : Ann), Setup c A L → Occ c.prog A d Γ ns e a →
    ∃ (F : Nat) (b : Bool), Long c.prog A L.rows d F b ns e a

/-- A `given` occurs as the whole expression of a member, in the scope of its definition with no
binders, and its annotation is that of the member. -/
def OccGivenRoot : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (d : Nat) (Γ : Scope) (ns : List Nat) (l : Nat)
    (fb : Option Expr) (a : Ann),
    Setup c A L → Occ c.prog A d Γ ns (.given l fb) a →
    Γ = ⟨d, []⟩ ∧ ns = [] ∧ a = A.member d l ∧ ∃ (D : Definition) (m : MemberDecl),
      c.prog.definitions[d]? = some D ∧ m ∈ D.members ∧ m.expr = .given l fb ∧ m.label = l

/-- The occurrences of a definition that no list operator's body holds
are in the scope of the definition with no binders. -/
def OccOfOccs : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (d : Nat) (D : Definition)
    (o : Expr × Nat × Bool × Ann), Setup c A L → c.prog.definitions[d]? = some D →
    o ∈ D.occs A d 0 → o.2.2.1 = false → Occ c.prog A d ⟨d, []⟩ [] o.1 o.2.2.2

/-! ## The lemmas about reading -/

/-- Every occurrence that is no place of a size is typed in its scope. -/
def OccTyped : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (d : Nat) (Γ : Scope) (ns : List Nat) (e : Expr)
    (a : Ann), Setup c A L → Occ c.prog A d Γ ns e a → ¬ e.IsSizeOf → ∃ T, Typed c.prog Γ e T

/-- Forcing a thunk of a type gives an outcome of that type. -/
def ForcesTyped : Prop :=
  ∀ (c : Ctx) (A : Annotations) (Mi : Memo) (Φ : Frame) (t : Thunk) (T : Ty) (n : Nat)
    (rs : List Place) (o : Outcome),
    SoundIn c A Mi → Forces Mi t rs o → ThunkTy c.prog A Φ t T n → OutcomeTy c.prog A Φ T n o

/-- An instance that the places of earlier entries find is well typed. -/
def InstanceAtTyped : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (p : Key) (i : Instance)
    (rs : List Place),
    Setup c A L → SoundIn c A Mi → InstanceAt c Mi p i rs → InstTy c.prog A i

/-- A supplied value that the plan accepts is read to an outcome of the type of its member. -/
def ReadsSupTyped : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (Φ : Frame) (l : Nat) (T : Ty)
    (rv : ReqVal) (rs : List Place) (o : Outcome) (n : Nat),
    Setup c A L → SoundIn c A Mi → ReadsSup c Mi Φ Φ.instance l T T rv rs o →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some m ∧ m.ty = T ∧ m.expr.IsGiven) →
    c.req (Φ.instance.path ++ [.label l]) = some rv → (T.IsSeq → T.Suppliable → L.rows ≤ n) →
    OutcomeTy c.prog A Φ T n o

/-! ## The local lemmas -/

/-- The outcome of a place is typed by the principal typing of its expression, for the forms of
expression in the family. -/
def SoundFam (Fam : Expr → Prop) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (Φ : Frame) (Γ : Scope) (ns : List Nat)
    (d : Nat) (e : Expr) (a : Ann) (T : Ty) (rs : List Place) (o : Outcome),
    Fam e → LocalHyp c A L Mi Φ Γ ns → Occ c.prog A d Γ ns e a → TypedP c.prog Γ e T →
    Step c Mi ⟨Φ, e⟩ rs o → OutcomeTy c.prog A Φ T a.length o

def Fam.leaf : Expr → Prop
  | .boolean _ => True
  | .number _ => True
  | .text _ => True
  | .self => True
  | .violate .. => True
  | .list .. => True
  | _ => False

def Fam.read : Expr → Prop
  | .member _ => True
  | .binder _ => True
  | .project .. => True
  | _ => False

def Fam.apply : Expr → Prop
  | .apply .. => True
  | _ => False

def Fam.given : Expr → Prop
  | .given .. => True
  | _ => False

def Fam.unit : Expr → Prop
  | .unit _ => True
  | _ => False

def Fam.prim : Expr → Prop
  | .prim .. => True
  | .range .. => True
  | .lower _ => True
  | .upper _ => True
  | .within .. => True
  | _ => False

def Fam.logic : Expr → Prop
  | .and _ => True
  | .or _ => True
  | .choose .. => True
  | .append .. => True
  | _ => False

def Fam.iter : Expr → Prop
  | .map .. => True
  | .filter .. => True
  | .sort .. => True
  | _ => False

def Fam.seek : Expr → Prop
  | .find .. => True
  | .any .. => True
  | .all .. => True
  | .first _ => True
  | .last _ => True
  | .top .. => True
  | _ => False

def Fam.fold : Expr → Prop
  | .sum .. => True
  | .product .. => True
  | _ => False

def Fam.keyed : Expr → Prop
  | .unique _ => True
  | .index _ => True
  | .lookup .. => True
  | _ => False

end Lemma.Ir
