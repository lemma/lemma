module
public import Proofs.StructuralSetup
public import Proofs.TypeSound.Defs

/-! The statements of the lemmas of the proof of type soundness. Each is a proposition; its proof is
in a file of its own. Nothing here is proven. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## What the local lemmas assume -/

/-- Every place that the memo `Mi` has an outcome for has a typed outcome, when its frame is typed
and its expression is typed in its scope. -/
def SoundInFor (mode : LengthMode) (c : Ctx) (A : Annotations) (Mi : Memo) : Prop :=
  ∀ π o, Mi π = some o → ∀ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat) (T : Ty),
    FrameTyFor mode c.prog A π.frame Γ ns → Occ c.prog A d Γ ns π.expr a → Typed c.prog Γ π.expr T →
    OutcomeTyFor mode c.prog A π.frame T a.length o

abbrev SoundIn := SoundInFor .bounded

/-- The memo gives the place of a literal number that number. Every answer does, because every entry
obeys the rule for numbers. -/
def LitMemo (Mi : Memo) : Prop :=
  ∀ (Φ : Frame) (q : ℚ) (o : Outcome), Mi ⟨Φ, .number q⟩ = some o → o = .val (.num q)

theorem LengthMode.trans {mode : LengthMode} {i j k : Nat}
    (h : mode.fits i j) (h' : mode.fits j k) : mode.fits i k := by
  cases mode with
  | bounded => exact Nat.le_trans h h'
  | structural => trivial

theorem LengthMode.of_le {mode : LengthMode} {i j : Nat} (h : i ≤ j) : mode.fits i j := by
  cases mode with
  | bounded => exact h
  | structural => trivial

theorem LengthMode.add {mode : LengthMode} {i j k l : Nat}
    (h : mode.fits i j) (h' : mode.fits k l) : mode.fits (i + k) (j + l) := by
  cases mode with
  | bounded => exact Nat.add_le_add h h'
  | structural => trivial

abbrev LengthMode.check : LengthMode → Ctx → Annotations → Limits → Prop
  | .bounded => Setup
  | .structural => fun c A _ => StructuralSetup c A

theorem LengthMode.structure_of_check {mode : LengthMode} {c : Ctx} {A : Annotations} {L : Limits}
    (h : mode.check c A L) : StructuralSetup c A := by
  cases mode with
  | bounded => exact Setup.structural h
  | structural => exact h

theorem LengthMode.of_bound {mode : LengthMode} {c : Ctx} {A : Annotations} {L : Limits}
    {n m : Nat} (h : mode.check c A L) (bound : Setup c A L → n ≤ m) : mode.fits n m := by
  cases mode with
  | bounded => exact bound h
  | structural => trivial

/-- The hypotheses of a local lemma: the plan and the request, a frame well typed for a scope, the
soundness of the memo of the earlier entries `Mi`, and that it gives the places of literals their
literals. -/
structure LocalHypFor (mode : LengthMode) (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (Φ : Frame)
    (Γ : Scope) (ns : List Nat) : Prop where
  setup : mode.check c A L
  frame : FrameTyFor mode c.prog A Φ Γ ns
  sound : SoundInFor mode c A Mi
  lit : LitMemo Mi

abbrev LocalHyp := LocalHypFor .bounded

/-! ## The lemmas about types, values and frames -/

/-- A value of a type has every larger type. -/
def ValTySub (mode : LengthMode := .bounded) : Prop :=
  (∀ (P : Program) (A : Annotations) (Φ : Frame) (v : Value) (T T' : Ty) (n : Nat),
    ValTyFor mode P A Φ v T n → Ty.Sub T T' → ValTyFor mode P A Φ v T' n) ∧
  (∀ (P : Program) (A : Annotations) (Φ : Frame) (t : Thunk) (T T' : Ty) (n : Nat),
    ThunkTyFor mode P A Φ t T n → Ty.Sub T T' → ThunkTyFor mode P A Φ t T' n)

/-- A value within a length is within every larger length. -/
def ValTyMono (mode : LengthMode := .bounded) : Prop :=
  (∀ (P : Program) (A : Annotations) (Φ : Frame) (v : Value) (T : Ty) (n n' : Nat),
    ValTyFor mode P A Φ v T n → mode.fits n n' → ValTyFor mode P A Φ v T n') ∧
  (∀ (P : Program) (A : Annotations) (Φ : Frame) (t : Thunk) (T : Ty) (n n' : Nat),
    ThunkTyFor mode P A Φ t T n → mode.fits n n' → ThunkTyFor mode P A Φ t T n')

/-- The type of a value, and of a thunk, at a frame depends on the instance of the frame only, and
only when the type is a row type. -/
def ValTyFrame (mode : LengthMode := .bounded) : Prop :=
  (∀ (P : Program) (A : Annotations) (Φ Φ' : Frame) (v : Value) (T : Ty) (n : Nat),
    (Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D)) →
      ValTyFor mode P A Φ v T n → ValTyFor mode P A Φ' v T n) ∧
  (∀ (P : Program) (A : Annotations) (Φ Φ' : Frame) (t : Thunk) (T : Ty) (n : Nat),
    (Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D)) →
      ThunkTyFor mode P A Φ t T n → ThunkTyFor mode P A Φ' t T n)

/-- A well-typed instance is the instance frame, for any member and for a size, of a well-typed frame, for the scope of its
definition with no binders. -/
def FrameOfInstance (mode : LengthMode := .bounded) : Prop :=
  ∀ (P : Program) (A : Annotations) (i : Instance),
    InstTyFor mode P A i → (∀ l, FrameTyFor mode P A (i.frame l) ⟨i.definition, []⟩ []) ∧
      FrameTyFor mode P A i.sizeFrame ⟨i.definition, []⟩ []

/-- A frame extended by a thunk of a type is well typed for the scope extended by that type, with the
length of the thunk. -/
def FrameExtend (mode : LengthMode := .bounded) : Prop :=
  ∀ (P : Program) (A : Annotations) (Φ : Frame) (Γ : Scope) (ns : List Nat) (op : Expr) (t : Thunk)
    (T : Ty) (n j : Nat),
    FrameTyFor mode P A Φ Γ ns → ThunkTyFor mode P A Φ t T n → T.WF P Γ.definition →
    FrameTyFor mode P A (Φ.extend op t j) (Γ.push T) (n :: ns)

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
def ForcesTyped (mode : LengthMode := .bounded) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (Mi : Memo) (Φ : Frame) (t : Thunk) (T : Ty) (n : Nat)
    (rs : List Place) (o : Outcome),
    SoundInFor mode c A Mi → Forces Mi t rs o → ThunkTyFor mode c.prog A Φ t T n → OutcomeTyFor mode c.prog A Φ T n o

/-- An instance that the places of earlier entries find is well typed. -/
def InstanceAtTyped (mode : LengthMode := .bounded) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (p : Key) (i : Instance)
    (rs : List Place),
    mode.check c A L → SoundInFor mode c A Mi → InstanceAt c Mi p i rs → InstTyFor mode c.prog A i

/-- A supplied value that the plan accepts is read to an outcome of the type of its member. -/
def ReadsSupTyped (mode : LengthMode := .bounded) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (Φ : Frame) (l : Nat) (T : Ty)
    (rv : ReqVal) (rs : List Place) (o : Outcome) (n : Nat),
    mode.check c A L → SoundInFor mode c A Mi → ReadsSup c Mi Φ Φ.instance l T T rv rs o →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some m ∧ m.ty = T ∧ m.expr.IsGiven) →
    c.req (Φ.instance.path ++ [.label l]) = some rv → (T.IsSeq → T.Suppliable → mode.fits L.rows n) →
    OutcomeTyFor mode c.prog A Φ T n o

/-! ## The local lemmas -/

/-- The outcome of a place is typed by the principal typing of its expression, for the forms of
expression in the family. -/
def SoundFamFor (mode : LengthMode) (Fam : Expr → Prop) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (Φ : Frame) (Γ : Scope) (ns : List Nat)
    (d : Nat) (e : Expr) (a : Ann) (T : Ty) (rs : List Place) (o : Outcome),
    Fam e → LocalHypFor mode c A L Mi Φ Γ ns → Occ c.prog A d Γ ns e a → TypedP c.prog Γ e T →
    Step c Mi ⟨Φ, e⟩ rs o → OutcomeTyFor mode c.prog A Φ T a.length o

abbrev SoundFam := SoundFamFor .bounded

def Fam.leaf : Expr → Prop
  | .boolean _ => True
  | .number _ => True
  | .text _ => True
  | .self => True
  | .violate .. => True
  | .list .. => True
  | _ => False

def Fam.read : Expr → Prop
  | .name _ => True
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
  | .member .. => True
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
