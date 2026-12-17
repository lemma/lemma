module
public import Proofs.RankSpec
public import Proofs.ProgressSpec

/-! The rank invariant of an answer (`Ranked`, theorem 2): what the places of an answer and
their outcomes satisfy so that the places a rule reads are lower (`Ctx.Lower`).

* `PlaceRk`: a place has a tied occurrence (`Ctx.Tied`), every tied occurrence has a frame typed in
  its scope, and its frame is good.
* `FrameClosed`/`FrameRk`: a frame is good when it belongs to a set of frames closed under: the
  thunks its binders are bound to are places with a tied occurrence below the operand of the operator
  that binds them; the thunks that its instance's arguments are have a tied occurrence of a rank
  below the member they bind; and the instance has what a request makes of it (`InstReq`).
* `ValRk`/`ThunkRk`: the thunks of a value are below the place that holds the value, and its
  instances are good.
* `RankV` and `RankO`: the outcome of a place has those, and is typed (`OkO`).
* `FramedR`: a place is framed (`FramedG`) and ranked (`PlaceRk`).
* The statements of the preservation lemmas, one for each family of expressions of the rules, are
  `RankFam`: a place that is framed and ranked, in a memo of framed and ranked places with outcomes
  that are typed and ranked, whose step reads only lower places, reads framed and ranked places and
  has an outcome that is ranked. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A place has a tied occurrence. -/
def TiedP (c : Ctx) (A : Annotations) (π : Place) : Prop := ∃ r l, c.Tied A π r l

/-- The frame of a place is typed in the scope of every tied occurrence of any expression in it: it
depends on the frame only, so a part read in the same frame is typed too. -/
def TiedTy (c : Ctx) (A : Annotations) (π : Place) : Prop :=
  ∀ (x : Expr) (d : Nat) (Γ : Scope) (ns : List Nat) (ops : List (Nat × Nat)) (a : Ann),
    d = π.frame.instance.definition →
    OccR c.prog A d Γ ns ops π.frame.operators π.frame.owner x a →
    FrameTyFor .structural c.prog A π.frame Γ ns

/-- What a request makes of an instance at its path: a row of a list is of a list the request has a
key for, and a member the request gives a key for is a `given` that no argument binds. -/
def InstReq (c : Ctx) (i : Instance) : Prop :=
  (∀ (q : Key) (l₀ k : Nat), i.path = q ++ [.label l₀, .position k] →
    c.req (q ++ [.label l₀]) ≠ none) ∧
  ∀ l' : Nat, c.req (i.path ++ [.label l']) ≠ none → i.argument l' = none ∧
    ∀ (D : Definition) (m : MemberDecl), c.prog.definitions[i.definition]? = some D →
      D.member l' = some m → ∃ fb', m.expr = .given l' fb'

/-- A place with a tied occurrence, typed in each, whose frame is in the set. -/
def PlaceRk (c : Ctx) (A : Annotations) (S : Frame → Prop) (π : Place) : Prop :=
  TiedP c A π ∧ TiedTy c A π ∧ S π.frame

mutual

/-- The thunks of a value are below the place `κ` that holds it, and its instances are good, in the
set `S` of good frames (an instance is good when its frame of no binders, `Instance.sizeFrame`, is). -/
inductive ValRk (c : Ctx) (A : Annotations) (S : Frame → Prop) : Place → Value → Prop where
  | bool {κ : Place} {b : Bool} : ValRk c A S κ (.bool b)
  | num {κ : Place} {q : ℚ} : ValRk c A S κ (.num q)
  | amt {κ : Place} {q : ℚ} {m : Meas} : ValRk c A S κ (.amt q m)
  | radical {κ : Place} {x : Radical} {d : Dimension} : ValRk c A S κ (.radical x d)
  | text {κ : Place} {s : List Nat} : ValRk c A S κ (.text s)
  | range {κ : Place} {lo hi : Value} (h1 : ValRk c A S κ lo) (h2 : ValRk c A S κ hi) :
      ValRk c A S κ (.range lo hi)
  | list {κ : Place} {ts : List Thunk} (h : ∀ t ∈ ts, ThunkRk c A S κ t) :
      ValRk c A S κ (.list ts)
  | inst {κ : Place} {i : Instance} (h : S i.sizeFrame) (hr : InstReq c i) :
      ValRk c A S κ (.inst i)
  | keyed {κ : Place} {rows : List (Instance × List Value)}
      (h1 : ∀ r ∈ rows, S r.1.sizeFrame) (h2 : ∀ r ∈ rows, InstReq c r.1)
      (h3 : ∀ r ∈ rows, ∀ v ∈ r.2, ValRk c A S κ v) :
      ValRk c A S κ (.keyed rows)

/-- A thunk of a value that the place `κ` holds. -/
inductive ThunkRk (c : Ctx) (A : Annotations) (S : Frame → Prop) : Place → Thunk → Prop where
  | ready {κ : Place} {v : Value} (h : ValRk c A S κ v) : ThunkRk c A S κ (.ready v)
  | pending {κ : Place} {e : Expr} {Φ : Frame} (h : PlaceRk c A S ⟨Φ, e⟩)
      (hl : c.Lower A ⟨Φ, e⟩ κ) : ThunkRk c A S κ (.pending e Φ)

end

/-- The set `S` of frames is closed: the thunks that the binders of a frame in it are bound to are
ranked places below the operand of the operator that binds them, the arguments that bind the members
of its instance are ranked places of a rank below the member, the values that are ready are ranked,
and the instance of the frame is as a request makes it. -/
def FrameClosed (c : Ctx) (A : Annotations) (S : Frame → Prop) (Ψ : Frame) : Prop :=
  (∀ (k : Nat) (e' : Expr) (Φ' : Frame), Ψ.binders[k]? = some (.pending e' Φ') →
    PlaceRk c A S ⟨Φ', e'⟩ ∧ ∀ (op l b : Expr), Ψ.operators[k]? = some op →
      op.bodyOp? = some (l, b) → c.Lower A ⟨Φ', e'⟩ ⟨Ψ.outside k, l⟩) ∧
  (∀ (l : Nat) (e' : Expr) (Φ' : Frame), Ψ.instance.argument l = some (.pending e' Φ') →
    PlaceRk c A S ⟨Φ', e'⟩ ∧ ∃ r' l'', c.Tied A ⟨Φ', e'⟩ r' l'' ∧
      r' < (A.member Ψ.instance.definition l).rank) ∧
  (∀ (k : Nat) (v : Value), Ψ.binders[k]? = some (.ready v) →
    ∀ (op l b : Expr), Ψ.operators[k]? = some op → op.bodyOp? = some (l, b) →
      ValRk c A S ⟨Ψ.outside k, l⟩ v) ∧
  (∀ (l : Nat) (fb : Option Expr) (v : Value), Ψ.instance.argument l = some (.ready v) →
    ValRk c A S ⟨Ψ.instance.frame l, .given l fb⟩ v) ∧
  InstReq c Ψ.instance ∧
  -- the instance is typed, and it sits at the site of its path
  InstTyFor .structural c.prog A Ψ.instance ∧
  (∀ d, c.evidence.site Ψ.instance.path = some d → d = Ψ.instance.definition) ∧
  -- the frame is typed in the scope of every tied occurrence of any expression in it
  (∀ (x : Expr) (d : Nat) (Γ : Scope) (ns : List Nat) (ops : List (Nat × Nat)) (a : Ann),
    d = Ψ.instance.definition →
    OccR c.prog A d Γ ns ops Ψ.operators Ψ.owner x a → FrameTyFor .structural c.prog A Ψ Γ ns)

/-- A frame is good: it is in a set of frames that is closed. -/
def FrameRk (c : Ctx) (A : Annotations) (Φ : Frame) : Prop :=
  ∃ S : Frame → Prop, S Φ ∧ ∀ Ψ, S Ψ → FrameClosed c A S Ψ

/-- The rank invariant of the value of a place: its thunks are below the place and its instances are
good. -/
def RankV (c : Ctx) (A : Annotations) (π : Place) (o : Outcome) : Prop :=
  ∀ v, o = .val v → ∃ S : Frame → Prop, (∀ Ψ, S Ψ → FrameClosed c A S Ψ) ∧ ValRk c A S π v

/-- The outcome of a place is typed (`OkO`) and ranked. -/
def RankO (c : Ctx) (A : Annotations) (π : Place) (o : Outcome) : Prop :=
  OkO c A π o ∧ RankV c A π o

/-- A place is framed and ranked: its frame is typed in the scope of a tied occurrence, and its
frame is good. -/
def FramedR (c : Ctx) (A : Annotations) (π : Place) : Prop :=
  FramedGFor .structural c A π ∧ TiedP c A π ∧ TiedTy c A π ∧ FrameRk c A π.frame

/-- A memo holds only framed and ranked places, with outcomes that are typed and ranked. -/
def MemoR (c : Ctx) (A : Annotations) (M : Memo) : Prop :=
  ∀ π o, M π = some o → FramedR c A π ∧ RankO c A π o

/-! ## The preservation lemmas, one for each family of expressions of the rules -/

/-- The rule of a place of the family, from a memo of framed and ranked places with ranked outcomes,
reads only lower places: those are framed and ranked, and the outcome is ranked. -/
def RankFam (Fam : Expr → Prop) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (M : Memo) (Φ : Frame) (e : Expr) (rs : List Place)
    (o : Outcome), StructuralSetup c A → Fam e → FramedR c A ⟨Φ, e⟩ → MemoR c A M →
    (∀ r ∈ rs, c.Lower A r ⟨Φ, e⟩) → Step c M ⟨Φ, e⟩ rs o →
    (∀ r ∈ rs, FramedR c A r) ∧ RankV c A ⟨Φ, e⟩ o

/-- The family of the places of the sizes of units, in the size frame of an instance. -/
def Fam.size : Expr → Prop
  | .sizeOf .. => True
  | _ => False

/-- The preservation lemmas of all the families. -/
structure RankFamilies : Prop where
  leaf : RankFam Fam.leaf
  read : RankFam Fam.read
  apply : RankFam Fam.apply
  given : RankFam Fam.given
  unit : RankFam Fam.unit
  prim : RankFam Fam.prim
  logic : RankFam Fam.logic
  iter : RankFam Fam.iter
  seek : RankFam Fam.seek
  fold : RankFam Fam.fold
  keyed : RankFam Fam.keyed
  size : RankFam Fam.size

/-- The places of the root instance are framed and ranked. -/
def RootsRank : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (π : Place), Setup c A L → c.RootPlace π →
    FramedR c A π

/-- The places swept in a memo of framed and ranked places with ranked outcomes are framed and
ranked. -/
def SweptRank : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (M : Memo), Setup c A L → MemoR c A M →
    ∀ π, Swept c M π → FramedR c A π

/-- Theorem 2 from progress for the framed and ranked places with typed and ranked outcomes, ordered by
`Ctx.Lower`. -/
theorem answerExists_of_rank (hprog : ∀ (c : Ctx) (A : Annotations) (L : Limits), Setup c A L →
      Progress c (FramedR c A) (RankO c A) (c.Lower A))
    (hclo : SweptRank) (c : Ctx) (A : Annotations) (L : Limits) : AnswerExists c A L := by
  intro hS
  obtain ⟨G, hG, -, -⟩ := weak_of_progress (c.lower_wf A) (fun a b d h h' => c.lower_trans A h h')
    (hprog c A L hS) (fun M hM π hsw => hclo c A L M hS hM π hsw)
  exact answer_of_weak hS hG

end Lemma.Ir
