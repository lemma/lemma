import LemmaCore.Soundness

/-!
# Theorem 2: termination, as fuel adequacy

For a ranked program (`Ranked`), primitives that return booleans and scalars (`PrimFlat`)
and a request whose rows lie at most `L` segments deep, every ranked term (`Bnd`)
evaluated in a ranked frame (`FrameR`) has a fuel bound `B`: for every fuel `n ≥ B`,
`eval` returns the same analysis as with fuel `B`, and its outcome is not
`veto outOfFuel` (`termination`). `evaluate_terminates` applies it to the results of the
root.

The dependency graph of `CORE.md` 6.2 is represented by ranks: a number per member
(parameters, results and implicit parameters) such that every member's terms read only
members of lower rank, with two exceptions, each well-founded for its own reason:

- **Recursion over rows** (`CORE.md` 5.6, `Bnd.projectRow`). A field of an element of
  `rows(x)`, for a parameter `x` without default, may have the reader's rank. The
  element is an instance two segments down the request, and a request's rows lie at
  most `L` segments deep.
- **Pass-through of a global** (`CORE.md` 5.5, `Bnd.pass`). In a provider of a global
  `g` of definition `R`, a field of the outer binding `?g` may have the rank of the
  parameter it is passed to. Every binding of `g` is an application of `R`, so the outer
  binding is an instance made one provider level up.

Definitions have heights (`Ranked.heights`): an application goes to a lower height, so
instances lie at most `Cfg.top` segments deep, and provider levels are bounded too.

- `Cfg.meas ρ ℓ η s`: the measure, lexicographic in the rank bound `ρ`, the provider
  level `ℓ`, the request height `η` and the size `s`, as one number.
- `Bnd`: the ranking judgment of terms, with the height bound `α` of the definition the
  term belongs to and the global `pt` whose outer binding it may pass through.
- `ValR`, `LazyR`, `InstR`, `FrameR`, `PTB`: the ranking of values, thunks, instances,
  frames and bindings of pass-through globals. A thunk carries a cap: evaluating it has
  a measure below the cap. An instance carries its level `ℓ`, the request height `η` its
  arguments are evaluated within, and the level `λ` of the bindings it inherits.
- Every evaluation `step` demands has a smaller measure (`step_good`, `read_good`), so
  fuel above the measure suffices (`eval_good`).
-/

namespace LemmaCore

variable {S K : Type}

/-! ## The size of a term -/

mutual
/-- The size of a term: one per node. -/
def Term.size : Term S → Nat
  | .lit _ => 1
  | .veto _ => 1
  | .param _ _ => 1
  | .result _ _ => 1
  | .bound _ => 1
  | .implicit _ => 1
  | .project r _ => r.size + 1
  | .apply _ _ args provides => Term.sizeN args + Term.sizeN provides + 1
  | .select key cands => key.size + Term.sizeO cands + 1
  | .rows _ _ => 1
  | .op _ ts => Term.sizeL ts + 1
  | .and ts => Term.sizeL ts + 1
  | .or ts => Term.sizeL ts + 1
  | .choose d bs => d.size + Term.sizeT bs + 1
  | .isVeto t => t.size + 1
  | .listLit ts => Term.sizeL ts + 1
  | .emptyList => 1
  | .map l _ body => l.size + body.size + 1
  | .fold _ l _ body _ => l.size + body.size + 1
  | .filter l _ body => l.size + body.size + 1
  | .first l => l.size + 1
  | .last l => l.size + 1
  | .sort l _ body _ => l.size + body.size + 1
  | .top l c => l.size + c.size + 1
  | .find l _ body => l.size + body.size + 1
  | .append l r => l.size + r.size + 1
  | .measLit _ _ _ _ owner => Term.sizeP owner + 1
  | .conv e _ _ _ => e.size + 1
  | .mop _ ts _ owner => Term.sizeL ts + Term.sizeP owner + 1
  | .mfold _ l _ body _ zero => l.size + body.size + Term.sizeP zero + 1

def Term.sizeP : Option (Term S) → Nat
  | none => 0
  | some t => t.size

def Term.sizeL : List (Term S) → Nat
  | [] => 0
  | t :: ts => t.size + Term.sizeL ts

def Term.sizeN : List (Nat × Term S) → Nat
  | [] => 0
  | (_, t) :: ts => t.size + Term.sizeN ts

def Term.sizeO : List (Option S × Term S) → Nat
  | [] => 0
  | (_, t) :: ts => t.size + Term.sizeO ts

def Term.sizeT : List (Term S × Term S) → Nat
  | [] => 0
  | (c, b) :: ts => c.size + b.size + Term.sizeT ts
end

theorem Term.size_pos (t : Term S) : 1 ≤ t.size := by
  cases t <;> simp only [Term.size] <;> omega

theorem Term.sizeL_le {t : Term S} {ts : List (Term S)} (h : t ∈ ts) : t.size ≤ Term.sizeL ts := by
  induction ts with
  | nil => simp at h
  | cons u us ih =>
    simp only [Term.sizeL]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem Term.sizeN_le {p : Nat × Term S} {ps : List (Nat × Term S)} (h : p ∈ ps) :
    p.2.size ≤ Term.sizeN ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    obtain ⟨a, u⟩ := q
    simp only [Term.sizeN]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; omega

theorem Term.sizeO_le {p : Option S × Term S} {ps : List (Option S × Term S)} (h : p ∈ ps) :
    p.2.size ≤ Term.sizeO ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    obtain ⟨a, u⟩ := q
    simp only [Term.sizeO]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; omega

theorem Term.sizeT_le {p : Term S × Term S} {ps : List (Term S × Term S)} (h : p ∈ ps) :
    p.1.size + p.2.size ≤ Term.sizeT ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    obtain ⟨a, u⟩ := q
    simp only [Term.sizeT]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; omega

theorem fieldTerm_size {d : Def S K} {f : String} {di : Nat} {ft : Term S}
    (h : fieldTerm d f di = some ft) : ft.size = 1 := by
  unfold fieldTerm at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

/-! ## Ranks and the ranking judgment -/

/-- A node of the dependency graph (`CORE.md` 6.2): parameter `i` or result `i` of
definition `d`, or implicit parameter `g`. -/
inductive Member where
  | param (d i : Nat)
  | result (d i : Nat)
  | implicit (g : Nat)
  /-- The scale term of unit `u` of family `F`. -/
  | scale (F u : Nat)

/-- A ranking context: per element binder in scope, innermost last, the bound of its list
term, its element type, and whether its elements are request rows of the frame's
instance. -/
abbrev RCtx (K : Type) := List (Nat × Nat × Ty K × Bool)

/-- The context of the element of a list operator with binder `b`, whose list term is
bounded by `ρ`. -/
def RCtx.push (Γ : RCtx K) (b ρ : Nat) (ty : Ty K) (row : Bool) : RCtx K := Γ ++ [(b, ρ, ty, row)]

/-- The ranking of a program: ranks of members, heights of definitions, and the bounds
`W` on term sizes, `L` on the depth of request rows and `N` on heights. -/
structure Cfg where
  rank : Member → Nat
  ht : Nat → Nat
  W : Nat
  L : Nat
  N : Nat

namespace Cfg

/-- The depth below which every instance lies. -/
def top (Q : Cfg) : Nat := Q.L + 1 + 2 * Q.W * (Q.N + 1)

/-- A bound on provider levels. -/
def lev (Q : Cfg) : Nat := 2 * Q.top + 3

/-- The request height of an instance path: how many segments rows may still add. -/
def hgt (Q : Cfg) (p : Key) : Nat := Q.L + 1 - p.length

/-- The measure, lexicographic in rank bound, provider level, request height and size. -/
def meas (Q : Cfg) (ρ ℓ η s : Nat) : Nat := ((ρ * Q.lev + ℓ) * (Q.L + 2) + η) * Q.W + s

/-- The cap of everything read at rank `ρ`. -/
def band (Q : Cfg) (ρ : Nat) : Nat := Q.meas (ρ + 1) 0 0 0

end Cfg

section Judgment

variable (P : Program S K) (Q : Cfg)

/-- The definition `R` of a global whose bindings pass fields through (`CORE.md` 5.5):
its root binding is `R()`, of type `inst [R]`. -/
def passOf (g : Nat) : Option Nat :=
  match P.implicits[g]? with
  | some (.global (.apply R _ [] []), .inst [R']) => if R = R' then some R else none
  | _ => none

/-- The global a provider of `g` may pass through: `g` itself when it is such a global. -/
def ptOf (g : Nat) : Option Nat := (passOf P g).map (fun _ => g)

/-- `l` is `rows(x)` of a parameter `x` without default: its elements are request rows. -/
def rowList : Term S → Bool
  | .rows d i =>
    match P.defs[d]? with
    | some dd =>
      match dd.params[i]? with
      | some pd =>
        match pd.kind, pd.default with
        | .rows _, none => true
        | _, _ => false
      | none => false
    | none => false
  | _ => false

/-- The ranking judgment: `Bnd α pt Γ ρ t ty` when every member `t` reads directly has a
rank below `ρ`, recursively over its subterms, every definition it applies has a height
below `α`, and `t` has type `ty` up to scalar kinds.

- A parameter, a result, a row list or an implicit reads its member.
- An element binder reads its list, bounded by the binder's bound in `Γ`. The list of a
  list operator is bounded strictly below the operator, its body at the operator's bound.
- A projection reads the field of each definition its record may be an instance of. A
  field of a request row (`projectRow`) or of the outer binding of the pass-through
  global `pt` (`pass`) may have rank `ρ`.
- An application's arguments are read when the callee reads the parameter they bind, so
  each is bounded by that parameter's rank; its bindings of implicits likewise. A
  binding of a pass-through global is an application of its definition. -/
inductive Bnd : Nat → Option Nat → RCtx K → Nat → Term S → Ty K → Prop
  | lit {α pt Γ ρ l ty} : Bnd α pt Γ ρ (.lit l) ty
  | veto {α pt Γ ρ m ty} : Bnd α pt Γ ρ (.veto m) ty
  | param {α pt Γ ρ d i dd pd} : P.defs[d]? = some dd → dd.params[i]? = some pd →
      Q.rank (.param d i) < ρ → Bnd α pt Γ ρ (.param d i) pd.ty
  | result {α pt Γ ρ d i dd r} : P.defs[d]? = some dd → dd.results[i]? = some r →
      Q.rank (.result d i) < ρ → Bnd α pt Γ ρ (.result d i) r.ty
  | rows {α pt Γ ρ d i dd pd} : P.defs[d]? = some dd → dd.params[i]? = some pd →
      Q.rank (.param d i) < ρ → Bnd α pt Γ ρ (.rows d i) pd.ty
  | bound {α pt Γ ρ b ρb ty row} : lookup Γ.reverse b = some (ρb, ty, row) → ρb < ρ →
      Bnd α pt Γ ρ (.bound b) ty
  | implicit {α pt Γ ρ g ty} : implTy P g = some ty → Q.rank (.implicit g) < ρ →
      Bnd α pt Γ ρ (.implicit g) ty
  | project {α pt Γ ρ r f ds ty} : Bnd α pt Γ ρ r (.inst ds) →
      (∀ d ∈ ds, ∀ dd ft, P.defs[d]? = some dd → fieldTerm dd f d = some ft → Bnd 0 none [] ρ ft ty) →
      Bnd α pt Γ ρ (.project r f) ty
  | projectRow {α pt Γ ρ b f ρb ds ty} : lookup Γ.reverse b = some (ρb, .inst ds, true) → ρb < ρ →
      (∀ d ∈ ds, ∀ dd ft, P.defs[d]? = some dd → fieldTerm dd f d = some ft →
        Bnd 0 none [] (ρ + 1) ft ty) →
      Bnd α pt Γ ρ (.project (.bound b) f) ty
  | pass {α Γ ρ g R f ty} : passOf P g = some R → Q.rank (.implicit g) < ρ →
      (∀ dd ft, P.defs[R]? = some dd → fieldTerm dd f R = some ft → Bnd 0 none [] (ρ + 1) ft ty) →
      Bnd α (some g) Γ ρ (.project (.implicit g) f) ty
  | apply {α pt Γ ρ d name args provides ds} : Q.ht d < α → d ∈ ds →
      (∀ p ∈ args, ∀ dd pd, P.defs[d]? = some dd → dd.params[p.1]? = some pd →
        Bnd α pt Γ (Q.rank (.param d p.1)) p.2 pd.ty) →
      (∀ p ∈ provides, ∀ ty, implTy P p.1 = some ty →
        Bnd α (ptOf P p.1) Γ (Q.rank (.implicit p.1)) p.2 ty) →
      (∀ p ∈ provides, ∀ R, passOf P p.1 = some R → ∃ n as ps, p.2 = .apply R n as ps) →
      Bnd α pt Γ ρ (.apply d name args provides) (.inst ds)
  | select {α pt Γ ρ key kty cands ty} : Bnd α pt Γ ρ key kty → (∀ c ∈ cands, Bnd α pt Γ ρ c.2 ty) →
      Bnd α pt Γ ρ (.select key cands) ty
  /-- `tys` gives each operand a type. -/
  | op {α pt Γ ρ o ts ty} {tys : Term S → Ty K} : (∀ t ∈ ts, Bnd α pt Γ ρ t (tys t)) →
      Bnd α pt Γ ρ (.op o ts) ty
  | and {α pt Γ ρ ts ty} : (∀ t ∈ ts, Bnd α pt Γ ρ t ty) → Bnd α pt Γ ρ (.and ts) ty
  | or {α pt Γ ρ ts ty} : (∀ t ∈ ts, Bnd α pt Γ ρ t ty) → Bnd α pt Γ ρ (.or ts) ty
  /-- `tys` gives each condition a type. -/
  | choose {α pt Γ ρ d bs ty} {tys : Term S → Ty K} : Bnd α pt Γ ρ d ty →
      (∀ p ∈ bs, Bnd α pt Γ ρ p.1 (tys p.1)) → (∀ p ∈ bs, Bnd α pt Γ ρ p.2 ty) →
      Bnd α pt Γ ρ (.choose d bs) ty
  | isVeto {α pt Γ ρ t ty' ty} : Bnd α pt Γ ρ t ty' → Bnd α pt Γ ρ (.isVeto t) ty
  | listLit {α pt Γ ρ ts te} : (∀ t ∈ ts, Bnd α pt Γ ρ t te) → Bnd α pt Γ ρ (.listLit ts) (.list te)
  | emptyList {α pt Γ ρ ty} : Bnd α pt Γ ρ .emptyList ty
  | map {α pt Γ ρ ρl l b body te ty} : ρl < ρ → Bnd α pt Γ ρl l (.list te) →
      Bnd α pt (Γ.push b ρl te (rowList P l)) ρ body ty → Bnd α pt Γ ρ (.map l b body) (.list ty)
  | fold {α pt Γ ρ ρl k l b body zero te ty} : ρl < ρ → Bnd α pt Γ ρl l (.list te) →
      Bnd α pt (Γ.push b ρl te (rowList P l)) ρ body ty → Bnd α pt Γ ρ (.fold k l b body zero) ty
  /-- `count` never evaluates its body, and its number has no instance type to track,
  so the body may have any type and the count any type. -/
  | foldCount {α pt Γ ρ ρl l b body zero te tb ty} : ρl < ρ → Bnd α pt Γ ρl l (.list te) →
      Bnd α pt (Γ.push b ρl te (rowList P l)) ρ body tb → Bnd α pt Γ ρ (.fold .count l b body zero) ty
  | filter {α pt Γ ρ ρl l b body te tb} : ρl < ρ → Bnd α pt Γ ρl l (.list te) →
      Bnd α pt (Γ.push b ρl te (rowList P l)) ρ body tb → Bnd α pt Γ ρ (.filter l b body) (.list te)
  | sort {α pt Γ ρ ρl l b body desc te tb} : ρl < ρ → Bnd α pt Γ ρl l (.list te) →
      Bnd α pt (Γ.push b ρl te (rowList P l)) ρ body tb → Bnd α pt Γ ρ (.sort l b body desc) (.list te)
  | find {α pt Γ ρ ρl l b body te tb} : ρl < ρ → Bnd α pt Γ ρl l (.list te) →
      Bnd α pt (Γ.push b ρl te (rowList P l)) ρ body tb → Bnd α pt Γ ρ (.find l b body) te
  | first {α pt Γ ρ l te} : Bnd α pt Γ ρ l (.list te) → Bnd α pt Γ ρ (.first l) te
  | last {α pt Γ ρ l te} : Bnd α pt Γ ρ l (.list te) → Bnd α pt Γ ρ (.last l) te
  | top {α pt Γ ρ l c te tc} : Bnd α pt Γ ρ l (.list te) → Bnd α pt Γ ρ c tc →
      Bnd α pt Γ ρ (.top l c) (.list te)
  | append {α pt Γ ρ l r te} : Bnd α pt Γ ρ l (.list te) → Bnd α pt Γ ρ r (.list te) →
      Bnd α pt Γ ρ (.append l r) (.list te)
  /-- A literal reads its unit's scale, of the scale's rank, and its owner's term. -/
  | measLit {α pt Γ ρ n F u own owner ty ds} :
      (∀ fam t, P.families[F]? = some fam → fam.units[u]? = some (.term t) →
        Q.rank (.scale F u) < ρ) →
      (∀ t, owner = some t → Bnd α pt Γ ρ t (.inst ds)) → Bnd α pt Γ ρ (.measLit n F u own owner) ty
  | conv {α pt Γ ρ e F u toNum ty' ty} : Bnd α pt Γ ρ e ty' →
      (∀ fam t, P.families[F]? = some fam → fam.units[u]? = some (.term t) →
        Q.rank (.scale F u) < ρ) → Bnd α pt Γ ρ (.conv e F u toNum) ty
  /-- `tys` gives each operand a type. -/
  | mop {α pt Γ ρ o ts res owner ty ds} {tys : Term S → Ty K} : (∀ t ∈ ts, Bnd α pt Γ ρ t (tys t)) →
      (∀ t, owner = some t → Bnd α pt Γ ρ t (.inst ds)) → Bnd α pt Γ ρ (.mop o ts res owner) ty
  /-- The body has its own type: a loose fold over sized measures is not sized. -/
  | mfold {α pt Γ ρ ρl k l b body res zero te tb ty} : ρl < ρ → Bnd α pt Γ ρl l (.list te) →
      Bnd α pt (Γ.push b ρl te (rowList P l)) ρ body tb →
      (∀ z, zero = some z → Bnd α pt Γ ρ z ty) → Bnd α pt Γ ρ (.mfold k l b body res zero) ty

/-- A ranked program: every member's terms are bounded by its rank and the height of its
definition, the bindings of an implicit by the implicit's rank, every term of the
program is smaller than `W - 1`, and heights are at most `N`. Row lists are lists of
instances of their definition. -/
structure Ranked : Prop where
  heights : ∀ d, Q.ht d ≤ Q.N
  defaults : ∀ (d : Nat) (dd : Def S K) (i : Nat) (pd : ParamDecl S K) (t : Term S),
    P.defs[d]? = some dd → dd.params[i]? = some pd → pd.default = some t →
    Bnd P Q (Q.ht d) none [] (Q.rank (.param d i)) t pd.ty ∧ t.size + 1 < Q.W
  bounds : ∀ (d : Nat) (dd : Def S K) (i : Nat) (pd : ParamDecl S K) (t : Term S),
    P.defs[d]? = some dd → dd.params[i]? = some pd → t ∈ (pd.preds.map predBounds).flatten →
    (∃ ty, Bnd P Q (Q.ht d) none [] (Q.rank (.param d i)) t ty) ∧ t.size + 1 < Q.W
  results : ∀ (d : Nat) (dd : Def S K) (i : Nat) (r : ResultDecl S K),
    P.defs[d]? = some dd → dd.results[i]? = some r →
    Bnd P Q (Q.ht d) none [] (Q.rank (.result d i)) r.body r.ty ∧ r.body.size + 1 < Q.W
  providers : ∀ (d : Nat) (dd : Def S K) (g : Nat) (t : Term S) (ty : Ty K),
    P.defs[d]? = some dd → (g, t) ∈ dd.providers → implTy P g = some ty →
    (Bnd P Q (Q.ht d) (ptOf P g) [] (Q.rank (.implicit g)) t ty ∧
      ∀ R, passOf P g = some R → ∃ n as ps, t = .apply R n as ps) ∧ t.size + 1 < Q.W
  globals : ∀ (g : Nat) (t : Term S) (ty : Ty K), P.implicits[g]? = some (.global t, ty) →
    Bnd P Q (Q.N + 1) none [] (Q.rank (.implicit g)) t ty ∧ t.size + 1 < Q.W
  rows : ∀ (d : Nat) (dd : Def S K) (i : Nat) (pd : ParamDecl S K) (rd : Nat),
    P.defs[d]? = some dd → dd.params[i]? = some pd →
    pd.kind = .rows rd → ∃ ds, pd.ty = .list (.inst ds) ∧ rd ∈ ds
  /-- A unit's scale term is bounded by its rank, in its owner's terms. -/
  scales : ∀ (F : Nat) (fam : Family S) (u : Nat) (t : Term S), P.families[F]? = some fam →
    fam.units[u]? = some (.term t) →
    (∃ ty, Bnd P Q (Q.ht fam.owner) none [] (Q.rank (.scale F u)) t ty) ∧ t.size + 1 < Q.W
  /-- A measure or range parameter's origin is bounded by the parameter's rank, and so
  are the scales of its family's units. -/
  origins : ∀ (d : Nat) (dd : Def S K) (i : Nat) (pd : ParamDecl S K) (t : Term S),
    P.defs[d]? = some dd → dd.params[i]? = some pd → pd.origin = some t →
    (∃ ds, Bnd P Q (Q.ht d) none [] (Q.rank (.param d i)) t (.inst ds)) ∧ t.size + 1 < Q.W
  measParams : ∀ (d : Nat) (dd : Def S K) (i : Nat) (pd : ParamDecl S K) (F : Nat) (s : Bool)
    (fam : Family S) (u : Nat) (t : Term S), P.defs[d]? = some dd → dd.params[i]? = some pd →
    (pd.ty = .measure F s ∨ pd.ty = .mrange F s) → P.families[F]? = some fam →
    fam.units[u]? = some (.term t) →
    Q.rank (.scale F u) < Q.rank (.param d i)

end Judgment

/-- Primitives return booleans and scalars, never lists or instances. -/
def PrimFlat (pr : Prim S K) : Prop :=
  ∀ o vs v, pr.apply o vs = .ok v → (∃ b, v = .bool b) ∨ (∃ s, v = .scalar s)

/-- The side conditions of a demand: the context and the term fit in the width, the
level is in range, and a term that may pass through a global's outer binding is
evaluated at a level above the frame's bindings. -/
def DemOK (Q : Cfg) (Γ : RCtx K) (lam : Nat) (pt : Option Nat) (ℓ : Nat) (t : Term S) : Prop :=
  Γ.length + t.size + 1 < Q.W ∧ ℓ < Q.lev ∧ ∀ g, pt = some g → lam < ℓ

/-! ## Ranking of values, thunks, instances and frames -/

mutual
  /-- A value whose thunks have caps at most `c`, of a type up to scalar kinds. -/
  inductive ValR (P : Program S K) (Q : Cfg) : Nat → Value S → Ty K → Prop
    | bool {c b ty} : ValR P Q c (.bool b) ty
    | scalar {c s ty} : ValR P Q c (.scalar s) ty
    | nil {c ty} : ValR P Q c (.list []) ty
    | list {c es te} : (∀ e ∈ es, LazyR P Q c e te) → ValR P Q c (.list es) (.list te)
    | inst {c i ds ℓ η lam} : InstR P Q i ℓ η lam → i.def_ ∈ ds → ValR P Q c (.inst i) (.inst ds)
    /-- A measure, without an owner or owned by a ranked instance. -/
    | measNone {c q F u ty} : ValR P Q c (.meas q F u none) ty
    | measSome {c q F u i ℓ η lam ty} : InstR P Q i ℓ η lam → ValR P Q c (.meas q F u (some i)) ty
    /-- A range of two measures, each without an owner or owned by a ranked instance. -/
    | mrange {c qlo Flo ulo wlo qhi Fhi uhi whi ty} : OwnR P Q wlo → OwnR P Q whi →
        ValR P Q c (.mrange (.meas qlo Flo ulo wlo) (.meas qhi Fhi uhi whi)) ty

  /-- The owner of a measure: none, or a ranked instance. -/
  inductive OwnR (P : Program S K) (Q : Cfg) : Option (Inst S) → Prop
    | none : OwnR P Q none
    | some {i ℓ η lam} : InstR P Q i ℓ η lam → OwnR P Q (some i)

  /-- A thunk with cap `c`: evaluating it has a measure below `c`. -/
  inductive LazyR (P : Program S K) (Q : Cfg) : Nat → Lazy S → Ty K → Prop
    | val {c c' v ty} : ValR P Q c' v ty → c' ≤ c → LazyR P Q c (.ready (.val v)) ty
    | veto {c r ty} : r ≠ .outOfFuel → LazyR P Q c (.ready (.veto r)) ty
    | eval {c fr Γ α lam pt ρ ℓ t ty} : FrameR P Q fr Γ α lam → Bnd P Q α pt Γ ρ t ty →
        DemOK Q Γ lam pt ℓ t → Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size < c →
        LazyR P Q c (.eval fr t) ty
    | global {c ρ t ty} : Bnd P Q (Q.N + 1) none [] ρ t ty → t.size + 1 < Q.W →
        Q.meas ρ 0 (Q.hgt []) t.size < c → LazyR P Q c (.global t) ty

  /-- An instance at level `ℓ`, whose arguments are evaluated within request height `η`
  and capped at their parameters' ranks, whose bindings of implicits are capped at their
  ranks, and whose bindings of pass-through globals are at levels below `lam`. -/
  inductive InstR (P : Program S K) (Q : Cfg) : Inst S → Nat → Nat → Nat → Prop
    | mk {d path args outer ℓ η lam} : ℓ < Q.lev → η < Q.L + 2 → Q.hgt path ≤ η →
        path.length + 2 * Q.W * Q.ht d ≤ Q.top → lam ≤ 2 * path.length →
        (∀ j e, (j, e) ∈ args → ∀ dd pd, P.defs[d]? = some dd → dd.params[j]? = some pd →
          LazyR P Q (Q.meas (Q.rank (.param d j)) ℓ η (Q.W - 1)) e pd.ty) →
        (∀ g e ty, implTy P g = some ty → lookup outer g = some e →
          LazyR P Q (Q.band (Q.rank (.implicit g))) e ty) →
        (∀ g R e, passOf P g = some R → lookup outer g = some e → PTB P Q g e lam) →
        InstR P Q (.mk d path args outer) ℓ η lam

  /-- A frame of a ranking context, evaluating terms of height bound `α`: a ranked
  instance, bindings of implicits capped at their ranks, bindings of pass-through
  globals at levels below `lam`, and element binders capped at their bounds in the
  context; a binder of request rows is bound to a row of the frame's instance
  (`RowR`). -/
  inductive FrameR (P : Program S K) (Q : Cfg) : Frame S → RCtx K → Nat → Nat → Prop
    | mk {i env bs path Γ α lam ℓi ηi lo} : InstR P Q i ℓi ηi lo →
        i.path.length + 2 * Q.W * α ≤ Q.top → path.length = i.path.length + 2 * Γ.length →
        lam ≤ 2 * i.path.length + 1 →
        (∀ g e ty, implTy P g = some ty → lookup env g = some e →
          LazyR P Q (Q.band (Q.rank (.implicit g))) e ty) →
        (∀ g R e, passOf P g = some R → lookup env g = some e → PTB P Q g e lam) →
        (∀ b ρb ty row e, lookup Γ.reverse b = some (ρb, ty, row) → lookup bs.reverse b = some e →
          LazyR P Q (Q.band ρb) e ty) →
        (∀ b ρb ty e, lookup Γ.reverse b = some (ρb, ty, true) → lookup bs.reverse b = some e →
          RowR P Q i e ty) →
        FrameR P Q (.mk i env bs path) Γ α lam

  /-- A request row of instance `i`: an instance two segments below it, at level `0`,
  whose request height bounds its own evaluation. -/
  inductive RowR (P : Program S K) (Q : Cfg) : Inst S → Lazy S → Ty K → Prop
    | mk {i rw ds lr} : rw.def_ ∈ ds → InstR P Q rw 0 (Q.hgt rw.path) lr →
        Q.hgt rw.path < Q.hgt i.path → RowR P Q i (.ready (.val (.inst rw))) (.inst ds)

  /-- A binding of a pass-through global `g` of definition `R`, at a level below `lam`:
  the root binding `R()`, or an application of `R` in a frame whose bindings are at a
  lower level, evaluated one level above them. -/
  inductive PTB (P : Program S K) (Q : Cfg) : Nat → Lazy S → Nat → Prop
    | root {g R n lam} : passOf P g = some R → PTB P Q g (.global (.apply R n [] [])) lam
    | eval {g R n as ps F Γ α lb lam} {ty : Ty K} : passOf P g = some R → FrameR P Q F Γ α lb → lb < lam →
        Bnd P Q α (some g) Γ (Q.rank (.implicit g)) (.apply R n as ps) ty →
        DemOK Q Γ lb (some g) (lb + 1) (Term.apply R n as ps) →
        PTB P Q g (.eval F (.apply R n as ps)) lam
end

section Defs

variable (P : Program S K) (Q : Cfg)

/-- An outcome with cap `c`: a ranked value, or a veto other than `outOfFuel`. -/
def OutR (c : Nat) (o : Outcome S) (ty : Ty K) : Prop :=
  match o with
  | .val v => ValR P Q c v ty
  | .veto r => r ≠ .outOfFuel

/-- Two evaluators agree on an analysis, whose outcome has cap `c`. -/
def Agree (c : Nat) (ty : Ty K) (a a' : Analysis S) : Prop :=
  a = a' ∧ OutR P Q c a.outcome ty

variable (pr : Prim S K) (C : Ctx S) (σ : Request S)

/-- Fuel `n` and the evaluator `ev'` agree on every demand with a measure below `μ`, and its
outcome has the demand's measure as cap: a ranked term in a ranked frame, and a read of a
field of a ranked instance in its own frame, whose measure is that of the instance's
arguments. `ev'` is another fuel (`eval_good`), or `eval n` restricted to these demands
(origin soundness, `LemmaCore.Origin`). -/
def GoodEv (μ n : Nat) (ev' : Frame S → Term S → Analysis S) : Prop :=
  (∀ (fr : Frame S) (Γ : RCtx K) (α lam : Nat) (pt : Option Nat) (ρ ℓ : Nat) (t : Term S)
    (ty : Ty K), FrameR P Q fr Γ α lam → Bnd P Q α pt Γ ρ t ty →
    DemOK Q Γ lam pt ℓ t → Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size < μ →
    Agree P Q (Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size) ty
      (eval P pr C σ n fr t) (ev' fr t)) ∧
  (∀ (i : Inst S) (ℓ η lam : Nat) (dd : Def S K) (f : String) (ft : Term S) (ρ : Nat)
    (ty : Ty K), InstR P Q i ℓ η lam → P.defs[i.def_]? = some dd →
    fieldTerm dd f i.def_ = some ft → Bnd P Q 0 none [] (ρ + 1) ft ty →
    Q.meas ρ ℓ η (Q.W - 1) < μ →
    Agree P Q (Q.meas ρ ℓ η (Q.W - 1)) ty
      (eval P pr C σ n (instFrame i dd) ft) (ev' (instFrame i dd) ft)) ∧
  μ ≤ n

end Defs

/-! ## Arithmetic of the measure -/

section Arith

theorem mul_add_lt {x x' b s s' : Nat} (hx : x' < x) (hs : s' < b) : x' * b + s' < x * b + s := by
  have h := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hx)
  rw [Nat.succ_mul] at h
  omega

theorem mul_add_le {x x' b s s' : Nat} (hx : x' ≤ x) (hs : s' ≤ s) : x' * b + s' ≤ x * b + s := by
  have h := Nat.mul_le_mul_right b hx
  omega

variable (Q : Cfg)

/-- A smaller size, at the same rank, level and height. -/
theorem meas_size {ρ ℓ η s s' : Nat} (h : s' < s) : Q.meas ρ ℓ η s' < Q.meas ρ ℓ η s := by
  unfold Cfg.meas; omega

/-- A lower request height, at the same rank and level. -/
theorem meas_hgt {ρ ℓ η η' s s' : Nat} (hη : η' < η) (hs : s' < Q.W) :
    Q.meas ρ ℓ η' s' < Q.meas ρ ℓ η s := by
  unfold Cfg.meas
  have := mul_add_lt (b := Q.W) (s := s) (s' := s')
    (x := (ρ * Q.lev + ℓ) * (Q.L + 2) + η) (x' := (ρ * Q.lev + ℓ) * (Q.L + 2) + η') (by omega) hs
  exact this

/-- A lower level, at the same rank. -/
theorem meas_lev {ρ ℓ ℓ' η η' s s' : Nat} (hℓ : ℓ' < ℓ) (hη : η' < Q.L + 2) (hs : s' < Q.W) :
    Q.meas ρ ℓ' η' s' < Q.meas ρ ℓ η s := by
  unfold Cfg.meas
  have h1 := mul_add_lt (b := Q.L + 2) (s := η) (s' := η') (x := ρ * Q.lev + ℓ)
    (x' := ρ * Q.lev + ℓ') (by omega) hη
  exact mul_add_lt h1 hs

/-- A lower rank. -/
theorem meas_rank {ρ ρ' ℓ ℓ' η η' s s' : Nat} (hρ : ρ' < ρ) (hℓ : ℓ' < Q.lev)
    (hη : η' < Q.L + 2) (hs : s' < Q.W) : Q.meas ρ' ℓ' η' s' < Q.meas ρ ℓ η s := by
  unfold Cfg.meas
  have h0 := mul_add_lt (b := Q.lev) (s := ℓ) (s' := ℓ') hρ hℓ
  have h1 := mul_add_lt (b := Q.L + 2) (s := η) (s' := η') h0 hη
  exact mul_add_lt h1 hs

/-- The measure is monotone in each component. -/
theorem meas_mono {ρ ρ' ℓ ℓ' η η' s s' : Nat} (hρ : ρ' ≤ ρ) (hℓ : ℓ' ≤ ℓ) (hη : η' ≤ η)
    (hs : s' ≤ s) : Q.meas ρ' ℓ' η' s' ≤ Q.meas ρ ℓ η s := by
  unfold Cfg.meas
  have h0 := mul_add_le (b := Q.lev) hρ hℓ
  have h1 := mul_add_le (b := Q.L + 2) h0 hη
  exact mul_add_le h1 hs

theorem meas_lt_band {ρ ℓ η s : Nat} (hℓ : ℓ < Q.lev) (hη : η < Q.L + 2) (hs : s < Q.W) :
    Q.meas ρ ℓ η s < Q.band ρ :=
  meas_rank Q (Nat.lt_succ_self ρ) hℓ hη hs

theorem band_le {a ρ ℓ η s : Nat} (h : a < ρ) : Q.band a ≤ Q.meas ρ ℓ η s :=
  meas_mono Q h (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

theorem hgt_lt (p : Key) : Q.hgt p < Q.L + 2 := by unfold Cfg.hgt; omega

end Arith

/-! ## Lemmas on ranked values -/

section Values

variable {P : Program S K} {Q : Cfg}

theorem LazyR.mono {c c' : Nat} {e : Lazy S} {ty : Ty K} (h : LazyR P Q c e ty)
    (hc : c ≤ c') : LazyR P Q c' e ty := by
  cases h with
  | val hv hle => exact LazyR.val hv (Nat.le_trans hle hc)
  | veto hr => exact LazyR.veto hr
  | eval hfr ht hd hlt => exact LazyR.eval hfr ht hd (Nat.lt_of_lt_of_le hlt hc)
  | global ht hs hlt => exact LazyR.global ht hs (Nat.lt_of_lt_of_le hlt hc)

theorem ValR.mono {c c' : Nat} {v : Value S} {ty : Ty K} (h : ValR P Q c v ty)
    (hc : c ≤ c') : ValR P Q c' v ty := by
  cases h with
  | bool => exact ValR.bool
  | scalar => exact ValR.scalar
  | nil => exact ValR.nil
  | list hes => exact ValR.list (fun e he => (hes e he).mono hc)
  | inst hi hm => exact ValR.inst hi hm
  | measNone => exact ValR.measNone
  | measSome hi => exact ValR.measSome hi
  | mrange hlo hhi => exact ValR.mrange hlo hhi

theorem OutR.mono {c c' : Nat} {o : Outcome S} {ty : Ty K} (h : OutR P Q c o ty)
    (hc : c ≤ c') : OutR P Q c' o ty := by
  cases o with
  | val v => exact ValR.mono (P := P) h hc
  | veto r => exact h

theorem OutR.ne {c : Nat} {o : Outcome S} {ty : Ty K} (h : OutR P Q c o ty) :
    o ≠ .veto .outOfFuel := by
  intro he
  subst he
  exact h rfl

theorem Agree.mono {c c' : Nat} {ty : Ty K} {a a' : Analysis S} (h : Agree P Q c ty a a')
    (hc : c ≤ c') : Agree P Q c' ty a a' := ⟨h.1, h.2.mono hc⟩

theorem outR_veto {c : Nat} {r : Reason} {ty : Ty K} (h : r ≠ .outOfFuel) :
    OutR P Q c (.veto r : Outcome S) ty := h

theorem agree_veto {c : Nat} {r : Reason} {ty : Ty K} {opn ask dflt : List Key}
    (h : r ≠ .outOfFuel) : Agree P Q c ty (mk (.veto r) opn ask dflt : Analysis S)
      (mk (.veto r) opn ask dflt) := ⟨rfl, h⟩

theorem agree_bug {c : Nat} {ty : Ty K} : Agree P Q c ty (bugA : Analysis S) bugA :=
  agree_veto (by simp)

theorem ValR.flat {c : Nat} {v : Value S} {ty : Ty K}
    (h : (∃ b, v = .bool b) ∨ (∃ s, v = .scalar s)) : ValR P Q c v ty := by
  rcases h with ⟨b, rfl⟩ | ⟨s, rfl⟩
  · exact ValR.bool
  · exact ValR.scalar

theorem ValR.elems {c : Nat} {es : List (Lazy S)} {te : Ty K}
    (h : ValR P Q c (.list es) (.list te)) : ∀ e ∈ es, LazyR P Q c e te := by
  cases h with
  | nil => intro e he; simp at he
  | list hes => exact hes

theorem ValR.inst_elim {c : Nat} {i : Inst S} {ds : List Nat}
    (h : ValR P Q c (.inst i) (.inst ds)) : (∃ ℓ η lam, InstR P Q i ℓ η lam) ∧ i.def_ ∈ ds := by
  cases h with
  | inst hi hm => exact ⟨⟨_, _, _, hi⟩, hm⟩

theorem PTB.mono {g lam lam' : Nat} {e : Lazy S} (h : PTB P Q g e lam) (hl : lam ≤ lam') :
    PTB P Q g e lam' := by
  cases h with
  | root hp => exact PTB.root hp
  | eval hp hF hlt hb hd => exact PTB.eval hp hF (Nat.lt_of_lt_of_le hlt hl) hb hd

section InstAcc

variable {i : Inst S} {ℓ η lam : Nat} (h : InstR P Q i ℓ η lam)
include h

theorem InstR.lev : ℓ < Q.lev := by cases h with | mk hl _ _ _ _ _ _ _ => exact hl
theorem InstR.eta : η < Q.L + 2 := by cases h with | mk _ he _ _ _ _ _ _ => exact he
theorem InstR.hgt_le : Q.hgt i.path ≤ η := by cases h with | mk _ _ hh _ _ _ _ _ => exact hh
theorem InstR.top : i.path.length + 2 * Q.W * Q.ht i.def_ ≤ Q.top := by
  cases h with | mk _ _ _ ht _ _ _ _ => exact ht
theorem InstR.lam_le : lam ≤ 2 * i.path.length := by
  cases h with | mk _ _ _ _ hl _ _ _ => exact hl
theorem InstR.args : ∀ j e, (j, e) ∈ i.args → ∀ dd pd, P.defs[i.def_]? = some dd →
    dd.params[j]? = some pd →
    LazyR P Q (Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1)) e pd.ty := by
  cases h with | mk _ _ _ _ _ ha _ _ => exact ha
theorem InstR.outer : ∀ g e ty, implTy P g = some ty → lookup i.outer g = some e →
    LazyR P Q (Q.band (Q.rank (.implicit g))) e ty := by
  cases h with | mk _ _ _ _ _ _ ho _ => exact ho
theorem InstR.ptb : ∀ g R e, passOf P g = some R → lookup i.outer g = some e →
    PTB P Q g e lam := by
  cases h with | mk _ _ _ _ _ _ _ hp => exact hp

end InstAcc

section FrameAcc

variable {fr : Frame S} {Γ : RCtx K} {α lam : Nat} (h : FrameR P Q fr Γ α lam)
include h

theorem FrameR.inst : ∃ ℓ η lo, InstR P Q fr.inst ℓ η lo := by
  cases h with | mk hi _ _ _ _ _ _ _ => exact ⟨_, _, _, hi⟩
theorem FrameR.top : fr.inst.path.length + 2 * Q.W * α ≤ Q.top := by
  cases h with | mk _ ht _ _ _ _ _ _ => exact ht
theorem FrameR.path : fr.path.length = fr.inst.path.length + 2 * Γ.length := by
  cases h with | mk _ _ hp _ _ _ _ _ => exact hp
theorem FrameR.lam_le : lam ≤ 2 * fr.inst.path.length + 1 := by
  cases h with | mk _ _ _ hl _ _ _ _ => exact hl
theorem FrameR.env : ∀ g e ty, implTy P g = some ty → lookup fr.env g = some e →
    LazyR P Q (Q.band (Q.rank (.implicit g))) e ty := by
  cases h with | mk _ _ _ _ he _ _ _ => exact he
theorem FrameR.ptb : ∀ g R e, passOf P g = some R → lookup fr.env g = some e →
    PTB P Q g e lam := by
  cases h with | mk _ _ _ _ _ hp _ _ => exact hp
theorem FrameR.binders : ∀ b ρb ty row e, lookup Γ.reverse b = some (ρb, ty, row) →
    lookup fr.binders.reverse b = some e → LazyR P Q (Q.band ρb) e ty := by
  cases h with | mk _ _ _ _ _ _ hb _ => exact hb
theorem FrameR.rows : ∀ b ρb ty e, lookup Γ.reverse b = some (ρb, ty, true) →
    lookup fr.binders.reverse b = some e → RowR P Q fr.inst e ty := by
  cases h with | mk _ _ _ _ _ _ _ hr => exact hr

end FrameAcc

/-- Levels and paths are within the bounds of the configuration. -/
theorem InstR.path_le {i : Inst S} {ℓ η lam : Nat} (h : InstR P Q i ℓ η lam) :
    i.path.length ≤ Q.top := by
  have := h.top; omega

end Values

/-! ## Ranked frames -/

section Frames

variable {P : Program S K} {Q : Cfg}

theorem two_W_ht_le (hR : Ranked P Q) (d : Nat) : 2 * Q.W * Q.ht d ≤ 2 * Q.W * Q.N :=
  Nat.mul_le_mul_left _ (hR.heights d)

theorem top_eq : Q.top = Q.L + 1 + 2 * Q.W * Q.N + 2 * Q.W := by
  unfold Cfg.top; rw [Nat.mul_add, Nat.mul_one]; omega

theorem rootEnv_inv {pr : Prim S K} {C : Ctx S} {g : Nat} {e : Lazy S}
    (h : lookup (rootEnv P pr C) g = some e) :
    ∃ b ty, P.implicits[g]? = some (b, ty) ∧ e = rootLazy pr C b := by
  obtain ⟨⟨⟨b, ty⟩, i⟩, hm, heq⟩ := List.mem_map.1 (lookup_mem h)
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact ⟨b, ty, List.mem_zipIdx_iff_getElem?.1 hm, rfl⟩

theorem passOf_root {g R : Nat} (h : passOf P g = some R) :
    ∃ n, P.implicits[g]? = some (.global (.apply R n [] []), .inst [R]) := by
  unfold passOf at h
  split at h
  · rename_i R' n R'' heq
    split at h
    · cases h
      rename_i hR
      subst hR
      exact ⟨n, heq⟩
    · cases h
  · cases h

theorem rootEnv_R (hR : Ranked P Q) (pr : Prim S K) (C : Ctx S) :
    ∀ g e ty, implTy P g = some ty → lookup (rootEnv P pr C) g = some e →
      LazyR P Q (Q.band (Q.rank (.implicit g))) e ty := by
  intro g e ty hg he
  obtain ⟨b, ty', hb, rfl⟩ := rootEnv_inv he
  have hty : ty' = ty := by
    unfold implTy at hg
    rw [hb] at hg
    simpa using hg
  subst hty
  cases b with
  | now => exact LazyR.val ValR.scalar (Nat.le_refl _)
  | effective => exact LazyR.val ValR.scalar (Nat.le_refl _)
  | global t =>
    obtain ⟨ht, hs⟩ := hR.globals g t ty' hb
    exact LazyR.global ht hs (meas_lt_band Q (by unfold Cfg.lev; omega) (hgt_lt Q _) (by omega))

theorem rootEnv_PTB (pr : Prim S K) (C : Ctx S) :
    ∀ g R e, passOf P g = some R → lookup (rootEnv P pr C) g = some e → PTB P Q g e 0 := by
  intro g R e hp he
  obtain ⟨b, ty, hb, rfl⟩ := rootEnv_inv he
  obtain ⟨n, hn⟩ := passOf_root hp
  rw [hn] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact PTB.root hp

theorem rootInst_R (hR : Ranked P Q) (pr : Prim S K) (C : Ctx S) :
    InstR P Q (rootInst P pr C) 0 (Q.L + 1) 0 := by
  have := two_W_ht_le hR C.root
  have := top_eq (Q := Q)
  refine InstR.mk (by unfold Cfg.lev; omega) (by omega) (by simp [Cfg.hgt])
    (by simp only [List.length_nil]; omega) (by omega) (by intro j e h; simp at h)
    (rootEnv_R hR pr C) (rootEnv_PTB pr C)

theorem rootProvider_R (hR : Ranked P Q) (pr : Prim S K) (C : Ctx S) :
    FrameR P Q (rootProvider P pr C) [] (Q.N + 1) 0 := by
  have := top_eq (Q := Q)
  refine FrameR.mk (rootInst_R hR pr C) ?_ (by simp [rootInst, Inst.path]) (by omega)
    (rootEnv_R hR pr C) (rootEnv_PTB pr C) (by intro b ρb ty row e h; simp [lookup_nil] at h)
    (by intro b ρb ty e h; simp [lookup_nil] at h)
  show [].length + 2 * Q.W * (Q.N + 1) ≤ Q.top
  rw [Nat.mul_add, Nat.mul_one]; simp only [List.length_nil]; omega

/-- The frame an instance's providers are evaluated in: the instance with its caller's
bindings. -/
theorem providerFrame_R {i : Inst S} {ℓ η lo : Nat} (hi : InstR P Q i ℓ η lo) :
    FrameR P Q (Frame.mk i i.outer [] i.path) [] (Q.ht i.def_) lo :=
  FrameR.mk hi hi.top (by simp) (by have := hi.lam_le; omega) hi.outer hi.ptb
    (by intro b ρb ty row e h; simp [lookup_nil] at h)
    (by intro b ρb ty e h; simp [lookup_nil] at h)

theorem instFrame_R (hR : Ranked P Q) {i : Inst S} {dd : Def S K} {ℓ η lo : Nat}
    (hi : InstR P Q i ℓ η lo) (hd : P.defs[i.def_]? = some dd) :
    FrameR P Q (instFrame i dd) [] (Q.ht i.def_) (lo + 1) := by
  have hpf := providerFrame_R hi
  have hlo := hi.lam_le
  have hpl := hi.path_le
  unfold instFrame
  refine FrameR.mk hi hi.top (by simp) (by omega) ?_ ?_
    (by intro b ρb ty row e h; simp [lookup_nil] at h)
    (by intro b ρb ty e h; simp [lookup_nil] at h)
  · intro g e ty hg he
    rw [lookup_append] at he
    split at he
    · rename_i e' he'
      cases he
      obtain ⟨⟨g', t⟩, hm, heq⟩ := List.mem_map.1 (lookup_mem he')
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨⟨ht, -⟩, hs⟩ := hR.providers _ dd _ t ty hd hm hg
      refine LazyR.eval (ℓ := lo + 1) hpf ht
        ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ _ => by omega⟩
        (meas_lt_band Q (by unfold Cfg.lev; omega) (hgt_lt Q _) (by omega))
    · exact hi.outer g e ty hg he
  · intro g R e hp he
    rw [lookup_append] at he
    split at he
    · rename_i e' he'
      cases he
      obtain ⟨⟨g', t⟩, hm, heq⟩ := List.mem_map.1 (lookup_mem he')
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨n, hn⟩ := passOf_root hp
      have hg : implTy P g' = some (.inst [R]) := by simp [implTy, hn]
      obtain ⟨⟨ht, hap⟩, hs⟩ := hR.providers _ dd _ t _ hd hm hg
      obtain ⟨nm, as, ps, rfl⟩ := hap R hp
      have hpt : ptOf P g' = some g' := by simp [ptOf, hp]
      rw [hpt] at ht
      exact PTB.eval hp hpf (Nat.lt_succ_self lo) ht
        ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ _ => Nat.lt_succ_self lo⟩
    · exact (hi.ptb g R e hp he).mono (Nat.le_succ lo)

theorem elementFrames_R {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {name : String}
    {b ρl : Nat} {row : Bool} {es : List (Lazy S)} {te : Ty K} (h : FrameR P Q fr Γ α lam)
    (hes : ∀ e ∈ es, LazyR P Q (Q.band ρl) e te)
    (hrow : row = true → ∀ e ∈ es, RowR P Q fr.inst e te) :
    ∀ f ∈ elementFrames fr name b es, FrameR P Q f (Γ.push b ρl te row) α lam := by
  intro f hf
  unfold elementFrames at hf
  obtain ⟨⟨e, i⟩, hm, rfl⟩ := List.mem_map.1 hf
  have hmem : e ∈ es := by
    obtain ⟨_, _, h3⟩ := List.mem_zipIdx hm
    rw [h3]
    apply List.getElem_mem
  obtain ⟨ℓ, η, lo, hi⟩ := h.inst
  have hp := h.path
  refine FrameR.mk hi h.top ?_ h.lam_le h.env h.ptb ?_ ?_
  · simp [RCtx.push, hp]; omega
  · intro b' ρb ty r' e' ht he'
    simp only [RCtx.push, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Frame.binders] at ht he'
    rw [lookup_cons] at ht he'
    by_cases hb : b = b'
    · simp only [hb, ite_true, Option.some.injEq, Prod.mk.injEq] at ht he'
      obtain ⟨rfl, rfl, -⟩ := ht
      subst he'
      exact hes e hmem
    · simp only [hb, ite_false] at ht he'
      exact h.binders b' ρb ty r' e' ht he'
  · intro b' ρb ty e' ht he'
    simp only [RCtx.push, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Frame.binders] at ht he'
    rw [lookup_cons] at ht he'
    by_cases hb : b = b'
    · simp only [hb, ite_true, Option.some.injEq, Prod.mk.injEq] at ht he'
      obtain ⟨rfl, rfl, hr⟩ := ht
      subst he'
      exact hrow hr e hmem
    · simp only [hb, ite_false] at ht he'
      exact h.rows b' ρb ty e' ht he'

end Frames


/-! ## Combinators -/

section Combinators

variable {P : Program S K} {Q : Cfg}

theorem strict_out {as : List (Analysis S)} {f : List (Value S) → Outcome S} {c : Nat} {ty : Ty K}
    (hne : ∀ a ∈ as, a.outcome ≠ .veto .outOfFuel)
    (hf : ∀ vs, as.map Analysis.outcome = vs.map Outcome.val → OutR P Q c (f vs) ty) :
    OutR P Q c (strict as f).outcome ty := by
  show OutR P Q c (combine (as.map Analysis.outcome) f) ty
  unfold combine
  split
  · rename_i r hr
    refine outR_veto ?_
    rcases vetoOf_reason hr with hm | hm
    · intro hb; subst hb; simp [Reason.isMissing] at hm
    · obtain ⟨a, ha, hao⟩ := List.mem_map.1 hm
      intro hb
      subst hb
      exact hne a ha hao
  · rename_i hn
    obtain ⟨vs, hvs⟩ := allVals_of_vetoOf_none hn
    rw [hvs]
    exact hf vs (allVals_eq hvs)

theorem strict_agree {α : Type} {xs : List α} {F F' : α → Analysis S}
    {f : List (Value S) → Outcome S} {c : Nat} {ty : Ty K}
    (heq : ∀ x ∈ xs, F x = F' x) (hne : ∀ x ∈ xs, (F x).outcome ≠ .veto .outOfFuel)
    (hf : ∀ vs, (xs.map F).map Analysis.outcome = vs.map Outcome.val →
      OutR P Q c (f vs) ty) :
    Agree P Q c ty (strict (xs.map F) f) (strict (xs.map F') f) := by
  refine ⟨by rw [List.map_congr_left heq], strict_out ?_ hf⟩
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  exact hne x hx

theorem junction_agree {α : Type} (absorbing : Bool) {xs : List α} {F F' : α → Analysis S}
    {c : Nat} {ty : Ty K} (heq : ∀ x ∈ xs, F x = F' x)
    (hr : ∀ x ∈ xs, OutR P Q c (F x).outcome ty) :
    Agree P Q c ty (junction absorbing (xs.map F)) (junction absorbing (xs.map F')) := by
  refine ⟨by rw [List.map_congr_left heq], ?_⟩
  show OutR P Q c (junctionOutcome absorbing ((xs.map F).map Analysis.outcome)) ty
  rcases junctionOutcome_cases absorbing ((xs.map F).map Analysis.outcome) with ⟨b, hb⟩ | hm
  · rw [hb]; exact ValR.bool
  · obtain ⟨a, ha, hao⟩ := List.mem_map.1 hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    rw [← hao]
    exact hr x hx

theorem dependent_agree {sel sel' : Analysis S} {g g' : Value S → Analysis S} {c : Nat}
    {ty : Ty K} (hs : sel = sel') (hne : sel.outcome ≠ .veto .outOfFuel)
    (hg : ∀ v, sel.outcome = .val v → Agree P Q c ty (g v) (g' v)) :
    Agree P Q c ty (dependent sel (restOf sel g)) (dependent sel' (restOf sel' g')) := by
  subst hs
  have hr : restOf sel g = restOf sel g' ∧ OutR P Q c (restOf sel g).outcome ty := by
    unfold restOf
    split
    · rename_i v hv
      exact hg v hv
    · rename_i r hr
      refine ⟨rfl, ?_⟩
      rw [hr]
      intro hb
      subst hb
      exact hne hr
  refine ⟨by rw [hr.1], ?_⟩
  exact hr.2

theorem chooseA_agree {c1 c1' b b' d d' : Analysis S} {c : Nat} {ty : Ty K}
    (hc : c1 = c1') (hcn : c1.outcome ≠ .veto .outOfFuel) (hb : Agree P Q c ty b b')
    (hd : Agree P Q c ty d d') : Agree P Q c ty (chooseA c1 b d) (chooseA c1' b' d') := by
  subst hc
  obtain ⟨rfl, hb⟩ := hb
  obtain ⟨rfl, hd⟩ := hd
  refine ⟨rfl, ?_⟩
  rw [chooseA_outcome]
  unfold chooseOutcome
  split
  · exact hb
  · exact hd
  · exact outR_veto (by simp)
  · rename_i r hr
    refine outR_veto ?_
    intro h
    subst h
    exact hcn hr

theorem findA_agree {α : Type} {xs : List α} {Cf Cf' Ef Ef' : α → Analysis S} {c : Nat}
    {ty : Ty K}
    (h : ∀ x ∈ xs, Cf x = Cf' x ∧ (Cf x).outcome ≠ .veto .outOfFuel ∧
      Agree P Q c ty (Ef x) (Ef' x)) :
    Agree P Q c ty (findA (xs.map fun x => (Cf x, Ef x)))
      (findA (xs.map fun x => (Cf' x, Ef' x))) := by
  induction xs with
  | nil => exact agree_veto (by simp)
  | cons x xs ih =>
    simp only [List.map_cons, findA]
    have hx := h x List.mem_cons_self
    exact chooseA_agree hx.1 hx.2.1 hx.2.2 (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem choose_agree (E E' : Term S → Analysis S) {c : Nat} {ty : Ty K} :
    ∀ (bs : List (Term S × Term S)),
      (∀ p ∈ bs, E p.1 = E' p.1 ∧ (E p.1).outcome ≠ .veto .outOfFuel ∧
        Agree P Q c ty (E p.2) (E' p.2)) →
      ∀ acc acc', Agree P Q c ty acc acc' →
      Agree P Q c ty (bs.foldl (fun acc (cb : Term S × Term S) => chooseA (E cb.1) (E cb.2) acc) acc)
        (bs.foldl (fun acc (cb : Term S × Term S) => chooseA (E' cb.1) (E' cb.2) acc) acc') := by
  intro bs
  induction bs with
  | nil => intro _ acc acc' h; exact h
  | cons p bs ih =>
    intro h acc acc' hacc
    simp only [List.foldl_cons]
    have hp := h p List.mem_cons_self
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _ _
      (chooseA_agree hp.1 hp.2.1 hp.2.2 hacc)

theorem refineA_agree (pr : Prim S K) {v v' : Analysis S} {bounds bounds' : List (Analysis S)}
    {key : Option Key} {preds : List (Pred S)} {c : Nat} {ty : Ty K}
    (hv : Agree P Q c ty v v') (hb : bounds = bounds')
    (hbn : ∀ a ∈ bounds, a.outcome ≠ .veto .outOfFuel) :
    Agree P Q c ty (refineA pr v bounds key preds) (refineA pr v' bounds' key preds) := by
  obtain ⟨rfl, hv⟩ := hv
  subst hb
  refine ⟨rfl, ?_⟩
  unfold refineA
  split
  · exact hv
  · split
    · rename_i x hx
      apply strict_out
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · rw [hx]; simp
        · exact hbn a ha
      · intro vs hvs
        cases vs with
        | nil => simp at hvs
        | cons w ws =>
          simp only [List.map_cons, List.cons.injEq] at hvs
          have hw : v.outcome = .val w := hvs.1
          rw [hw] at hv
          simp only [refineOutcome]
          split
          · exact hv
          · exact outR_veto (by simp)
          · exact outR_veto (by simp)
          · exact outR_veto (by simp)
    · exact hv

/-- What a primitive returns, for a cap and a type: a ranked value, or a veto. -/
def PrimR (P : Program S K) (Q : Cfg) (c : Nat) (po : PrimOut S) (ty : Ty K) :
    Prop :=
  match po with
  | .ok v => ValR P Q c v ty
  | _ => True

theorem primOutcome_R {po : PrimOut S} {c : Nat} {ty : Ty K} (h : PrimR P Q c po ty) :
    OutR P Q c (primOutcome po) ty := by
  cases po with
  | ok v => exact h
  | computation => exact outR_veto (by simp)
  | bug => exact outR_veto (by simp)

theorem apply_R {pr : Prim S K} (hflat : PrimFlat pr) (o : Op) (vs : List (Value S)) {c : Nat}
    {ty : Ty K} : PrimR P Q c (pr.apply o vs) ty := by
  cases h : pr.apply o vs with
  | ok v => exact ValR.flat (hflat o vs v h)
  | computation => trivial
  | bug => trivial

theorem accStep_R {pr : Prim S K} (hflat : PrimFlat pr) (k : FoldKind) {w x : Value S} {c : Nat}
    {ty : Ty K} (hw : ValR P Q c w ty) (hx : ValR P Q c x ty) :
    PrimR P Q c (accStep pr k w x) ty := by
  cases k with
  | sum => exact apply_R hflat _ _
  | avg => exact apply_R hflat _ _
  | product => exact apply_R hflat _ _
  | min =>
    simp only [accStep]
    split
    · exact hx
    · exact hw
    · trivial
  | max =>
    simp only [accStep]
    split
    · exact hx
    · exact hw
    · trivial
  | count => trivial
  | any => trivial
  | all => trivial

theorem foldl_accStep_R {pr : Prim S K} (hflat : PrimFlat pr) (k : FoldKind) {c : Nat}
    {ty : Ty K} : ∀ (xs : List (Value S)) (acc : PrimOut S),
      PrimR P Q c acc ty → (∀ x ∈ xs, ValR P Q c x ty) →
      PrimR P Q c (xs.foldl (fun acc x => bindP acc (accStep pr k · x)) acc) ty := by
  intro xs
  induction xs with
  | nil => intro acc h _; exact h
  | cons x xs ih =>
    intro acc h hxs
    simp only [List.foldl_cons]
    apply ih _ _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    cases acc with
    | ok w => exact accStep_R hflat k h (hxs x List.mem_cons_self)
    | computation => trivial
    | bug => trivial

theorem accumulate_R {pr : Prim S K} (hflat : PrimFlat pr) (k : FoldKind) (zero : Option S)
    {c : Nat} {ty : Ty K} (vs : List (Value S)) (hvs : ∀ v ∈ vs, ValR P Q c v ty) :
    OutR P Q c (accumulate pr k zero vs) ty := by
  cases vs with
  | nil =>
    simp only [accumulate]
    split
    · exact ValR.scalar
    · exact outR_veto (by simp)
    · exact outR_veto (by simp)
  | cons v vs =>
    have htot := foldl_accStep_R (pr := pr) hflat k vs (.ok v) (hvs v List.mem_cons_self)
      (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    simp only [accumulate]
    split
    · apply primOutcome_R
      revert htot
      generalize vs.foldl (fun acc x => bindP acc (accStep pr .avg · x)) (.ok v) = tot
      intro _
      cases tot with
      | ok t => exact apply_R hflat _ _
      | computation => trivial
      | bug => trivial
    · exact primOutcome_R htot

end Combinators



/-! ## `step` demands only smaller measures -/

section Step

variable {P : Program S K} {Q : Cfg} {pr : Prim S K} {C : Ctx S} {σ : Request S}
  {μ n : Nat} {ev' : Frame S → Term S → Analysis S}

theorem instFrame_inst {i : Inst S} {dd : Def S K} : (instFrame i dd).inst = i := rfl

theorem elementFrames_inst {fr f : Frame S} {name : String} {b : Nat} {es : List (Lazy S)}
    (hf : f ∈ elementFrames fr name b es) : f.inst = fr.inst := by
  unfold elementFrames at hf
  obtain ⟨⟨e, i⟩, _, rfl⟩ := List.mem_map.1 hf
  rfl

theorem fieldTerm_shape {d : Def S K} {f : String} {di : Nat} {ft : Term S}
    (h : fieldTerm d f di = some ft) : (∃ j, ft = .param di j) ∨ (∃ j, ft = .result di j) := by
  unfold fieldTerm at h
  split at h
  · cases h; exact Or.inl ⟨_, rfl⟩
  · split at h
    · cases h; exact Or.inr ⟨_, rfl⟩
    · cases h

theorem read_pos {dd : Def S K} {f : String} {di ρ : Nat} {ft : Term S} {ty : Ty K}
    (hf : fieldTerm dd f di = some ft) (hb : Bnd P Q 0 none [] ρ ft ty) : 0 < ρ := by
  rcases fieldTerm_shape hf with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · cases hb with | param _ _ hlt => omega
  · cases hb with | result _ _ hlt => omega

theorem call_agree (hev : GoodEv P Q pr C σ μ n ev') {fr : Frame S} {Γ : RCtx K} {α lam : Nat}
    {pt : Option Nat} {ρ ℓ : Nat} {t : Term S} {ty : Ty K} {c : Nat}
    (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ t ty) (hd : DemOK Q Γ lam pt ℓ t)
    (hlt : Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size < μ)
    (hc : Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size ≤ c) :
    Agree P Q c ty (eval P pr C σ n fr t) (ev' fr t) :=
  (hev.1 fr Γ α lam pt ρ ℓ t ty hfr ht hd hlt).mono hc

theorem read_agree (hev : GoodEv P Q pr C σ μ n ev') {i : Inst S} {ℓ η lam : Nat}
    {dd : Def S K} {f : String} {ft : Term S} {ρ : Nat} {ty : Ty K} {c : Nat}
    (hi : InstR P Q i ℓ η lam) (hd : P.defs[i.def_]? = some dd)
    (hf : fieldTerm dd f i.def_ = some ft) (hb : Bnd P Q 0 none [] (ρ + 1) ft ty)
    (hlt : Q.meas ρ ℓ η (Q.W - 1) < μ) (hc : Q.meas ρ ℓ η (Q.W - 1) ≤ c) :
    Agree P Q c ty (eval P pr C σ n (instFrame i dd) ft) (ev' (instFrame i dd) ft) :=
  (hev.2.1 i ℓ η lam dd f ft ρ ty hi hd hf hb hlt).mono hc

theorem force_agree (hR : Ranked P Q) (hev : GoodEv P Q pr C σ μ n ev') {e : Lazy S}
    {c : Nat} {ty : Ty K} (he : LazyR P Q c e ty) (hc : c ≤ μ) :
    Agree P Q c ty (force P pr C (eval P pr C σ n) e) (force P pr C ev' e) := by
  cases he with
  | val hv hle => exact ⟨rfl, ValR.mono (P := P) hv hle⟩
  | veto hr => exact ⟨rfl, hr⟩
  | eval hfr ht hd hlt =>
    exact call_agree hev hfr ht hd (Nat.lt_of_lt_of_le hlt hc) (Nat.le_of_lt hlt)
  | global ht hs hlt =>
    exact call_agree hev (rootProvider_R hR pr C) ht
      ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ h => by cases h⟩
      (Nat.lt_of_lt_of_le hlt hc) (Nat.le_of_lt hlt)

/-- A row of instance `i`, from the request's row count. -/
theorem rowInst_R (hR : Ranked P Q) (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L)
    {i : Inst S} {ℓ η lo : Nat} {dd : Def S K} {pd : ParamDecl S K} {rd m r : Nat}
    (hi : InstR P Q i ℓ η lo) (hd : P.defs[i.def_]? = some dd)
    (hk : σ (i.path ++ [pd.name]) = some (.rows m)) :
    InstR P Q (.mk rd (i.path ++ [pd.name] ++ [toString (r + 1)]) [] (instFrame i dd).env) 0
        (Q.hgt (i.path ++ [pd.name] ++ [toString (r + 1)])) (lo + 1) ∧
      Q.hgt (i.path ++ [pd.name] ++ [toString (r + 1)]) < Q.hgt i.path := by
  have hkl := hσ _ _ hk
  simp only [List.length_append, List.length_singleton] at hkl
  have hfr := instFrame_R hR hi hd
  have hlo := hi.lam_le
  have := two_W_ht_le hR rd
  have := top_eq (Q := Q)
  refine ⟨InstR.mk (by unfold Cfg.lev; omega) (hgt_lt Q _) (Nat.le_refl _) ?_ ?_
    (by intro j e h; simp at h) hfr.env hfr.ptb, ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_append, List.length_singleton]; omega
  · unfold Cfg.hgt; simp only [List.length_append, List.length_singleton]; omega

/-- The scale of a unit: a literal, or the scale term in the owner's frame, below the
scale's band. -/
theorem scaleA_agree (hR : Ranked P Q) (hev : GoodEv P Q pr C σ μ n ev') {F u : Nat}
    {w : Option (Inst S)} (hw : ∀ i, w = some i → ∃ ℓ η lam, InstR P Q i ℓ η lam)
    (hc : ∀ fam t, P.families[F]? = some fam → fam.units[u]? = some (.term t) →
      Q.band (Q.rank (.scale F u)) ≤ μ) :
    scaleA P (eval P pr C σ n) F u w = scaleA P ev' F u w ∧
      (scaleA P (eval P pr C σ n) F u w).outcome ≠ .veto .outOfFuel := by
  unfold scaleA
  split
  · rename_i fam hfam
    split
    · exact ⟨rfl, by simp [settled, mk]⟩
    · rename_i t ht
      split
      · rename_i i
        split
        · rename_i hdef
          split
          · rename_i dd hdd
            obtain ⟨ℓ', η', lam', hi⟩ := hw i rfl
            have hd' : P.defs[i.def_]? = some dd := by rw [hdef]; exact hdd
            obtain ⟨⟨ty', hb⟩, hs⟩ := hR.scales F fam u t hfam ht
            have hfr := instFrame_R hR hi hd'
            rw [← hdef] at hb
            have hlt := meas_lt_band Q (ρ := Q.rank (.scale F u)) (ℓ := 0)
              (η := Q.hgt (instFrame i dd).inst.path) (s := t.size) (by unfold Cfg.lev; omega)
              (hgt_lt Q _) (by omega)
            obtain ⟨he, ho⟩ := call_agree (ℓ := 0) hev hfr hb
              ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ h => by cases h⟩
              (Nat.lt_of_lt_of_le hlt (hc fam t hfam ht)) (Nat.le_refl _)
            exact ⟨he, ho.ne⟩
          · exact ⟨rfl, by simp [bugA, mk]⟩
        · exact ⟨rfl, by simp [bugA, mk]⟩
      · exact ⟨rfl, by simp [bugA, mk]⟩
    · exact ⟨rfl, by simp [bugA, mk]⟩
  · exact ⟨rfl, by simp [bugA, mk]⟩

theorem ownerR {w : Option (Inst S)} (hw : ∀ i, w = some i → ∃ ℓ η lam, InstR P Q i ℓ η lam)
    {c F u : Nat} {qq : S} {ty : Ty K} : ValR P Q c (.meas qq F u w) ty := by
  cases w with
  | none => exact ValR.measNone
  | some i =>
    obtain ⟨_, _, _, hi⟩ := hw i rfl
    exact ValR.measSome hi

theorem ownR_of {w : Option (Inst S)} (hw : ∀ i, w = some i → ∃ ℓ η lam, InstR P Q i ℓ η lam) :
    OwnR P Q w := by
  cases w with
  | none => exact OwnR.none
  | some i =>
    obtain ⟨_, _, _, hi⟩ := hw i rfl
    exact OwnR.some hi

theorem OwnR.elim {w : Option (Inst S)} (h : OwnR P Q w) :
    ∀ i, w = Option.some i → ∃ ℓ η lam, InstR P Q i ℓ η lam := by
  intro i hi
  subst hi
  cases h with
  | some hi => exact ⟨_, _, _, hi⟩

theorem ValR.measR {c : Nat} {qq : S} {F u : Nat} {w : Option (Inst S)} {ty : Ty K}
    (h : OwnR P Q w) : ValR P Q c (.meas qq F u w) ty := ownerR h.elim

theorem ValR.ownR {c : Nat} {qq : S} {F u : Nat} {w : Option (Inst S)} {ty : Ty K}
    (h : ValR P Q c (.meas qq F u w) ty) : OwnR P Q w := by
  cases h with
  | measNone => exact OwnR.none
  | measSome hi => exact OwnR.some hi

/-- A range of two ranked values is ranked at every type: a range of measures, whose
owners are their operands'. -/
theorem range_R {pr : Prim S K} {o : Op} {w : Option (Inst S)} {a b : Value S} {c : Nat}
    {ta tb ty : Ty K} (ha : ValR P Q c a ta) (hb : ValR P Q c b tb) :
    OutR P Q c (mopOutcome pr o .range w [a, b]) ty := by
  cases a <;> cases b <;> simp only [mopOutcome] <;> try exact outR_veto (by simp)
  split
  · exact ValR.mrange hb.ownR ha.ownR
  · exact ValR.mrange ha.ownR hb.ownR
  · exact outR_veto (by simp)

theorem sizedA_agree (hR : Ranked P Q) (hev : GoodEv P Q pr C σ μ n ev') {m : S} {F u : Nat}
    {w : Option (Inst S)} {c : Nat} {ty : Ty K}
    (hw : ∀ i, w = some i → ∃ ℓ η lam, InstR P Q i ℓ η lam)
    (hc : ∀ fam t, P.families[F]? = some fam → fam.units[u]? = some (.term t) →
      Q.band (Q.rank (.scale F u)) ≤ μ) :
    Agree P Q c ty (sizedA P pr (eval P pr C σ n) m F u w) (sizedA P pr ev' m F u w) := by
  obtain ⟨he, hne⟩ := scaleA_agree hR hev hw hc
  apply strict_agree (xs := [()]) (F := fun _ => scaleA P (eval P pr C σ n) F u w)
    (F' := fun _ => scaleA P ev' F u w) (fun _ _ => he) (fun _ _ => hne)
  intro vs _
  simp only [sizeOutcome]
  split
  · split
    · split
      · exact ownerR hw
      · exact outR_veto (by simp)
    · exact outR_veto (by simp)
  · exact outR_veto (by simp)

/-- A range of two analyses that agree: its value is a ranked range. -/
theorem rangeA_agree {lo lo' hi hi' : Analysis S} {c : Nat} {ty t₁ t₂ : Ty K}
    (hlo : Agree P Q c t₁ lo lo') (hhi : Agree P Q c t₂ hi hi') :
    Agree P Q c ty (rangeA pr lo hi) (rangeA pr lo' hi') := by
  obtain ⟨rfl, ho₁⟩ := hlo
  obtain ⟨rfl, ho₂⟩ := hhi
  refine ⟨rfl, strict_out ?_ ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ho₁.ne
    · exact ho₂.ne
  · intro vs hvs
    rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hvs
    rw [hvs.1] at ho₁
    rw [hvs.2] at ho₂
    exact range_R ho₁ ho₂

/-- A conversion of a ranked measure value. -/
theorem convA_agree (hR : Ranked P Q) (hev : GoodEv P Q pr C σ μ n ev') {v : Value S} {c' c : Nat}
    {ty' ty : Ty K} {F u : Nat} {toNum : Bool} (hv : ValR P Q c' v ty')
    (hc : ∀ fam t, P.families[F]? = some fam → fam.units[u]? = some (.term t) →
      Q.band (Q.rank (.scale F u)) ≤ μ) :
    Agree P Q c ty (convA P pr (eval P pr C σ n) v F u toNum) (convA P pr ev' v F u toNum) := by
  unfold convA
  split
  · rename_i q F' u0 w
    have hw : ∀ i, w = some i → ∃ ℓ η lam, InstR P Q i ℓ η lam := by
      intro i h
      subst h
      cases hv with
      | measSome hi => exact ⟨_, _, _, hi⟩
    split
    · rename_i hF
      subst hF
      obtain ⟨he, hne⟩ := scaleA_agree hR hev hw hc
      apply strict_agree (xs := [()]) (F := fun _ => scaleA P (eval P pr C σ n) F' u w)
        (F' := fun _ => scaleA P ev' F' u w) (fun _ _ => he) (fun _ _ => hne)
      intro vs _
      simp only [convOutcome]
      split
      · split
        · split
          · split
            · exact ValR.scalar
            · exact outR_veto (by simp)
          · exact ownerR hw
        · exact outR_veto (by simp)
      · exact outR_veto (by simp)
    · exact agree_bug
  · exact agree_bug

/-- An argument as its parameter reads it, in the parameter's instance frame. -/
theorem argA_agree (hR : Ranked P Q) (hev : GoodEv P Q pr C σ μ n ev') {fr : Frame S}
    {e : Lazy S} {c : Nat} {ty : Ty K} (hfi : ∃ ℓ η lam, InstR P Q fr.inst ℓ η lam)
    (he : LazyR P Q c e ty) (hc : c ≤ μ) :
    Agree P Q c ty (argA P pr C (eval P pr C σ n) fr e) (argA P pr C ev' fr e) := by
  have hw : ∀ i, some fr.inst = some i → ∃ ℓ η lam, InstR P Q i ℓ η lam :=
    fun i h => by obtain rfl := Option.some_inj.1 h; exact hfi
  unfold argA
  split
  · rename_i f m F u o
    cases he with
    | eval hfr hb hd hlt =>
      cases hb with
      | measLit hsc _ =>
        refine sizedA_agree hR hev hw ?_
        intro fam t hfam ht
        exact Nat.le_trans (band_le Q (hsc fam t hfam ht)) (Nat.le_trans (Nat.le_of_lt hlt) hc)
  · rename_i f m₁ F₁ u₁ o₁ m₂ F₂ u₂ o₂
    cases he with
    | eval hfr hb hd hlt =>
      cases hb with
      | @mop _ _ _ _ _ _ _ _ _ _ tys hts _ =>
        have hlit : ∀ m F u o, Term.measLit m F u .callee o ∈
            [Term.measLit m₁ F₁ u₁ .callee o₁, Term.measLit m₂ F₂ u₂ .callee o₂] →
            Agree P Q c ty
              (sizedA P pr (eval P pr C σ n) m F u (some fr.inst)) (sizedA P pr ev' m F u (some fr.inst)) := by
          intro m F u o hm
          have hbm := hts _ hm
          cases hbm with
          | measLit hsc _ =>
            refine sizedA_agree hR hev hw ?_
            intro fam t hfam ht
            exact Nat.le_trans (band_le Q (hsc fam t hfam ht)) (Nat.le_trans (Nat.le_of_lt hlt) hc)
        exact rangeA_agree (hlit m₁ F₁ u₁ o₁ List.mem_cons_self)
          (hlit m₂ F₂ u₂ o₂ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact force_agree hR hev he hc

/-- The owner of a request value: the instance of the parameter's origin, read below the
parameter's cap, or the parameter's own instance. -/
theorem reqOwnerA_agree (hR : Ranked P Q) (hev : GoodEv P Q pr C σ μ n ev') {i : Inst S}
    {ℓ η lo : Nat} {dd : Def S K} {j : Nat} {pd : ParamDecl S K} {fam : Family S} {ty : Ty K}
    {k k' : Option (Inst S) → Analysis S}
    (hi : InstR P Q i ℓ η lo) (hd : P.defs[i.def_]? = some dd) (hpd : dd.params[j]? = some pd)
    (hμ : Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1) ≤ μ)
    (hk : ∀ w, (∀ x, w = some x → ∃ ℓ η lam, InstR P Q x ℓ η lam) →
      Agree P Q (Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1)) ty (k w) (k' w)) :
    Agree P Q (Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1)) ty
      (reqOwnerA (eval P pr C σ n) (instFrame i dd) pd fam k)
      (reqOwnerA ev' (instFrame i dd) pd fam k') := by
  have hfr := instFrame_R hR hi hd
  unfold reqOwnerA
  split
  · rename_i t ht
    obtain ⟨⟨ds, hb⟩, hs⟩ := hR.origins _ dd j pd t hd hpd ht
    have h1 := meas_mono Q (Nat.le_refl (Q.rank (.param i.def_ j))) (Nat.zero_le ℓ) hi.hgt_le
      (Nat.le_refl t.size)
    have h2 := meas_size Q (ρ := Q.rank (.param i.def_ j)) (ℓ := ℓ) (η := η)
      (s := Q.W - 1) (s' := t.size) (by omega)
    obtain ⟨he, ho⟩ := call_agree (ℓ := 0)
      (c := Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1)) hev hfr hb
      ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ h => by cases h⟩
      (by simp only [instFrame_inst]; omega) (by simp only [instFrame_inst]; omega)
    apply dependent_agree he ho.ne
    intro v hv
    rw [hv] at ho
    cases v with
    | inst i' =>
      obtain ⟨⟨_, _, _, hi'⟩, _⟩ := ValR.inst_elim ho
      exact hk _ (fun x h => by obtain rfl := Option.some_inj.1 h; exact ⟨_, _, _, hi'⟩)
    | _ => exact agree_bug
  · exact hk _ (fun x h => by
      split at h
      · cases h
      · obtain rfl := Option.some_inj.1 h; exact ⟨_, _, _, hi⟩)

/-- The scales of a measure or range parameter's family are read below the parameter's
cap. -/
theorem measParam_band (hR : Ranked P Q) {i : Inst S} {ℓ η : Nat} {dd : Def S K} {j : Nat}
    {pd : ParamDecl S K} {F : Nat} {s : Bool} (hd : P.defs[i.def_]? = some dd)
    (hpd : dd.params[j]? = some pd) (hty : pd.ty = .measure F s ∨ pd.ty = .mrange F s)
    (hμ : Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1) ≤ μ) (u : Nat) :
    ∀ fam t, P.families[F]? = some fam → fam.units[u]? = some (.term t) →
      Q.band (Q.rank (.scale F u)) ≤ μ := by
  intro fam t hfam ht
  have := hR.measParams _ dd j pd F s fam u t hd hpd hty hfam ht
  exact Nat.le_trans (band_le Q this) hμ

/-- A request measure, sized by the parameter's origin or instance. -/
theorem reqMeasA_agree (hR : Ranked P Q) (hev : GoodEv P Q pr C σ μ n ev') {i : Inst S}
    {ℓ η lo : Nat} {dd : Def S K} {j : Nat} {pd : ParamDecl S K} {m : S} {u : Nat} {key : Key}
    (hi : InstR P Q i ℓ η lo) (hd : P.defs[i.def_]? = some dd) (hpd : dd.params[j]? = some pd)
    (hμ : Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1) ≤ μ) :
    Agree P Q (Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1)) pd.ty
      (reqMeasA P pr (eval P pr C σ n) (instFrame i dd) pd m u key)
      (reqMeasA P pr ev' (instFrame i dd) pd m u key) := by
  unfold reqMeasA
  split
  · rename_i F s hty
    have hsc := measParam_band hR hd hpd (Or.inl hty) hμ u
    split
    · split
      · exact reqOwnerA_agree hR hev hi hd hpd hμ (fun w hw => sizedA_agree hR hev hw hsc)
      · exact agree_veto (by simp)
    · exact agree_bug
  · exact agree_veto (by simp)

/-- A request range, both ends sized by the parameter's origin or instance. -/
theorem reqMRangeA_agree (hR : Ranked P Q) (hev : GoodEv P Q pr C σ μ n ev') {i : Inst S}
    {ℓ η lo : Nat} {dd : Def S K} {j : Nat} {pd : ParamDecl S K} {mlo mhi : S} {ulo uhi : Nat}
    {key : Key} (hi : InstR P Q i ℓ η lo) (hd : P.defs[i.def_]? = some dd)
    (hpd : dd.params[j]? = some pd) (hμ : Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1) ≤ μ) :
    Agree P Q (Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1)) pd.ty
      (reqMRangeA P pr (eval P pr C σ n) (instFrame i dd) pd mlo ulo mhi uhi key)
      (reqMRangeA P pr ev' (instFrame i dd) pd mlo ulo mhi uhi key) := by
  unfold reqMRangeA
  split
  · rename_i F s hty
    have hsc := measParam_band hR hd hpd (Or.inr hty) hμ
    split
    · split
      · exact reqOwnerA_agree hR hev hi hd hpd hμ (fun w hw =>
          rangeA_agree (sizedA_agree (ty := pd.ty) hR hev hw (hsc ulo))
            (sizedA_agree (ty := pd.ty) hR hev hw (hsc uhi)))
      · exact agree_veto (by simp)
    · exact agree_bug
  · exact agree_veto (by simp)

theorem rowsA_agree (hR : Ranked P Q) (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L)
    (hev : GoodEv P Q pr C σ μ n ev') {i : Inst S} {ℓ η lo : Nat} {dd : Def S K} {j : Nat}
    {pd : ParamDecl S K} {rd : Nat} (hi : InstR P Q i ℓ η lo) (hd : P.defs[i.def_]? = some dd)
    (hpd : dd.params[j]? = some pd) (hk : pd.kind = .rows rd)
    (hμ : Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1) ≤ μ) :
    Agree P Q (Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1)) pd.ty
      (rowsA σ (eval P pr C σ n) (instFrame i dd) pd rd)
      (rowsA σ ev' (instFrame i dd) pd rd) := by
  obtain ⟨ds, hty, hrd⟩ := hR.rows _ dd j pd rd hd hpd hk
  have hfr := instFrame_R hR hi hd
  unfold rowsA
  dsimp only
  split
  · rename_i m hm
    refine ⟨rfl, ?_⟩
    rw [hty]
    refine ValR.list ?_
    intro e he
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    exact LazyR.val (ValR.inst (rowInst_R hR hσ (r := r) hi hd hm).1 hrd) (Nat.le_refl _)
  · exact agree_veto (by simp)
  · exact agree_veto (by simp)
  · exact agree_veto (by simp)
  · split
    · rename_i t ht
      obtain ⟨hb, hs⟩ := hR.defaults _ dd j pd t hd hpd ht
      have h1 := meas_mono Q (Nat.le_refl (Q.rank (.param i.def_ j))) (Nat.zero_le ℓ) hi.hgt_le
        (Nat.le_refl t.size)
      have h2 := meas_size Q (ρ := Q.rank (.param i.def_ j)) (ℓ := ℓ) (η := η)
        (s := Q.W - 1) (s' := t.size) (by omega)
      obtain ⟨he, ho⟩ := call_agree (ℓ := 0) (c := Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1))
        hev hfr hb ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ h => by cases h⟩
        (by simp only [instFrame_inst]; omega) (by simp only [instFrame_inst]; omega)
      exact ⟨by rw [he], ho⟩
    · exact ⟨rfl, ValR.nil⟩

theorem paramA_agree (hR : Ranked P Q) (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L)
    (hev : GoodEv P Q pr C σ μ n ev') {i : Inst S} {ℓ η lo : Nat} {dd : Def S K} {j : Nat}
    {pd : ParamDecl S K} (hi : InstR P Q i ℓ η lo) (hd : P.defs[i.def_]? = some dd)
    (hpd : dd.params[j]? = some pd)
    (hμ : Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1) ≤ μ) :
    Agree P Q (Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1)) pd.ty
      (paramA P pr C σ (eval P pr C σ n) (instFrame i dd) pd j)
      (paramA P pr C σ ev' (instFrame i dd) pd j) := by
  have hfr := instFrame_R hR hi hd
  have hlow : ∀ t : Term S, t.size + 1 < Q.W →
      Q.meas (Q.rank (.param i.def_ j)) 0 (Q.hgt (instFrame i dd).inst.path) t.size <
        Q.meas (Q.rank (.param i.def_ j)) ℓ η (Q.W - 1) := by
    intro t hs
    have h1 := meas_mono Q (Nat.le_refl (Q.rank (.param i.def_ j))) (Nat.zero_le ℓ) hi.hgt_le
      (Nat.le_refl t.size)
    have h2 := meas_size Q (ρ := Q.rank (.param i.def_ j)) (ℓ := ℓ) (η := η)
      (s := Q.W - 1) (s' := t.size) (by omega)
    simp only [instFrame_inst]; omega
  have hbs : ∀ t ∈ (pd.preds.map predBounds).flatten,
      eval P pr C σ n (instFrame i dd) t = ev' (instFrame i dd) t ∧
        (eval P pr C σ n (instFrame i dd) t).outcome ≠ .veto .outOfFuel := by
    intro t ht
    obtain ⟨⟨ty', hb⟩, hs⟩ := hR.bounds _ dd j pd t hd hpd ht
    obtain ⟨he, ho⟩ := call_agree (ℓ := 0) hev hfr hb
      ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ h => by cases h⟩
      (Nat.lt_of_lt_of_le (hlow t hs) hμ) (Nat.le_refl _)
    exact ⟨he, ho.ne⟩
  have hbeq : ((pd.preds.map predBounds).flatten).map (eval P pr C σ n (instFrame i dd)) =
      ((pd.preds.map predBounds).flatten).map (ev' (instFrame i dd)) :=
    List.map_congr_left (fun t ht => (hbs t ht).1)
  have hbne : ∀ a ∈ ((pd.preds.map predBounds).flatten).map (eval P pr C σ n (instFrame i dd)),
      a.outcome ≠ .veto .outOfFuel := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact (hbs t ht).2
  unfold paramA
  dsimp only
  split
  · rename_i rd hk
    exact rowsA_agree hR hσ hev hi hd hpd hk hμ
  · split
    · rename_i arg harg
      have ha := hi.args j arg (lookup_mem harg) dd pd hd hpd
      exact refineA_agree pr (argA_agree hR hev ⟨_, _, _, hi⟩ ha hμ) hbeq hbne
    · split
      · rename_i v hv
        split
        · rename_i hfit
          refine refineA_agree pr ⟨rfl, ?_⟩ hbeq hbne
          show ValR P Q _ (placeValue pr C v) pd.ty
          apply ValR.flat
          cases v with
          | bool b => exact Or.inl ⟨b, rfl⟩
          | scalar s => exact Or.inr ⟨_, rfl⟩
          | list es => cases pd.ty <;> simp [fitsTy] at hfit
          | inst i => cases pd.ty <;> simp [fitsTy] at hfit
          | meas _ _ _ _ => cases pd.ty <;> simp [fitsTy] at hfit
          | mrange _ _ => cases pd.ty <;> simp [fitsTy] at hfit
        · exact agree_veto (by simp)
      · exact agree_veto (by simp)
      · exact refineA_agree pr (reqMeasA_agree hR hev hi hd hpd hμ) hbeq hbne
      · exact refineA_agree pr (reqMRangeA_agree hR hev hi hd hpd hμ) hbeq hbne
      · split
        · rename_i t ht
          obtain ⟨hb, hs⟩ := hR.defaults _ dd j pd t hd hpd ht
          obtain ⟨he, ho⟩ := refineA_agree pr (key := none) (preds := pd.preds)
            (call_agree (ℓ := 0) hev hfr hb ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ h => by cases h⟩
              (Nat.lt_of_lt_of_le (hlow t hs) hμ) (Nat.le_of_lt (hlow t hs))) hbeq hbne
          exact ⟨by rw [he], ho⟩
        · exact ⟨rfl, ValR.nil⟩
        · exact agree_veto (by simp)

theorem member_agree {fr : Frame S} {d : Nat} {k k' : Def S K → Frame S → Analysis S} {c : Nat}
    {ty : Ty K}
    (hk : ∀ dd, fr.inst.def_ = d → P.defs[d]? = some dd →
      Agree P Q c ty (k dd (instFrame fr.inst dd)) (k' dd (instFrame fr.inst dd))) :
    Agree P Q c ty (member P fr d k) (member P fr d k') := by
  unfold member
  split
  · rename_i hdef
    split
    · rename_i dd hdd
      exact hk dd hdef.symm hdd
    · exact agree_bug
  · exact agree_bug

theorem listOp_agree (hev : GoodEv P Q pr C σ μ n ev') {fr : Frame S} {Γ : RCtx K}
    {α lam : Nat} {pt : Option Nat} {ρl ℓ : Nat} {l : Term S} {b : Nat} {te ty : Ty K} {c : Nat}
    {k k' : List (Lazy S) → List (Frame S) → Analysis S}
    (hfr : FrameR P Q fr Γ α lam) (hl : Bnd P Q α pt Γ ρl l (.list te))
    (hd : DemOK Q Γ lam pt ℓ l) (hlt : Q.meas ρl ℓ (Q.hgt fr.inst.path) l.size < μ)
    (hk : ∀ es name, P.binders[b]? = some name →
      (∀ e ∈ es, LazyR P Q (Q.meas ρl ℓ (Q.hgt fr.inst.path) l.size) e te) →
      (eval P pr C σ n fr l).outcome = .val (.list es) →
      Agree P Q c ty (k es (elementFrames fr name b es)) (k' es (elementFrames fr name b es))) :
    Agree P Q c ty (listOp P (eval P pr C σ n) fr l b k) (listOp P ev' fr l b k') := by
  obtain ⟨he, ho⟩ := call_agree hev hfr hl hd hlt (Nat.le_refl _)
  unfold listOp
  apply dependent_agree he ho.ne
  intro v hv
  rw [hv] at ho
  cases v with
  | list es =>
    simp only []
    split
    · rename_i name hn
      exact hk es name hn (ValR.elems ho) hv
    · exact agree_bug
  | _ => exact agree_bug

/-- The elements of a row list are request rows of the frame's instance. -/
theorem rowList_elems (hR : Ranked P Q) (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L)
    {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {pt : Option Nat} {ρl : Nat} {l : Term S}
    {te : Ty K} {es : List (Lazy S)} (hfr : FrameR P Q fr Γ α lam) (hrl : rowList P l = true)
    (hl : Bnd P Q α pt Γ ρl l (.list te)) (hn : 1 ≤ n)
    (ho : (eval P pr C σ n fr l).outcome = .val (.list es)) :
    ∀ e ∈ es, RowR P Q fr.inst e te := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases l with
  | rows d i =>
    generalize hT : (Ty.list te : Ty K) = T at hl
    cases hl with
    | @rows _ _ _ _ _ _ dd pd hdd hpd _ =>
      simp only [rowList, hdd, hpd] at hrl
      split at hrl
      · rename_i rd hk hdef
        obtain ⟨ds, hty, hrd⟩ := hR.rows d dd i pd rd hdd hpd hk
        have hte : te = .inst ds := by rw [hty] at hT; simpa using hT
        subst hte
        obtain ⟨ℓi, ηi, lo, hi⟩ := hfr.inst
        change (step P pr C σ (eval P pr C σ m) fr (.rows d i)).outcome = _ at ho
        simp only [step] at ho
        unfold member at ho
        split at ho
        · rename_i hd'
          rw [hdd] at ho
          simp only [hpd, hk] at ho
          subst hd'
          unfold rowsA at ho
          dsimp only at ho
          split at ho
          · rename_i cnt hcnt
            simp only [settled, mk, Outcome.isVal, Outcome.val.injEq, Value.list.injEq] at ho
            subst ho
            intro e he
            obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
            obtain ⟨hrow, hlt⟩ := rowInst_R hR hσ (r := r) hi hdd hcnt
            exact RowR.mk hrd hrow hlt
          · simp [badRequestA, mk] at ho
          · simp [badRequestA, mk] at ho
          · simp [badRequestA, mk] at ho
          · rw [hdef] at ho
            simp only [mk, Outcome.isVal, Outcome.val.injEq, Value.list.injEq] at ho
            subst ho
            intro e he
            simp at he
        · simp [bugA, mk] at ho
      · cases hrl
  | _ => simp [rowList] at hrl

theorem selectA_agree {fr : Frame S} {instant : S} {c : Nat} {ty : Ty K}
    {ev ev' : Frame S → Term S → Analysis S} :
    ∀ (cands : List (Option S × Term S)) (chosen : Option (Term S)),
      (∀ p ∈ cands, Agree P Q c ty (ev fr p.2) (ev' fr p.2)) →
      (∀ t, chosen = some t → Agree P Q c ty (ev fr t) (ev' fr t)) →
      Agree P Q c ty (selectA pr C ev fr instant cands chosen)
        (selectA pr C ev' fr instant cands chosen) := by
  intro cands
  induction cands with
  | nil =>
    intro chosen _ hc
    cases chosen with
    | some t => exact hc t rfl
    | none => exact agree_veto (by simp)
  | cons p cands ih =>
    intro chosen hcs hc
    obtain ⟨start, t⟩ := p
    have ht := hcs _ List.mem_cons_self
    have hrest := fun q hq => hcs q (List.mem_cons_of_mem _ hq)
    cases start with
    | none => exact ih (some t) hrest (fun t' h => by cases h; exact ht)
    | some st =>
      simp only [selectA]
      split
      · exact ih chosen hrest hc
      · exact ih (some t) hrest (fun t' h => by cases h; exact ht)
      · exact agree_veto (by simp)

/-- The instance an application makes, at the demand's level, with its arguments
evaluated within any request height and its bindings one level above the frame's. -/
theorem applyInst_R {fr : Frame S} {Γ : RCtx K} {α lam : Nat}
    {pt : Option Nat} {ρ ℓ d : Nat} {name : String} {args provides : List (Nat × Term S)}
    {ty : Ty K} (hfr : FrameR P Q fr Γ α lam)
    (hb : Bnd P Q α pt Γ ρ (.apply d name args provides) ty)
    (hd : DemOK Q Γ lam pt ℓ (.apply d name args provides)) :
    InstR P Q (.mk d (fr.path ++ [name]) (args.map (fun (i, t) => (i, Lazy.eval fr t)))
      (provides.map (fun (g, t) => (g, Lazy.eval fr t)) ++ fr.env)) ℓ (Q.L + 1) (lam + 1) ∧
      ∃ ds, ty = .inst ds ∧ d ∈ ds := by
  cases hb with
  | apply hht hmem hargs hprov hpap =>
    obtain ⟨hdW, hdl, hdp⟩ := hd
    have hpath := hfr.path
    have htop := hfr.top
    have hlam := hfr.lam_le
    have hmul := Nat.mul_le_mul_left (2 * Q.W) (Nat.succ_le_of_lt hht)
    rw [Nat.mul_succ] at hmul
    have hsz : (Term.apply d name args provides).size = Term.sizeN args + Term.sizeN provides + 1 := rfl
    refine ⟨InstR.mk hdl (by omega) (by unfold Cfg.hgt; omega) ?_ ?_ ?_ ?_ ?_, _, rfl, hmem⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton]; omega
    · intro j e hm dd pd hdd hpd
      obtain ⟨⟨j', t'⟩, hm', heq⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hs' := Term.sizeN_le hm'
      dsimp only at hs'
      have h1 := meas_mono Q (Nat.le_refl (Q.rank (.param d j'))) (Nat.le_refl ℓ)
        (show Q.hgt fr.inst.path ≤ Q.L + 1 by unfold Cfg.hgt; omega) (Nat.le_refl t'.size)
      have h2 := meas_size Q (ρ := Q.rank (.param d j')) (ℓ := ℓ) (η := Q.L + 1)
        (s := Q.W - 1) (s' := t'.size) (by omega)
      have hb' := hargs _ hm' dd pd hdd hpd
      dsimp only at hb' hs' ⊢
      exact LazyR.eval hfr hb' ⟨by omega, hdl, hdp⟩ (by omega)
    · intro g e ty' hg he
      rw [lookup_append] at he
      split at he
      · rename_i e' he'
        cases he
        obtain ⟨⟨g', t'⟩, hm', heq⟩ := List.mem_map.1 (lookup_mem he')
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hs' := Term.sizeN_le hm'
        simp only at hs'
        have hil := hfr.inst
        obtain ⟨_, _, _, hi⟩ := hil
        have := hi.path_le
        exact LazyR.eval (ℓ := lam + 1) hfr (hprov _ hm' ty' hg)
          ⟨by omega, by unfold Cfg.lev; omega, fun _ _ => Nat.lt_succ_self lam⟩
          (meas_lt_band Q (by unfold Cfg.lev; omega) (hgt_lt Q _) (by omega))
      · exact hfr.env g e ty' hg he
    · intro g R e hp he
      rw [lookup_append] at he
      split at he
      · rename_i e' he'
        cases he
        obtain ⟨⟨g', t'⟩, hm', heq⟩ := List.mem_map.1 (lookup_mem he')
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hs' := Term.sizeN_le hm'
        simp only at hs'
        obtain ⟨nm, hn⟩ := passOf_root hp
        have hg : implTy P g' = some (.inst [R]) := by simp [implTy, hn]
        have hbt := hprov _ hm' _ hg
        have hpt : ptOf P g' = some g' := by simp [ptOf, hp]
        rw [hpt] at hbt
        obtain ⟨n0, as, ps, rfl⟩ := hpap _ hm' R hp
        have hil := hfr.inst
        obtain ⟨_, _, _, hi⟩ := hil
        have := hi.path_le
        exact PTB.eval hp hfr (Nat.lt_succ_self lam) hbt
          ⟨by omega, by unfold Cfg.lev; omega, fun _ _ => Nat.lt_succ_self lam⟩
      · exact (hfr.ptb g R e hp he).mono (Nat.le_succ lam)

/-- A primitive's number as a measure with a ranked owner. -/
theorem wrapM_R {po : PrimOut S} {F u : Nat} {w : Option (Inst S)} {c : Nat} {ty : Ty K}
    (hw : ∀ i, w = some i → ∃ ℓ η lam, InstR P Q i ℓ η lam) : OutR P Q c (wrapM F u w po) ty := by
  cases po with
  | ok v =>
    cases v with
    | scalar q => exact ownerR hw
    | _ => exact outR_veto (by simp)
  | computation => exact outR_veto (by simp)
  | bug => exact outR_veto (by simp)

theorem meas_owner {c : Nat} {qq : S} {F u : Nat} {w : Option (Inst S)} {ty : Ty K}
    (h : ValR P Q c (.meas qq F u w) ty) : ∀ i, w = some i → ∃ ℓ η lam, InstR P Q i ℓ η lam := by
  intro i hi
  subst hi
  cases h with
  | measSome hi => exact ⟨_, _, _, hi⟩

/-- A measure operation's outcome over ranked operand values. -/
theorem mopOutcome_R (hflat : PrimFlat pr) {o : Op} {res : MRes} {w : Option (Inst S)}
    {vs : List (Value S)} {c : Nat} {ty : Ty K}
    (hvs : ∀ v ∈ vs, ∃ ty', ValR P Q c v ty')
    (hw : ∀ i, w = some i → ∃ ℓ η lam, InstR P Q i ℓ η lam) :
    OutR P Q c (mopOutcome pr o res w vs) ty := by
  unfold mopOutcome
  split
  · exact primOutcome_R (apply_R hflat o _)
  · split
    · rename_i k q F u wk hk
      obtain ⟨ty', hv⟩ := hvs _ (List.mem_of_getElem? hk)
      exact wrapM_R (meas_owner hv)
    · exact outR_veto (by simp)
  · split
    · exact wrapM_R (fun i h => by cases h)
    · exact outR_veto (by simp)
  · exact wrapM_R hw
  · split
    · rename_i qa Fa ua wa qb Fb ub wb
      obtain ⟨_, ha⟩ := hvs (.meas qa Fa ua wa) List.mem_cons_self
      obtain ⟨_, hb⟩ := hvs (.meas qb Fb ub wb) (List.mem_cons_of_mem _ List.mem_cons_self)
      split
      · exact ValR.mrange hb.ownR ha.ownR
      · exact ValR.mrange ha.ownR hb.ownR
      · exact outR_veto (by simp)
    · exact outR_veto (by simp)
  · split
    · rename_i lo hi
      obtain ⟨_, hr⟩ := hvs _ List.mem_cons_self
      cases hr with
      | mrange hlo hhi =>
        split
        · exact ValR.measR hhi
        · exact ValR.measR hlo
    · exact outR_veto (by simp)
  · split
    · split
      · exact ValR.bool
      · exact outR_veto (by simp)
    · exact outR_veto (by simp)

/-- A fold over ranked measure values: its outcome is a measure whose owner, if any, is
an element's, so it is ranked at every type. -/
theorem mfoldOutcome_R {k : FoldKind} {res : MRes} {vs : List (Value S)} {c : Nat} {tb ty : Ty K}
    (hvs : ∀ v ∈ vs, ValR P Q c v tb) : OutR P Q c (mfoldOutcome pr k res vs) ty := by
  cases vs with
  | nil => exact outR_veto (by simp)
  | cons v vs =>
    have hv0 := hvs v List.mem_cons_self
    have pick : ∀ q F u w, mpick pr k v vs = some (.meas q F u w) →
        ∀ i, w = some i → ∃ ℓ η lam, InstR P Q i ℓ η lam := by
      intro q F u w hx
      rcases mpick_mem vs v _ hx with h | hm
      · subst h
        exact meas_owner hv0
      · exact meas_owner (hvs _ (List.mem_cons_of_mem _ hm))
    have picks : (k = .min ∨ k = .max) → OutR P Q c (mfoldOutcome pr k res (v :: vs)) ty := by
      intro hk
      rcases hk with rfl | rfl <;> simp only [mfoldOutcome] <;>
      · cases hm : mpick pr _ v vs with
        | none => exact outR_veto (by simp)
        | some x =>
          cases x with
          | meas q F u w =>
            cases res with
            | keep _ => exact ownerR (pick q F u w hm)
            | loose _ => exact ownerR (fun i h => by cases h)
            | plain => exact outR_veto (by simp)
            | fresh _ _ _ => exact outR_veto (by simp)
            | range => exact outR_veto (by simp)
            | bound _ => exact outR_veto (by simp)
            | member => exact outR_veto (by simp)
          | bool _ => exact outR_veto (by simp)
          | scalar _ => exact outR_veto (by simp)
          | list _ => exact outR_veto (by simp)
          | inst _ => exact outR_veto (by simp)
          | mrange _ _ => exact outR_veto (by simp)
    have sums : (k = .sum ∨ k = .avg) → OutR P Q c (mfoldOutcome pr k res (v :: vs)) ty := by
      intro hk
      cases v with
      | meas q F u w =>
        have hw := meas_owner hv0
        rcases hk with rfl | rfl <;> simp only [mfoldOutcome] <;> split <;>
          first | exact ownerR hw | exact ownerR (fun i h => by cases h) | exact outR_veto (by simp)
      | _ => rcases hk with rfl | rfl <;> exact outR_veto (by simp)
    cases k with
    | min => exact picks (Or.inl rfl)
    | max => exact picks (Or.inr rfl)
    | sum => exact sums (Or.inl rfl)
    | avg => exact sums (Or.inr rfl)
    | product => exact outR_veto (by simp)
    | count => exact outR_veto (by simp)
    | any => exact outR_veto (by simp)
    | all => exact outR_veto (by simp)

/-- The outer binding of a pass-through global `g` of definition `R`, in a frame whose
bindings are at levels below `ℓ`: an instance of `R` at a level below `ℓ`. -/
theorem ptb_force (hR : Ranked P Q) {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {g R : Nat}
    {e : Lazy S} {ℓ : Nat} (hfr : FrameR P Q fr Γ α lam) (hp : passOf P g = some R)
    (he : lookup fr.env g = some e) (hpt : lam < ℓ) (m : Nat) :
    ∃ Z ℓZ lZ, force P pr C (eval P pr C σ (m + 1)) e = settled (.inst Z) ∧
      InstR P Q Z ℓZ (Q.L + 1) lZ ∧ Z.def_ = R ∧ ℓZ < ℓ := by
  have hptb := hfr.ptb g R e hp he
  cases hptb with
  | @root _ R' nm _ hp' =>
    rw [hp] at hp'
    cases hp'
    have := two_W_ht_le hR R
    have := top_eq (Q := Q)
    refine ⟨.mk R ((rootProvider P pr C).path ++ [nm]) []
      ([] ++ (rootProvider P pr C).env), 0, 0, rfl, ?_, rfl, by omega⟩
    refine InstR.mk (by unfold Cfg.lev; omega) (by omega) (by unfold Cfg.hgt; omega) ?_
      (by simp) (by intro j e h; simp at h) ?_ ?_
    · simp only [rootProvider, Frame.path, List.nil_append, List.length_singleton]; omega
    · intro g' e' ty' hg' he'
      exact rootEnv_R hR pr C g' e' ty' hg' (by simpa [rootProvider, Frame.env] using he')
    · intro g' R'' e' hp'' he'
      exact rootEnv_PTB (Q := Q) pr C g' R'' e' hp'' (by simpa [rootProvider, Frame.env] using he')
  | @eval _ R' nm as ps F Γb αb lb _ tyb hp' hF hlb hbb hdb =>
    rw [hp] at hp'
    cases hp'
    obtain ⟨hZ, -⟩ := applyInst_R hF hbb hdb
    exact ⟨_, _, _, rfl, hZ, rfl, by omega⟩

/-- `step` demands only ranked terms of smaller measure, on which fuel `n` and `ev'` agree:
the two steps agree, and the outcome is ranked with the term's measure as cap. -/
theorem step_good (hR : Ranked P Q) (hflat : PrimFlat pr)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) {fr : Frame S} {Γ : RCtx K}
    {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {t : Term S} {ty : Ty K}
    (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ t ty) (hd : DemOK Q Γ lam pt ℓ t)
    (hev : GoodEv P Q pr C σ (Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size) n ev') :
    Agree P Q (Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size) ty
      (step P pr C σ (eval P pr C σ n) fr t) (step P pr C σ ev' fr t) := by
  obtain ⟨hdW, hdl, hdp⟩ := hd
  have hW : 1 ≤ Q.W := by omega
  have hh := hgt_lt Q fr.inst.path
  obtain ⟨ℓi, ηi, lo, hi⟩ := hfr.inst
  /- A subterm, at the same bound. -/
  have sub : ∀ {t' : Term S} {ty' : Ty K}, Bnd P Q α pt Γ ρ t' ty' → t'.size < t.size →
      Agree P Q (Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size) ty'
        (eval P pr C σ n fr t') (ev' fr t') := fun ht' hlt =>
    call_agree hev hfr ht' ⟨by omega, hdl, hdp⟩ (meas_size Q hlt) (Nat.le_of_lt (meas_size Q hlt))
  /- A read of a member of rank below `ρ`, capped at the arguments of the frame's instance. -/
  have below : ∀ {r : Nat}, r < ρ →
      Q.meas r ℓi ηi (Q.W - 1) < Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size := fun hr =>
    meas_rank Q hr hi.lev hi.eta (by omega)
  have bandle : ∀ {r : Nat}, r < ρ → Q.band r ≤ Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size :=
    fun hr => band_le Q hr
  have belowA : ∀ {r s : Nat}, r < ρ → s < Q.W →
      Q.meas r 0 (Q.hgt fr.inst.path) s < Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size :=
    fun hr hs => meas_rank Q hr (by unfold Cfg.lev; omega) hh hs
  have hμ : 1 ≤ Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size := by
    have := Term.size_pos t; unfold Cfg.meas; omega
  cases ht with
  | lit =>
    rename_i l
    cases l with
    | bool b => exact ⟨rfl, ValR.bool⟩
    | scalar s => exact ⟨rfl, ValR.scalar⟩
  | veto => exact agree_veto (by simp)
  | @param _ _ _ _ d i dd pd hdd hpd hlt =>
    simp only [step]
    apply member_agree
    intro dd' hdef hdd'
    rw [hdd] at hdd'
    cases hdd'
    subst hdef
    simp only [hpd]
    exact (paramA_agree hR hσ hev hi hdd hpd (Nat.le_of_lt (below hlt))).mono
      (Nat.le_of_lt (below hlt))
  | @result _ _ _ _ d i dd r hdd hr hlt =>
    simp only [step]
    apply member_agree
    intro dd' hdef hdd'
    rw [hdd] at hdd'
    cases hdd'
    subst hdef
    simp only [hr]
    obtain ⟨hb, hs'⟩ := hR.results _ dd i r hdd hr
    have hm := belowA (s := r.body.size) hlt (by omega)
    exact call_agree (ℓ := 0) (c := Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.result fr.inst.def_ i).size)
      hev (instFrame_R hR hi hdd) hb
      ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ h => by cases h⟩
      (by simp only [instFrame_inst]; exact hm) (by simp only [instFrame_inst]; omega)
  | @rows _ _ _ _ d i dd pd hdd hpd hlt =>
    simp only [step]
    apply member_agree
    intro dd' hdef hdd'
    rw [hdd] at hdd'
    cases hdd'
    subst hdef
    simp only [hpd]
    split
    · rename_i rd hk
      exact (rowsA_agree hR hσ hev hi hdd hpd hk (Nat.le_of_lt (below hlt))).mono
        (Nat.le_of_lt (below hlt))
    · exact agree_bug
  | @bound _ _ _ _ b ρb _ row hb hlt =>
    simp only [step]
    split
    · rename_i e he
      exact (force_agree hR hev (hfr.binders b ρb _ row e hb he) (bandle hlt)).mono (bandle hlt)
    · exact agree_bug
  | @implicit _ _ _ _ g _ hg hlt =>
    simp only [step]
    split
    · rename_i e he
      exact (force_agree hR hev (hfr.env g e _ hg he) (bandle hlt)).mono (bandle hlt)
    · exact agree_bug
  | @project _ _ _ _ r f ds _ hr hfield =>
    simp only [step]
    have hsz : r.size < (Term.project r f).size := by simp only [Term.size]; omega
    obtain ⟨he, ho⟩ := sub hr hsz
    apply dependent_agree he ho.ne
    intro v hv
    rw [hv] at ho
    cases v with
    | inst i =>
      obtain ⟨⟨ℓ', η', lam', hi'⟩, hm⟩ := ValR.inst_elim ho
      simp only []
      split
      · rename_i dd hdd
        split
        · rename_i ft hft
          have hb := hfield _ hm dd ft hdd hft
          obtain ⟨ρ', rfl⟩ : ∃ ρ', ρ = ρ' + 1 := ⟨ρ - 1, by have := read_pos hft hb; omega⟩
          have hlt := meas_rank Q (ρ' := ρ') (ρ := ρ' + 1) (ℓ := ℓ) (η := Q.hgt fr.inst.path)
            (s := (Term.project r f).size) (s' := Q.W - 1) (Nat.lt_succ_self ρ') hi'.lev hi'.eta
            (by omega)
          exact read_agree hev hi' hdd hft hb hlt (Nat.le_of_lt hlt)
        · exact agree_bug
      · exact agree_bug
    | _ => exact agree_bug
  | @projectRow _ _ _ _ b f ρb ds _ hb hlt hfield =>
    have hrec := sub (Bnd.bound (α := α) (pt := pt) hb hlt) (by simp only [Term.size]; omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hev.2.2; omega⟩
    simp only [step]
    rw [← hrec.1]
    show Agree P Q _ ty
      (dependent (step P pr C σ (eval P pr C σ m) fr (.bound b))
        (restOf (step P pr C σ (eval P pr C σ m) fr (.bound b)) _))
      (dependent (step P pr C σ (eval P pr C σ m) fr (.bound b))
        (restOf (step P pr C σ (eval P pr C σ m) fr (.bound b)) _))
    simp only [step]
    split
    · rename_i e he
      have hrr := hfr.rows b ρb _ e hb he
      generalize hT : (Ty.inst ds : Ty K) = T at hrr
      cases hrr with
      | @mk _ rw ds' lr hm hrw hhl =>
      cases hT
      simp only [force]
      apply dependent_agree rfl (by simp [mk])
      intro v hv
      change Outcome.val (Value.inst rw) = Outcome.val v at hv
      cases hv
      simp only []
      split
      · rename_i dd hdd
        split
        · rename_i ft hft
          have hb' := hfield _ hm dd ft hdd hft
          have h1 := meas_hgt Q (ρ := ρ) (ℓ := ℓ) (s := (Term.project (.bound b : Term S) f).size)
            (s' := Q.W - 1) hhl (by omega)
          have h2 := meas_mono Q (Nat.le_refl ρ) (Nat.zero_le ℓ) (Nat.le_refl (Q.hgt rw.path))
            (Nat.le_refl (Q.W - 1))
          exact read_agree hev hrw hdd hft hb' (by omega) (by omega)
        · exact agree_bug
      · exact agree_bug
    · exact dependent_agree rfl (by simp [bugA, mk]) (fun v hv => by simp [bugA, mk] at hv)
  | @pass _ _ _ g R f _ hp hlt hfield =>
    have hpt := hdp g rfl
    have h2 : 2 ≤ Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.project (.implicit g : Term S) f).size := by
      show 2 ≤ Q.meas ρ ℓ (Q.hgt fr.inst.path) 2
      unfold Cfg.meas; omega
    have himpl : implTy P g = some (.inst [R]) := by
      obtain ⟨_, hn⟩ := passOf_root hp
      simp [implTy, hn]
    have hrec := sub (Bnd.implicit (α := α) (pt := some g) (Γ := Γ) himpl hlt)
      (by simp only [Term.size]; omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := hev.2.2; omega⟩
    simp only [step]
    rw [← hrec.1]
    show Agree P Q _ ty
      (dependent (step P pr C σ (eval P pr C σ (m + 1)) fr (.implicit g))
        (restOf (step P pr C σ (eval P pr C σ (m + 1)) fr (.implicit g)) _))
      (dependent (step P pr C σ (eval P pr C σ (m + 1)) fr (.implicit g))
        (restOf (step P pr C σ (eval P pr C σ (m + 1)) fr (.implicit g)) _))
    simp only [step]
    split
    · rename_i e he
      /- The outer binding evaluates to an instance of `R` at a level below `ℓ`. -/
      obtain ⟨Z, ℓZ, lZ, hZe, hZ, hZd, hℓZ⟩ := ptb_force hR hfr hp he hpt m
      rw [hZe]
      apply dependent_agree rfl (by simp [settled, mk])
      intro v hv
      change Outcome.val (Value.inst Z) = Outcome.val v at hv
      cases hv
      simp only []
      split
      · rename_i dd hdd
        split
        · rename_i ft hft
          rw [hZd] at hdd hft
          have hb' := hfield dd ft hdd hft
          rw [← hZd] at hdd hft
          have h1 := meas_lev Q (ρ := ρ) (η := Q.hgt fr.inst.path)
            (s := (Term.project (.implicit g : Term S) f).size) (η' := Q.L + 1) (s' := Q.W - 1) hℓZ
            (by omega) (by omega)
          exact read_agree hev hZ hdd hft hb' h1 (Nat.le_of_lt h1)
        · exact agree_bug
      · exact agree_bug
    · exact dependent_agree rfl (by simp [bugA, mk]) (fun v hv => by simp [bugA, mk] at hv)
  | @apply _ _ _ _ d name args provides ds hht hmem hargs hprov hpap =>
    simp only [step]
    obtain ⟨hZ, ds', hds, hm⟩ := applyInst_R hfr (Bnd.apply (ρ := ρ) hht hmem hargs hprov hpap)
      ⟨hdW, hdl, hdp⟩
    cases hds
    exact ⟨rfl, ValR.inst hZ hm⟩
  | @select _ _ _ _ key _ cands _ hk hc =>
    simp only [step]
    obtain ⟨he, ho⟩ := sub hk (by simp only [Term.size]; omega)
    apply dependent_agree he ho.ne
    intro v _
    cases v with
    | scalar instant =>
      apply selectA_agree cands none _ (by simp)
      intro p hp
      have := Term.sizeO_le hp
      exact sub (hc p hp) (by simp only [Term.size]; omega)
    | _ => exact agree_bug
  | @op _ _ _ _ o ts _ _ hts =>
    simp only [step]
    have hsub : ∀ x ∈ ts, eval P pr C σ n fr x = ev' fr x ∧
        (eval P pr C σ n fr x).outcome ≠ .veto .outOfFuel := by
      intro x hx
      have := Term.sizeL_le hx
      obtain ⟨h1, h2⟩ := sub (hts x hx) (by simp only [Term.size]; omega)
      exact ⟨h1, h2.ne⟩
    exact strict_agree (fun x hx => (hsub x hx).1) (fun x hx => (hsub x hx).2)
      (fun vs _ => primOutcome_R (apply_R hflat o vs))
  | @and _ _ _ _ ts _ hts =>
    simp only [step]
    have hsub : ∀ x ∈ ts, Agree P Q (Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.and ts).size) _
        (eval P pr C σ n fr x) (ev' fr x) :=
      fun x hx => sub (hts x hx) (by have := Term.sizeL_le hx; simp only [Term.size]; omega)
    exact junction_agree false (fun x hx => (hsub x hx).1) (fun x hx => (hsub x hx).2)
  | @or _ _ _ _ ts _ hts =>
    simp only [step]
    have hsub : ∀ x ∈ ts, Agree P Q (Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.or ts).size) _
        (eval P pr C σ n fr x) (ev' fr x) :=
      fun x hx => sub (hts x hx) (by have := Term.sizeL_le hx; simp only [Term.size]; omega)
    exact junction_agree true (fun x hx => (hsub x hx).1) (fun x hx => (hsub x hx).2)
  | @choose _ _ _ _ d bs _ _ hd' hc hb =>
    simp only [step]
    apply choose_agree (eval P pr C σ n fr) (ev' fr) bs
    · intro p hp
      have := Term.sizeT_le hp
      obtain ⟨h1, h2⟩ := sub (hc p hp) (by simp only [Term.size]; omega)
      exact ⟨h1, h2.ne, sub (hb p hp) (by simp only [Term.size]; omega)⟩
    · exact sub hd' (by simp only [Term.size]; omega)
  | @isVeto _ _ _ _ t' _ _ h =>
    simp only [step]
    obtain ⟨he, _⟩ := sub h (by simp only [Term.size]; omega)
    exact ⟨by rw [he], ValR.bool⟩
  | @listLit _ _ _ _ ts _ hts =>
    simp only [step]
    refine ⟨rfl, ValR.list ?_⟩
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have := Term.sizeL_le hx
    have hsz : x.size < (Term.listLit ts).size := by simp only [Term.size]; omega
    exact LazyR.eval hfr (hts x hx) ⟨by omega, hdl, hdp⟩ (meas_size Q hsz)
  | emptyList => exact ⟨rfl, ValR.nil⟩
  | @map _ _ _ _ ρl l b body _ _ hρ hl hbd =>
    simp only [step]
    have hsz : (Term.map l b body).size = l.size + body.size + 1 := rfl
    have hm := meas_rank Q (ρ' := ρl) (ℓ' := ℓ) (η' := Q.hgt fr.inst.path) (s' := l.size)
      (ℓ := ℓ) (η := Q.hgt fr.inst.path) (s := (Term.map l b body).size) hρ hdl hh (by omega)
    apply listOp_agree hev hfr hl ⟨by omega, hdl, hdp⟩ hm
    intro es name _ hes hv
    refine ⟨rfl, ValR.list ?_⟩
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    have hfr' := elementFrames_R hfr
      (fun e he => (hes e he).mono (Nat.le_of_lt (meas_lt_band Q hdl hh (by omega))))
      (fun hr e he => rowList_elems hR hσ hfr hr hl (by have := hev.2.2; omega) hv e he) f hf
    have hinst := elementFrames_inst hf
    exact LazyR.eval hfr' hbd ⟨by simp [RCtx.push]; omega, hdl, hdp⟩
      (by rw [hinst]; exact meas_size Q (by omega))
  | @fold _ _ _ _ ρl k l b body zero _ _ hρ hl hbd =>
    simp only [step]
    have hsz : (Term.fold k l b body zero).size = l.size + body.size + 1 := rfl
    have hm := meas_rank Q (ρ' := ρl) (ℓ' := ℓ) (η' := Q.hgt fr.inst.path) (s' := l.size)
      (ℓ := ℓ) (η := Q.hgt fr.inst.path) (s := (Term.fold k l b body zero).size) hρ hdl hh
      (by omega)
    apply listOp_agree hev hfr hl ⟨by omega, hdl, hdp⟩ hm
    intro es name _ hes hv
    have hfrs := elementFrames_R (name := name) (b := b) hfr
      (fun e he => (hes e he).mono (Nat.le_of_lt (meas_lt_band Q hdl hh (by omega))))
      (fun hr e he => rowList_elems hR hσ hfr hr hl (by have := hev.2.2; omega) hv e he)
    have hbody : ∀ f ∈ elementFrames fr name b es,
        Agree P Q (Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.fold k l b body zero).size) ty
          (eval P pr C σ n f body) (ev' f body) := by
      intro f hf
      have hinst := elementFrames_inst hf
      exact call_agree hev (hfrs f hf) hbd ⟨by simp [RCtx.push]; omega, hdl, hdp⟩
        (by rw [hinst]; exact meas_size Q (by omega))
        (by rw [hinst]; exact Nat.le_of_lt (meas_size Q (by omega)))
    cases k with
    | count => exact ⟨rfl, ValR.scalar⟩
    | any => exact junction_agree true (fun f hf => (hbody f hf).1) (fun f hf => (hbody f hf).2)
    | all => exact junction_agree false (fun f hf => (hbody f hf).1) (fun f hf => (hbody f hf).2)
    | _ =>
      exact strict_agree (fun f hf => (hbody f hf).1) (fun f hf => (hbody f hf).2.ne)
        (fun vs hvs => accumulate_R hflat _ zero vs (vals_of_map hvs (fun a ha v hv => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
          have := (hbody f hf).2
          rw [hv] at this
          exact this)))
  | @foldCount _ _ _ _ ρl l b body zero _ _ _ hρ hl _ =>
    simp only [step]
    have hsz : (Term.fold FoldKind.count l b body zero).size = l.size + body.size + 1 := rfl
    have hm := meas_rank Q (ρ' := ρl) (ℓ' := ℓ) (η' := Q.hgt fr.inst.path) (s' := l.size)
      (ℓ := ℓ) (η := Q.hgt fr.inst.path) (s := (Term.fold FoldKind.count l b body zero).size)
      hρ hdl hh (by omega)
    apply listOp_agree hev hfr hl ⟨by omega, hdl, hdp⟩ hm
    intro es name _ _ _
    exact ⟨rfl, ValR.scalar⟩
  | @filter _ _ _ _ ρl l b body te tb hρ hl hbd =>
    simp only [step]
    have hsz : (Term.filter l b body).size = l.size + body.size + 1 := rfl
    have hm := meas_rank Q (ρ' := ρl) (ℓ' := ℓ) (η' := Q.hgt fr.inst.path) (s' := l.size)
      (ℓ := ℓ) (η := Q.hgt fr.inst.path) (s := (Term.filter l b body).size) hρ hdl hh (by omega)
    apply listOp_agree hev hfr hl ⟨by omega, hdl, hdp⟩ hm
    intro es name _ hes hv
    have hfrs := elementFrames_R (name := name) (b := b) hfr
      (fun e he => (hes e he).mono (Nat.le_of_lt (meas_lt_band Q hdl hh (by omega))))
      (fun hr e he => rowList_elems hR hσ hfr hr hl (by have := hev.2.2; omega) hv e he)
    have hbody : ∀ f ∈ elementFrames fr name b es,
        Agree P Q (Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.filter l b body).size) tb
          (eval P pr C σ n f body) (ev' f body) := by
      intro f hf
      have hinst := elementFrames_inst hf
      exact call_agree hev (hfrs f hf) hbd ⟨by simp [RCtx.push]; omega, hdl, hdp⟩
        (by rw [hinst]; exact meas_size Q (by omega))
        (by rw [hinst]; exact Nat.le_of_lt (meas_size Q (by omega)))
    refine strict_agree (fun f hf => (hbody f hf).1) (fun f hf => (hbody f hf).2.ne) ?_
    intro keep _
    refine ValR.list ?_
    intro x hx
    obtain ⟨⟨e, kv⟩, hp, hf⟩ := List.mem_filterMap.1 hx
    have hex : e = x := by
      simp only at hf
      split at hf
      · cases hf; rfl
      · cases hf
    subst hex
    exact (hes _ (List.of_mem_zip hp).1).mono (Nat.le_of_lt hm)
  | @sort _ _ _ _ ρl l b body desc te tb hρ hl hbd =>
    simp only [step]
    have hsz : (Term.sort l b body desc).size = l.size + body.size + 1 := rfl
    have hm := meas_rank Q (ρ' := ρl) (ℓ' := ℓ) (η' := Q.hgt fr.inst.path) (s' := l.size)
      (ℓ := ℓ) (η := Q.hgt fr.inst.path) (s := (Term.sort l b body desc).size) hρ hdl hh
      (by omega)
    apply listOp_agree hev hfr hl ⟨by omega, hdl, hdp⟩ hm
    intro es name _ hes hv
    have hfrs := elementFrames_R (name := name) (b := b) hfr
      (fun e he => (hes e he).mono (Nat.le_of_lt (meas_lt_band Q hdl hh (by omega))))
      (fun hr e he => rowList_elems hR hσ hfr hr hl (by have := hev.2.2; omega) hv e he)
    have hbody : ∀ f ∈ elementFrames fr name b es,
        Agree P Q (Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.sort l b body desc).size) tb
          (eval P pr C σ n f body) (ev' f body) := by
      intro f hf
      have hinst := elementFrames_inst hf
      exact call_agree hev (hfrs f hf) hbd ⟨by simp [RCtx.push]; omega, hdl, hdp⟩
        (by rw [hinst]; exact meas_size Q (by omega))
        (by rw [hinst]; exact Nat.le_of_lt (meas_size Q (by omega)))
    refine strict_agree (fun f hf => (hbody f hf).1) (fun f hf => (hbody f hf).2.ne) ?_
    intro keys _
    unfold sortOutcome
    dsimp only
    split
    · refine ValR.list ?_
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (hes _ (List.of_mem_zip (List.mem_mergeSort.1 hp)).1).mono (Nat.le_of_lt hm)
    · exact outR_veto (by simp)
  | @find _ _ _ _ ρl l b body _ _ hρ hl hbd =>
    simp only [step]
    have hsz : (Term.find l b body).size = l.size + body.size + 1 := rfl
    have hm := meas_rank Q (ρ' := ρl) (ℓ' := ℓ) (η' := Q.hgt fr.inst.path) (s' := l.size)
      (ℓ := ℓ) (η := Q.hgt fr.inst.path) (s := (Term.find l b body).size) hρ hdl hh (by omega)
    apply listOp_agree hev hfr hl ⟨by omega, hdl, hdp⟩ hm
    intro es name _ hes hv
    have hfrs := elementFrames_R (name := name) (b := b) hfr
      (fun e he => (hes e he).mono (Nat.le_of_lt (meas_lt_band Q hdl hh (by omega))))
      (fun hr e he => rowList_elems hR hσ hfr hr hl (by have := hev.2.2; omega) hv e he)
    apply findA_agree
    intro p hp
    have hp' := List.of_mem_zip hp
    have hinst := elementFrames_inst hp'.2
    obtain ⟨h1, h2⟩ := call_agree (c := Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.find l b body).size)
      hev (hfrs _ hp'.2) hbd ⟨by simp [RCtx.push]; omega, hdl, hdp⟩
      (by rw [hinst]; exact meas_size Q (by omega))
      (by rw [hinst]; exact Nat.le_of_lt (meas_size Q (by omega)))
    exact ⟨h1, h2.ne, (force_agree hR hev (hes _ hp'.1) (Nat.le_of_lt hm)).mono (Nat.le_of_lt hm)⟩
  | @first _ _ _ _ l _ hl =>
    simp only [step]
    obtain ⟨he, ho⟩ := sub hl (by simp only [Term.size]; omega)
    apply dependent_agree he ho.ne
    intro v hv
    rw [hv] at ho
    cases v with
    | list es =>
      cases es with
      | cons e _ =>
        exact force_agree hR hev (ValR.elems ho e List.mem_cons_self) (Nat.le_refl _)
      | nil => exact agree_veto (by simp)
    | _ => exact agree_bug
  | @last _ _ _ _ l _ hl =>
    simp only [step]
    obtain ⟨he, ho⟩ := sub hl (by simp only [Term.size]; omega)
    apply dependent_agree he ho.ne
    intro v hv
    rw [hv] at ho
    cases v with
    | list es =>
      simp only []
      split
      · rename_i e he'
        exact force_agree hR hev (ValR.elems ho e (List.mem_of_getLast? he')) (Nat.le_refl _)
      · exact agree_veto (by simp)
    | _ => exact agree_bug
  | @top _ _ _ _ l c _ _ hl hc =>
    simp only [step]
    have h1 := sub hl (by simp only [Term.size]; omega)
    have h2 := sub hc (by simp only [Term.size]; omega)
    apply strict_agree (xs := [l, c])
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h1.1
      · exact h2.1
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h1.2.ne
      · exact h2.2.ne
    · intro vs hvs
      rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hvs
      have ho := h1.2
      rw [hvs.1] at ho
      simp only [topOutcome]
      split
      · rename_i es c' heq
        simp only [List.cons.injEq] at heq
        obtain ⟨rfl, -⟩ := heq
        split
        · exact ValR.list (fun e he => ValR.elems ho e (List.mem_of_mem_take he))
        · exact outR_veto (by simp)
      · exact outR_veto (by simp)
  | @append _ _ _ _ l r _ hl hr =>
    simp only [step]
    have h1 := sub hl (by simp only [Term.size]; omega)
    have h2 := sub hr (by simp only [Term.size]; omega)
    apply strict_agree (xs := [l, r])
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h1.1
      · exact h2.1
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h1.2.ne
      · exact h2.2.ne
    · intro vs hvs
      rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hvs
      have ho1 := h1.2
      have ho2 := h2.2
      rw [hvs.1] at ho1
      rw [hvs.2] at ho2
      simp only [appendOutcome]
      split
      · rename_i a b' heq
        simp only [List.cons.injEq] at heq
        obtain ⟨rfl, rfl, -⟩ := heq
        refine ValR.list ?_
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact ValR.elems ho1 e he
        · exact ValR.elems ho2 e he
      · exact outR_veto (by simp)
  | @measLit _ _ _ _ m F u own owner _ ds hsc hown =>
    simp only [step]
    have hc : ∀ fam t, P.families[F]? = some fam → fam.units[u]? = some (.term t) →
        Q.band (Q.rank (.scale F u)) ≤ Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.measLit m F u own owner).size :=
      fun fam t hfam ht => bandle (hsc fam t hfam ht)
    unfold ownerA
    split
    · exact sizedA_agree hR hev (fun i h => by cases h) hc
    · exact sizedA_agree hR hev (fun i h => by obtain rfl := Option.some_inj.1 h; exact ⟨_, _, _, hi⟩) hc
    · split
      · rename_i t
        have hsz : t.size < (Term.measLit m F u .term (some t)).size := by
          simp only [Term.size, Term.sizeP]; omega
        obtain ⟨he, ho⟩ := sub (hown t rfl) hsz
        apply dependent_agree he ho.ne
        intro v hv
        rw [hv] at ho
        cases v with
        | inst i' =>
          obtain ⟨⟨_, _, _, hi'⟩, _⟩ := ValR.inst_elim ho
          exact sizedA_agree hR hev (fun x h => by obtain rfl := Option.some_inj.1 h; exact ⟨_, _, _, hi'⟩) hc
        | _ => exact agree_bug
      · exact agree_bug
    · exact agree_bug
  | @conv _ _ _ _ e F u toNum ty' _ he hsc =>
    simp only [step]
    have hsz : e.size < (Term.conv e F u toNum).size := by simp only [Term.size]; omega
    obtain ⟨hae, ho⟩ := sub he hsz
    apply dependent_agree hae ho.ne
    intro v hv
    rw [hv] at ho
    exact convA_agree hR hev ho (fun fam t hfam ht => bandle (hsc fam t hfam ht))
  | @mop _ _ _ _ o ts res owner _ ds tys hts hown =>
    simp only [step]
    have hsub : ∀ x ∈ ts, eval P pr C σ n fr x = ev' fr x ∧
        OutR P Q (Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.mop o ts res owner).size)
          (eval P pr C σ n fr x).outcome (tys x) := by
      intro x hx
      have := Term.sizeL_le hx
      exact sub (hts x hx) (by simp only [Term.size]; omega)
    have hvals : ∀ (w : Option (Inst S)), (∀ i, w = some i → ∃ ℓ η lam, InstR P Q i ℓ η lam) →
        Agree P Q (Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.mop o ts res owner).size) ty
          (strict (ts.map (eval P pr C σ n fr)) (mopOutcome pr o res w))
          (strict (ts.map (ev' fr)) (mopOutcome pr o res w)) := by
      intro w hw
      apply strict_agree (fun x hx => (hsub x hx).1) (fun x hx => (hsub x hx).2.ne)
      intro vs hvs
      refine mopOutcome_R hflat (vals_of_map hvs (fun a ha v hv => ?_)) hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      have := (hsub x hx).2
      rw [hv] at this
      exact ⟨_, this⟩
    split
    · rename_i F' u' own
      unfold ownerA
      split
      · exact hvals none (fun i h => by cases h)
      · exact hvals (some fr.inst) (fun i h => by obtain rfl := Option.some_inj.1 h; exact ⟨_, _, _, hi⟩)
      · split
        · rename_i t
          have hsz : t.size < (Term.mop o ts (.fresh F' u' .term) (some t)).size := by
            simp only [Term.size, Term.sizeP]; omega
          obtain ⟨he, ho⟩ := sub (hown t rfl) hsz
          apply dependent_agree he ho.ne
          intro v hv
          rw [hv] at ho
          cases v with
          | inst i' =>
            obtain ⟨⟨_, _, _, hi'⟩, _⟩ := ValR.inst_elim ho
            exact hvals (some i') (fun x h => by obtain rfl := Option.some_inj.1 h; exact ⟨_, _, _, hi'⟩)
          | _ => exact agree_bug
        · exact agree_bug
      · exact agree_bug
    · exact hvals none (fun i h => by cases h)
  | @mfold _ _ _ _ ρl k l b body res zero te tb _ hρ hl hbd hz =>
    simp only [step]
    have hsz : (Term.mfold k l b body res zero).size = l.size + body.size + Term.sizeP zero + 1 := rfl
    have hm := meas_rank Q (ρ' := ρl) (ℓ' := ℓ) (η' := Q.hgt fr.inst.path) (s' := l.size)
      (ℓ := ℓ) (η := Q.hgt fr.inst.path) (s := (Term.mfold k l b body res zero).size) hρ hdl hh
      (by omega)
    apply listOp_agree hev hfr hl ⟨by omega, hdl, hdp⟩ hm
    intro es name _ hes hv
    have hfrs := elementFrames_R (name := name) (b := b) hfr
      (fun e he => (hes e he).mono (Nat.le_of_lt (meas_lt_band Q hdl hh (by omega))))
      (fun hr e he => rowList_elems hR hσ hfr hr hl (by have := hev.2.2; omega) hv e he)
    have hbody : ∀ f ∈ elementFrames fr name b es,
        Agree P Q (Q.meas ρ ℓ (Q.hgt fr.inst.path) (Term.mfold k l b body res zero).size) tb
          (eval P pr C σ n f body) (ev' f body) := by
      intro f hf
      have hinst := elementFrames_inst hf
      exact call_agree hev (hfrs f hf) hbd ⟨by simp [RCtx.push]; omega, hdl, hdp⟩
        (by rw [hinst]; exact meas_size Q (by omega))
        (by rw [hinst]; exact Nat.le_of_lt (meas_size Q (by omega)))
    cases es with
    | nil =>
      cases zero with
      | none => cases k <;> first | exact agree_bug | exact agree_veto (by simp)
      | some z =>
        cases k
        case sum => exact sub (hz z rfl) (by simp only [Term.size, Term.sizeP]; omega)
        all_goals exact agree_veto (by simp)
    | cons e es =>
      dsimp only
      apply strict_agree (fun f hf => (hbody f hf).1) (fun f hf => (hbody f hf).2.ne)
      intro vs hvs
      exact mfoldOutcome_R (vals_of_map hvs (fun a ha v hv => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
        have := (hbody f hf).2
        rw [hv] at this
        exact this))

/-- A read of a field of a ranked instance, in the instance's own frame, demands only
smaller measures: the parameter's argument, request value, default and bounds, or the
result's body. -/
theorem read_good (hR : Ranked P Q) (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L)
    {i : Inst S} {ℓ η lam : Nat} {dd : Def S K} {f : String} {ft : Term S} {ρ : Nat} {ty : Ty K}
    (hi : InstR P Q i ℓ η lam) (hd : P.defs[i.def_]? = some dd)
    (hf : fieldTerm dd f i.def_ = some ft) (hb : Bnd P Q 0 none [] (ρ + 1) ft ty)
    (hev : GoodEv P Q pr C σ (Q.meas ρ ℓ η (Q.W - 1)) n ev') :
    Agree P Q (Q.meas ρ ℓ η (Q.W - 1)) ty (step P pr C σ (eval P pr C σ n) (instFrame i dd) ft)
      (step P pr C σ ev' (instFrame i dd) ft) := by
  rcases fieldTerm_shape hf with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · cases hb with
    | @param _ _ _ _ _ _ dd' pd hdd hpd hlt =>
      rw [hd] at hdd
      cases hdd
      simp only [step]
      apply member_agree
      intro dd' hdef hdd'
      rw [hd] at hdd'
      cases hdd'
      simp only [instFrame_inst, hpd]
      have hle := meas_mono Q (Nat.le_of_lt_succ hlt) (Nat.le_refl ℓ) (Nat.le_refl η)
        (Nat.le_refl (Q.W - 1))
      exact (paramA_agree hR hσ hev hi hd hpd hle).mono hle
  · cases hb with
    | @result _ _ _ _ _ _ dd' r hdd hr hlt =>
      rw [hd] at hdd
      cases hdd
      simp only [step]
      apply member_agree
      intro dd' hdef hdd'
      rw [hd] at hdd'
      cases hdd'
      simp only [instFrame_inst, hr]
      obtain ⟨hbd, hs⟩ := hR.results _ dd j r hd hr
      have h1 := meas_mono Q (Nat.le_of_lt_succ hlt) (Nat.zero_le ℓ) hi.hgt_le
        (Nat.le_refl r.body.size)
      have h2 := meas_size Q (ρ := ρ) (ℓ := ℓ) (η := η) (s := Q.W - 1) (s' := r.body.size)
        (by omega)
      exact call_agree (ℓ := 0) (c := Q.meas ρ ℓ η (Q.W - 1)) hev (instFrame_R hR hi hd) hbd
        ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ h => by cases h⟩
        (by simp only [instFrame_inst]; omega) (by simp only [instFrame_inst]; omega)

end Step

/-! ## Theorem 2 -/

section Main

variable (P : Program S K) (Q : Cfg) (pr : Prim S K) (C : Ctx S)

/-- Fuel above a demand's measure suffices: any two such fuels give the same analysis,
whose outcome is ranked. -/
theorem eval_good (hR : Ranked P Q) (hflat : PrimFlat pr) (σ : Request S)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) : ∀ k,
    (∀ (fr : Frame S) (Γ : RCtx K) (α lam : Nat) (pt : Option Nat) (ρ ℓ : Nat) (t : Term S)
      (ty : Ty K), FrameR P Q fr Γ α lam → Bnd P Q α pt Γ ρ t ty → DemOK Q Γ lam pt ℓ t →
      Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size = k → ∀ n m, k < n → k < m →
      Agree P Q k ty (eval P pr C σ n fr t) (eval P pr C σ m fr t)) ∧
    (∀ (i : Inst S) (ℓ η lam : Nat) (dd : Def S K) (f : String) (ft : Term S) (ρ : Nat)
      (ty : Ty K), InstR P Q i ℓ η lam → P.defs[i.def_]? = some dd →
      fieldTerm dd f i.def_ = some ft → Bnd P Q 0 none [] (ρ + 1) ft ty →
      Q.meas ρ ℓ η (Q.W - 1) = k → ∀ n m, k < n → k < m →
      Agree P Q k ty (eval P pr C σ n (instFrame i dd) ft) (eval P pr C σ m (instFrame i dd) ft)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hgood : ∀ n m, k ≤ n → k ≤ m → GoodEv P Q pr C σ k n (eval P pr C σ m) := by
      intro n m hn hm
      refine ⟨?_, ?_, hn⟩
      · intro fr Γ α lam pt ρ ℓ t ty hfr ht hd hlt
        exact (ih _ hlt).1 fr Γ α lam pt ρ ℓ t ty hfr ht hd rfl n m (by omega) (by omega)
      · intro i ℓ η lam dd f ft ρ ty hi hd hf hb hlt
        exact (ih _ hlt).2 i ℓ η lam dd f ft ρ ty hi hd hf hb rfl n m (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · intro fr Γ α lam pt ρ ℓ t ty hfr ht hd hk n m hn hm
      subst hk
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact step_good hR hflat hσ hfr ht hd (hgood n m (by omega) (by omega))
    · intro i ℓ η lam dd f ft ρ ty hi hd hf hb hk n m hn hm
      subst hk
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact read_good hR hσ hi hd hf hb (hgood n m (by omega) (by omega))

/-- Termination (theorem 2 of `CORE.md`): in a ranked program with primitives that return
booleans and scalars, under every request whose rows lie at most `L` segments deep, every
ranked term evaluated in a ranked frame has the fuel bound `B = meas + 1`: every fuel
`n ≥ B` gives the same analysis as `B`, and its outcome is not `veto outOfFuel`. -/
theorem termination (hR : Ranked P Q) (hflat : PrimFlat pr) (σ : Request S)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L)
    {fr : Frame S} {Γ : RCtx K} {α lam : Nat} {pt : Option Nat} {ρ ℓ : Nat} {t : Term S}
    {ty : Ty K} (hfr : FrameR P Q fr Γ α lam) (ht : Bnd P Q α pt Γ ρ t ty)
    (hd : DemOK Q Γ lam pt ℓ t) :
    ∀ n, Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size + 1 ≤ n →
      eval P pr C σ n fr t = eval P pr C σ (Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size + 1) fr t ∧
        (eval P pr C σ n fr t).outcome ≠ .veto .outOfFuel := by
  intro n hn
  obtain ⟨he, ho⟩ := (eval_good P Q pr C hR hflat σ hσ _).1 fr Γ α lam pt ρ ℓ t ty hfr ht hd rfl
    n (Q.meas ρ ℓ (Q.hgt fr.inst.path) t.size + 1) (by omega) (by omega)
  exact ⟨he, ho.ne⟩

/-- The frame the root's results are evaluated in (`evaluate`) is ranked. -/
theorem rootFrame_R (hR : Ranked P Q) {d : Def S K} (hd : P.defs[C.root]? = some d) :
    FrameR P Q (instFrame (rootInst P pr C) d) [] (Q.ht C.root) 1 :=
  instFrame_R hR (rootInst_R hR pr C) hd

theorem le_sum_of_mem {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- The root's results terminate (`evaluate`): for every request whose rows lie at most
`L` segments deep, there is a fuel `B` such that every fuel `n ≥ B` gives the same
results as `B`, and none of them vetoes with `outOfFuel`. -/
theorem evaluate_terminates (hR : Ranked P Q) (hflat : PrimFlat pr) (σ : Request S)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ Q.L) :
    ∃ B, ∀ n, B ≤ n → evaluate P pr C σ n = evaluate P pr C σ B ∧
      ∀ rs, evaluate P pr C σ n = some rs → ∀ p ∈ rs, p.2.outcome ≠ .veto .outOfFuel := by
  cases hd : P.defs[C.root]? with
  | none => exact ⟨0, fun n _ => ⟨by simp [evaluate, hd], fun rs h => by simp [evaluate, hd] at h⟩⟩
  | some d =>
    let bound : ResultDecl S K × Nat → Nat := fun p =>
      Q.meas (Q.rank (.result C.root p.2)) 0 (Q.hgt []) p.1.body.size + 1
    refine ⟨(d.results.zipIdx.map bound).sum, fun n hn => ?_⟩
    have hfr := rootFrame_R P Q pr C hR hd
    have key : ∀ r ∈ d.results, ∀ m, (d.results.zipIdx.map bound).sum ≤ m →
        eval P pr C σ m (instFrame (rootInst P pr C) d) r.body =
          eval P pr C σ (d.results.zipIdx.map bound).sum (instFrame (rootInst P pr C) d) r.body ∧
        (eval P pr C σ m (instFrame (rootInst P pr C) d) r.body).outcome ≠ .veto .outOfFuel := by
      intro r hr m hm
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
      obtain ⟨hb, hs⟩ := hR.results C.root d i r hd hi
      have hdm : DemOK Q ([] : RCtx K) 1 none 0 r.body :=
        ⟨by simp; omega, by unfold Cfg.lev; omega, fun _ h => by cases h⟩
      have hle : Q.meas (Q.rank (.result C.root i)) 0 (Q.hgt []) r.body.size + 1 ≤
          (d.results.zipIdx.map bound).sum :=
        le_sum_of_mem (List.mem_map.2 ⟨(r, i), List.mem_zipIdx_iff_getElem?.2 hi, rfl⟩)
      have t1 := termination P Q pr C hR hflat σ hσ hfr hb hdm m (by exact Nat.le_trans hle hm)
      have t2 := termination P Q pr C hR hflat σ hσ hfr hb hdm _ hle
      exact ⟨t1.1.trans t2.1.symm, t1.2⟩
    refine ⟨?_, ?_⟩
    · simp only [evaluate, hd, Option.map_some, Option.some.injEq]
      apply List.map_congr_left
      intro r hr
      rw [(key r hr n hn).1]
    · intro rs h p hp
      simp only [evaluate, hd, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      exact (key r hr n hn).2

end Main


/-! ## Ranked programs

The hypotheses of `termination` are satisfiable, also for the two kinds of reads that do
not lower the rank. -/

section Example

/-- Recursion over rows: a part's cost is its own cost plus the costs of its components,
which are rows of the same definition. Ranks `components ↦ 0`, `own ↦ 0`, `cost ↦ 2`;
the row list is bounded by `1`, and a component's `cost` is read at rank `2`. -/
def partProgram : Program Nat Unit where
  defs := [
    { name := "part",
      params := [
        { name := "components", kind := .rows 0, ty := .list (.inst [0]), default := none,
          preds := [] },
        { name := "own", kind := .scalar, ty := .scalar (), default := none, preds := [] }],
      results := [
        { name := "cost",
          ty := .scalar (),
          body := .op .add [.param 0 1,
            .fold .sum (.rows 0 0) 0 (.project (.bound 0) "cost") none] }],
      providers := [] }]
  implicits := []
  binders := ["component"]

def partCfg : Cfg where
  rank
    | .result _ _ => 2
    | _ => 0
  ht _ := 0
  W := 8
  L := 4
  N := 0

example : Ranked partProgram partCfg where
  heights := fun _ => Nat.le_refl 0
  defaults := by
    intro d dd i pd t hd hp ht
    rcases d with _ | d <;> simp [partProgram] at hd <;> subst hd <;>
      rcases i with _ | _ | i <;> simp at hp <;> subst hp <;> simp at ht
  bounds := by
    intro d dd i pd t hd hp ht
    rcases d with _ | d <;> simp [partProgram] at hd <;> subst hd <;>
      rcases i with _ | _ | i <;> simp at hp <;> subst hp <;> simp at ht
  results := by
    intro d dd i r hd hr
    rcases d with _ | d <;> simp [partProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hr <;> subst hr
    refine ⟨Bnd.op (tys := fun _ => .scalar ()) ?_, by decide⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact @Bnd.param _ _ partProgram partCfg 0 none [] 2 0 1 _ _ rfl rfl (by decide)
    · refine Bnd.fold (ρl := 1) (te := .inst [0]) (by decide)
        (@Bnd.rows _ _ partProgram partCfg 0 none [] 1 0 0 _ _ rfl rfl (by decide)) ?_
      refine Bnd.projectRow (ρb := 1) (ds := [0]) (by simp [RCtx.push, rowList, partProgram, lookup])
        (by decide) ?_
      intro d hd dd ft hdd hft
      simp only [List.mem_singleton] at hd
      subst hd
      simp [partProgram] at hdd
      subst hdd
      simp [fieldTerm] at hft
      subst hft
      exact @Bnd.result _ _ partProgram partCfg 0 none [] 3 0 0 _ _ rfl rfl (by decide)
  providers := by
    intro d dd g t ty hd hm
    rcases d with _ | d <;> simp [partProgram] at hd <;> subst hd <;> simp at hm
  globals := by
    intro g t ty h
    simp [partProgram] at h
  rows := by
    intro d dd i pd rd hd hp hk
    rcases d with _ | d <;> simp [partProgram] at hd <;> subst hd <;>
      rcases i with _ | _ | i <;> simp at hp <;> subst hp <;> simp at hk
    subst hk
    exact ⟨[0], rfl, List.mem_singleton_self 0⟩
  scales := by intro F fam u t h; simp [partProgram] at h
  origins := by
    intro d dd i pd t hd hp ho
    rcases d with _ | d <;> simp [partProgram] at hd <;> subst hd <;>
      rcases i with _ | _ | i <;> simp at hp <;> subst hp <;> simp at ho
  measParams := by
    intro d dd i pd F s fam u t hd hp hty hfam
    simp [partProgram] at hfam

/-- Pass-through of a global: the global `?g` of definition `R` (parameter `h`) is
provided by the root as `R(h = (?g).h)`, passing the outer binding's field through, and
the root's result reads `(?g).h`. Ranks `?g ↦ 0`, `R.h ↦ 1`, `r ↦ 2`; the root has
height `1`, `R` height `0`. -/
def passProgram : Program Nat Unit where
  defs := [
    { name := "root",
      params := [],
      results := [{ name := "r", ty := .scalar (), body := .project (.implicit 0) "h" }],
      providers := [(0, .apply 1 "g" [(0, .project (.implicit 0) "h")] [])] },
    { name := "R",
      params := [{ name := "h", kind := .scalar, ty := .scalar (), default := none, preds := [] }],
      results := [],
      providers := [] }]
  implicits := [(.global (.apply 1 "g" [] []), .inst [1])]
  binders := []

def passCfg : Cfg where
  rank
    | .implicit _ => 0
    | .param _ _ => 1
    | .result _ _ => 2
    | .scale _ _ => 0
  ht
    | 0 => 1
    | _ => 0
  W := 8
  L := 0
  N := 1

theorem passOf_passProgram : passOf passProgram 0 = some 1 := by decide

example : Ranked passProgram passCfg where
  heights := by intro d; rcases d with _ | d <;> simp [passCfg]
  defaults := by
    intro d dd i pd t hd hp ht
    rcases d with _ | _ | d <;> simp [passProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ht
  bounds := by
    intro d dd i pd t hd hp ht
    rcases d with _ | _ | d <;> simp [passProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ht
  results := by
    intro d dd i r hd hr
    rcases d with _ | _ | d <;> simp [passProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hr <;> subst hr
    refine ⟨Bnd.project (ds := [1]) (Bnd.implicit (by simp [implTy, passProgram]) (by decide))
      ?_, by decide⟩
    intro d hd dd ft hdd hft
    simp only [List.mem_singleton] at hd
    subst hd
    simp [passProgram] at hdd
    subst hdd
    simp [fieldTerm] at hft
    subst hft
    exact @Bnd.param _ _ passProgram passCfg 0 none [] 2 1 0 _ _ rfl rfl (by decide)
  providers := by
    intro d dd g t ty hd hm hg
    rcases d with _ | _ | d <;> simp [passProgram] at hd <;> subst hd <;> simp at hm
    obtain ⟨rfl, rfl⟩ := hm
    have hty : ty = .inst [1] := by simp [implTy, passProgram] at hg; exact hg.symm
    subst hty
    have hpt : ptOf passProgram 0 = some 0 := by simp [ptOf, passOf_passProgram]
    rw [hpt]
    refine ⟨⟨Bnd.apply (by decide) (List.mem_singleton_self 1) ?_ (by simp) (by simp), ?_⟩,
      by decide⟩
    · intro p hp dd pd hdd hpd
      simp only [List.mem_singleton] at hp
      subst hp
      simp [passProgram] at hdd
      subst hdd
      simp at hpd
      subst hpd
      refine Bnd.pass passOf_passProgram (by decide) ?_
      intro dd ft hdd hft
      simp [passProgram] at hdd
      subst hdd
      simp [fieldTerm] at hft
      subst hft
      exact @Bnd.param _ _ passProgram passCfg 0 none [] 2 1 0 _ _ rfl rfl (by decide)
    · intro R hR
      rw [passOf_passProgram] at hR
      cases hR
      exact ⟨_, _, _, rfl⟩
  globals := by
    intro g t ty h
    rcases g with _ | g <;> simp [passProgram] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Bnd.apply (by decide) (List.mem_singleton_self 1) (by simp) (by simp) (by simp),
      by decide⟩
  rows := by
    intro d dd i pd rd hd hp hk
    rcases d with _ | _ | d <;> simp [passProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at hk
  scales := by intro F fam u t h; simp [passProgram] at h
  origins := by
    intro d dd i pd t hd hp ho
    rcases d with _ | _ | d <;> simp [passProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ho
  measParams := by
    intro d dd i pd F s fam u t hd hp hty hfam
    simp [passProgram] at hfam

end Example

end LemmaCore
