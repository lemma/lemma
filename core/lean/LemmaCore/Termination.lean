import LemmaCore.Soundness

/-!
# Theorem 2: termination, as fuel adequacy

For a ranked program (`Ranked`) and primitives that return booleans and scalars
(`PrimFlat`), every ranked term (`Bnd`) evaluated in a ranked frame (`FrameR`) has a fuel
bound `B`: for every fuel `n ≥ B` and every request, `eval` returns the same analysis as
with fuel `B`, and its outcome is not `veto outOfFuel` (`termination`).
`evaluate_terminates` applies it to the results of the root.

The acyclic dependency graph of `CORE.md` 6.2 is represented by ranks: a function from
members (parameters, results and implicit parameters) to natural numbers that decreases
along every edge of the graph. A term is bounded by `ρ` when every member it reads has a
rank below `ρ`; `Ranked` states that every member's terms are bounded by its rank.

- `Term.size`: the size of a term, one per node.
- `Bnd`: the ranking judgment of terms. Because a projection reads a field of the
  definition its record is an instance of, the judgment tracks the instance types of
  terms, as the typing judgment does (scalar kinds are not tracked).
- `ValR`, `LazyR`, `InstR`, `FrameR`: the ranking of values, thunks, instances and frames.
  A thunk carries a cap: evaluating it has a measure below the cap.
- The measure of a term `t` bounded by `ρ` is `ρ * W + t.size`, where `W` bounds the size
  of every term of the program. Every evaluation `step` demands has a smaller measure
  (`step_good`), so fuel above the measure suffices (`eval_good`).

Structural recursion over rows (`CORE.md` 5.6) is not covered: rows of a definition
are instances of it, read through projection, so a definition that reaches itself has
no ranks. Its termination also needs the finiteness of the request.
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

/-- A ranking context: per element binder in scope, innermost last, the bound of its list
term and its element type. -/
abbrev RCtx (K : Type) := List (Nat × Nat × Ty K)

/-- The context of the element of a list operator with binder `b`, whose list term is
bounded by `ρ`. -/
def RCtx.push (Γ : RCtx K) (b ρ : Nat) (ty : Ty K) : RCtx K := Γ ++ [(b, ρ, ty)]

section Judgment

variable (P : Program S K) (rank : Member → Nat)

/-- The ranking judgment: `Bnd Γ ρ t ty` when every member `t` reads directly has a rank
below `ρ`, recursively over its subterms, and `t` has type `ty` up to scalar kinds.

- A parameter, a result, a row list or an implicit reads its member.
- An element binder reads its list, bounded by the binder's bound in `Γ`. The list of a
  list operator is bounded strictly below the operator, its body at the operator's bound.
- A projection reads the field of each definition its record may be an instance of.
- An application's arguments are read when the callee reads the parameter they bind, so
  each is bounded by that parameter's rank; its bindings of implicits likewise. -/
inductive Bnd : RCtx K → Nat → Term S → Ty K → Prop
  | lit {Γ ρ l ty} : Bnd Γ ρ (.lit l) ty
  | veto {Γ ρ m ty} : Bnd Γ ρ (.veto m) ty
  | param {Γ ρ d i dd pd} : P.defs[d]? = some dd → dd.params[i]? = some pd →
      rank (.param d i) < ρ → Bnd Γ ρ (.param d i) pd.ty
  | result {Γ ρ d i dd r} : P.defs[d]? = some dd → dd.results[i]? = some r →
      rank (.result d i) < ρ → Bnd Γ ρ (.result d i) r.ty
  | rows {Γ ρ d i dd pd} : P.defs[d]? = some dd → dd.params[i]? = some pd →
      rank (.param d i) < ρ → Bnd Γ ρ (.rows d i) pd.ty
  | bound {Γ ρ b ρb ty} : lookup Γ.reverse b = some (ρb, ty) → ρb < ρ → Bnd Γ ρ (.bound b) ty
  | implicit {Γ ρ g ty} : implTy P g = some ty → rank (.implicit g) < ρ →
      Bnd Γ ρ (.implicit g) ty
  | project {Γ ρ r f ds ty} : Bnd Γ ρ r (.inst ds) →
      (∀ d ∈ ds, ∀ dd ft, P.defs[d]? = some dd → fieldTerm dd f d = some ft → Bnd [] ρ ft ty) →
      Bnd Γ ρ (.project r f) ty
  | apply {Γ ρ d name args provides ds} : d ∈ ds →
      (∀ p ∈ args, ∀ dd pd, P.defs[d]? = some dd → dd.params[p.1]? = some pd →
        Bnd Γ (rank (.param d p.1)) p.2 pd.ty) →
      (∀ p ∈ provides, ∀ ty, implTy P p.1 = some ty → Bnd Γ (rank (.implicit p.1)) p.2 ty) →
      Bnd Γ ρ (.apply d name args provides) (.inst ds)
  | select {Γ ρ key kty cands ty} : Bnd Γ ρ key kty → (∀ c ∈ cands, Bnd Γ ρ c.2 ty) →
      Bnd Γ ρ (.select key cands) ty
  /-- `tys` gives each operand a type. -/
  | op {Γ ρ o ts ty} {tys : Term S → Ty K} : (∀ t ∈ ts, Bnd Γ ρ t (tys t)) →
      Bnd Γ ρ (.op o ts) ty
  | and {Γ ρ ts ty} : (∀ t ∈ ts, Bnd Γ ρ t ty) → Bnd Γ ρ (.and ts) ty
  | or {Γ ρ ts ty} : (∀ t ∈ ts, Bnd Γ ρ t ty) → Bnd Γ ρ (.or ts) ty
  /-- `tys` gives each condition a type. -/
  | choose {Γ ρ d bs ty} {tys : Term S → Ty K} : Bnd Γ ρ d ty → (∀ p ∈ bs, Bnd Γ ρ p.1 (tys p.1)) →
      (∀ p ∈ bs, Bnd Γ ρ p.2 ty) → Bnd Γ ρ (.choose d bs) ty
  | isVeto {Γ ρ t ty' ty} : Bnd Γ ρ t ty' → Bnd Γ ρ (.isVeto t) ty
  | listLit {Γ ρ ts te} : (∀ t ∈ ts, Bnd Γ ρ t te) → Bnd Γ ρ (.listLit ts) (.list te)
  | emptyList {Γ ρ ty} : Bnd Γ ρ .emptyList ty
  | map {Γ ρ ρl l b body te ty} : ρl < ρ → Bnd Γ ρl l (.list te) →
      Bnd (Γ.push b ρl te) ρ body ty → Bnd Γ ρ (.map l b body) (.list ty)
  | fold {Γ ρ ρl k l b body zero te ty} : ρl < ρ → Bnd Γ ρl l (.list te) →
      Bnd (Γ.push b ρl te) ρ body ty → Bnd Γ ρ (.fold k l b body zero) ty
  /-- `count` never evaluates its body, and its number has no instance type to track,
  so the body may have any type and the count any type. -/
  | foldCount {Γ ρ ρl l b body zero te tb ty} : ρl < ρ → Bnd Γ ρl l (.list te) →
      Bnd (Γ.push b ρl te) ρ body tb → Bnd Γ ρ (.fold .count l b body zero) ty
  | filter {Γ ρ ρl l b body te tb} : ρl < ρ → Bnd Γ ρl l (.list te) →
      Bnd (Γ.push b ρl te) ρ body tb → Bnd Γ ρ (.filter l b body) (.list te)
  | sort {Γ ρ ρl l b body desc te tb} : ρl < ρ → Bnd Γ ρl l (.list te) →
      Bnd (Γ.push b ρl te) ρ body tb → Bnd Γ ρ (.sort l b body desc) (.list te)
  | find {Γ ρ ρl l b body te tb} : ρl < ρ → Bnd Γ ρl l (.list te) →
      Bnd (Γ.push b ρl te) ρ body tb → Bnd Γ ρ (.find l b body) te
  | first {Γ ρ l te} : Bnd Γ ρ l (.list te) → Bnd Γ ρ (.first l) te
  | last {Γ ρ l te} : Bnd Γ ρ l (.list te) → Bnd Γ ρ (.last l) te
  | top {Γ ρ l c te tc} : Bnd Γ ρ l (.list te) → Bnd Γ ρ c tc → Bnd Γ ρ (.top l c) (.list te)
  | append {Γ ρ l r te} : Bnd Γ ρ l (.list te) → Bnd Γ ρ r (.list te) →
      Bnd Γ ρ (.append l r) (.list te)

/-- A ranked program, with width `W`: every member's terms are bounded by its rank, the
bindings of an implicit by the implicit's rank, and every term of the program is smaller
than `W`. Row lists are lists of instances of their definition. -/
structure Ranked (W : Nat) : Prop where
  defaults : ∀ (d : Nat) (dd : Def S K) (i : Nat) (pd : ParamDecl S K) (t : Term S), P.defs[d]? = some dd → dd.params[i]? = some pd →
    pd.default = some t → Bnd P rank [] (rank (.param d i)) t pd.ty ∧ t.size < W
  bounds : ∀ (d : Nat) (dd : Def S K) (i : Nat) (pd : ParamDecl S K) (t : Term S), P.defs[d]? = some dd → dd.params[i]? = some pd →
    t ∈ (pd.preds.map predBounds).flatten →
    (∃ ty, Bnd P rank [] (rank (.param d i)) t ty) ∧ t.size < W
  results : ∀ (d : Nat) (dd : Def S K) (i : Nat) (r : ResultDecl S K), P.defs[d]? = some dd → dd.results[i]? = some r →
    Bnd P rank [] (rank (.result d i)) r.body r.ty ∧ r.body.size < W
  providers : ∀ (d : Nat) (dd : Def S K) (g : Nat) (t : Term S) (ty : Ty K), P.defs[d]? = some dd → (g, t) ∈ dd.providers →
    implTy P g = some ty → Bnd P rank [] (rank (.implicit g)) t ty ∧ t.size < W
  globals : ∀ (g : Nat) (t : Term S) (ty : Ty K), P.implicits[g]? = some (.global t, ty) →
    Bnd P rank [] (rank (.implicit g)) t ty ∧ t.size < W
  rows : ∀ (d : Nat) (dd : Def S K) (i : Nat) (pd : ParamDecl S K) (rd : Nat), P.defs[d]? = some dd → dd.params[i]? = some pd →
    pd.kind = .rows rd → ∃ ds, pd.ty = .list (.inst ds) ∧ rd ∈ ds

end Judgment

/-- Primitives return booleans and scalars, never lists or instances. -/
def PrimFlat (pr : Prim S K) : Prop :=
  ∀ o vs v, pr.apply o vs = .ok v → (∃ b, v = .bool b) ∨ (∃ s, v = .scalar s)

/-! ## Ranking of values, thunks, instances and frames -/

mutual
  /-- A value whose thunks have caps at most `c`, of a type up to scalar kinds. -/
  inductive ValR (P : Program S K) (rank : Member → Nat) (W : Nat) :
      Nat → Value S → Ty K → Prop
    | bool {c b ty} : ValR P rank W c (.bool b) ty
    | scalar {c s ty} : ValR P rank W c (.scalar s) ty
    | nil {c ty} : ValR P rank W c (.list []) ty
    | list {c es te} : (∀ e ∈ es, LazyR P rank W c e te) → ValR P rank W c (.list es) (.list te)
    | inst {c i ds} : InstR P rank W i → i.def_ ∈ ds → ValR P rank W c (.inst i) (.inst ds)

  /-- A thunk with cap `c`: evaluating it has a measure below `c`. -/
  inductive LazyR (P : Program S K) (rank : Member → Nat) (W : Nat) :
      Nat → Lazy S → Ty K → Prop
    | val {c c' v ty} : ValR P rank W c' v ty → c' ≤ c → LazyR P rank W c (.ready (.val v)) ty
    | veto {c r ty} : r ≠ .outOfFuel → LazyR P rank W c (.ready (.veto r)) ty
    | eval {c fr Γ ρ t ty} : FrameR P rank W fr Γ → Bnd P rank Γ ρ t ty → t.size < W →
        ρ * W + t.size < c → LazyR P rank W c (.eval fr t) ty
    | global {c ρ t ty} : Bnd P rank [] ρ t ty → t.size < W → ρ * W + t.size < c →
        LazyR P rank W c (.global t) ty

  /-- An instance whose argument for parameter `j` has a cap at that parameter's rank,
  and whose binding of an implicit has a cap at the implicit's rank. -/
  inductive InstR (P : Program S K) (rank : Member → Nat) (W : Nat) : Inst S → Prop
    | mk {d path args outer} :
        (∀ j e, (j, e) ∈ args → ∀ dd pd, P.defs[d]? = some dd → dd.params[j]? = some pd →
          LazyR P rank W ((rank (.param d j) + 1) * W) e pd.ty) →
        (∀ g e ty, implTy P g = some ty → lookup outer g = some e →
          LazyR P rank W ((rank (.implicit g) + 1) * W) e ty) →
        InstR P rank W (.mk d path args outer)

  /-- A frame of a ranking context: a ranked instance, bindings of implicits capped at
  their ranks, and element binders capped at their bounds in the context. -/
  inductive FrameR (P : Program S K) (rank : Member → Nat) (W : Nat) : Frame S → RCtx K → Prop
    | mk {i env bs path Γ} : InstR P rank W i →
        (∀ g e ty, implTy P g = some ty → lookup env g = some e →
          LazyR P rank W ((rank (.implicit g) + 1) * W) e ty) →
        (∀ b ρb ty e, lookup Γ.reverse b = some (ρb, ty) → lookup bs.reverse b = some e →
          LazyR P rank W ((ρb + 1) * W) e ty) →
        FrameR P rank W (.mk i env bs path) Γ
end

section Defs

variable (P : Program S K) (rank : Member → Nat) (W : Nat)

/-- An outcome with cap `c`: a ranked value, or a veto other than `outOfFuel`. -/
def OutR (c : Nat) (o : Outcome S) (ty : Ty K) : Prop :=
  match o with
  | .val v => ValR P rank W c v ty
  | .veto r => r ≠ .outOfFuel

/-- Two evaluators agree on an analysis, whose outcome has cap `c`. -/
def Agree (c : Nat) (ty : Ty K) (a a' : Analysis S) : Prop :=
  a = a' ∧ OutR P rank W c a.outcome ty

/-- Two evaluators agree on every ranked term in a ranked frame with a measure below `μ`,
and its outcome has the term's measure as cap. -/
def GoodEv (μ : Nat) (ev ev' : Frame S → Term S → Analysis S) : Prop :=
  ∀ fr Γ ρ t ty, FrameR P rank W fr Γ → Bnd P rank Γ ρ t ty → t.size < W →
    ρ * W + t.size < μ → Agree P rank W (ρ * W + t.size) ty (ev fr t) (ev' fr t)

end Defs

/-! ## Lemmas on ranked values -/

section Values

variable {P : Program S K} {rank : Member → Nat} {W : Nat}

theorem LazyR.mono {c c' : Nat} {e : Lazy S} {ty : Ty K} (h : LazyR P rank W c e ty)
    (hc : c ≤ c') : LazyR P rank W c' e ty := by
  cases h with
  | val hv hle => exact LazyR.val hv (Nat.le_trans hle hc)
  | veto hr => exact LazyR.veto hr
  | eval hfr ht hs hlt => exact LazyR.eval hfr ht hs (Nat.lt_of_lt_of_le hlt hc)
  | global ht hs hlt => exact LazyR.global ht hs (Nat.lt_of_lt_of_le hlt hc)

theorem ValR.mono {c c' : Nat} {v : Value S} {ty : Ty K} (h : ValR P rank W c v ty)
    (hc : c ≤ c') : ValR P rank W c' v ty := by
  cases h with
  | bool => exact ValR.bool
  | scalar => exact ValR.scalar
  | nil => exact ValR.nil
  | list hes => exact ValR.list (fun e he => (hes e he).mono hc)
  | inst hi hm => exact ValR.inst hi hm

theorem OutR.mono {c c' : Nat} {o : Outcome S} {ty : Ty K} (h : OutR P rank W c o ty)
    (hc : c ≤ c') : OutR P rank W c' o ty := by
  cases o with
  | val v => exact ValR.mono (P := P) h hc
  | veto r => exact h

theorem OutR.ne {c : Nat} {o : Outcome S} {ty : Ty K} (h : OutR P rank W c o ty) :
    o ≠ .veto .outOfFuel := by
  intro he
  subst he
  exact h rfl

theorem Agree.mono {c c' : Nat} {ty : Ty K} {a a' : Analysis S} (h : Agree P rank W c ty a a')
    (hc : c ≤ c') : Agree P rank W c' ty a a' := ⟨h.1, h.2.mono hc⟩

theorem outR_veto {c : Nat} {r : Reason} {ty : Ty K} (h : r ≠ .outOfFuel) :
    OutR P rank W c (.veto r : Outcome S) ty := h

theorem agree_veto {c : Nat} {r : Reason} {ty : Ty K} {opn ask dflt : List Key}
    (h : r ≠ .outOfFuel) : Agree P rank W c ty (mk (.veto r) opn ask dflt : Analysis S)
      (mk (.veto r) opn ask dflt) := ⟨rfl, h⟩

theorem agree_bug {c : Nat} {ty : Ty K} : Agree P rank W c ty (bugA : Analysis S) bugA :=
  agree_veto (by simp)

theorem ValR.flat {c : Nat} {v : Value S} {ty : Ty K}
    (h : (∃ b, v = .bool b) ∨ (∃ s, v = .scalar s)) : ValR P rank W c v ty := by
  rcases h with ⟨b, rfl⟩ | ⟨s, rfl⟩
  · exact ValR.bool
  · exact ValR.scalar

theorem ValR.elems {c : Nat} {es : List (Lazy S)} {te : Ty K}
    (h : ValR P rank W c (.list es) (.list te)) : ∀ e ∈ es, LazyR P rank W c e te := by
  cases h with
  | nil => intro e he; simp at he
  | list hes => exact hes

theorem ValR.inst_elim {c : Nat} {i : Inst S} {ds : List Nat}
    (h : ValR P rank W c (.inst i) (.inst ds)) : InstR P rank W i ∧ i.def_ ∈ ds := by
  cases h with
  | inst hi hm => exact ⟨hi, hm⟩

theorem InstR.args {i : Inst S} (h : InstR P rank W i) :
    ∀ j e, (j, e) ∈ i.args → ∀ dd pd, P.defs[i.def_]? = some dd → dd.params[j]? = some pd →
      LazyR P rank W ((rank (.param i.def_ j) + 1) * W) e pd.ty := by
  cases h with
  | mk ha _ => exact ha

theorem InstR.outer {i : Inst S} (h : InstR P rank W i) :
    ∀ g e ty, implTy P g = some ty → lookup i.outer g = some e →
      LazyR P rank W ((rank (.implicit g) + 1) * W) e ty := by
  cases h with
  | mk _ ho => exact ho

theorem FrameR.inst {fr : Frame S} {Γ : RCtx K} (h : FrameR P rank W fr Γ) :
    InstR P rank W fr.inst := by
  cases h with
  | mk hi _ _ => exact hi

theorem FrameR.env {fr : Frame S} {Γ : RCtx K} (h : FrameR P rank W fr Γ) :
    ∀ g e ty, implTy P g = some ty → lookup fr.env g = some e →
      LazyR P rank W ((rank (.implicit g) + 1) * W) e ty := by
  cases h with
  | mk _ he _ => exact he

theorem FrameR.binders {fr : Frame S} {Γ : RCtx K} (h : FrameR P rank W fr Γ) :
    ∀ b ρb ty e, lookup Γ.reverse b = some (ρb, ty) → lookup fr.binders.reverse b = some e →
      LazyR P rank W ((ρb + 1) * W) e ty := by
  cases h with
  | mk _ _ hb => exact hb

/-- A term bounded by `ρ` and smaller than `W` has a measure below `(ρ + 1) * W`. -/
theorem meas_lt {ρ s : Nat} (hs : s < W) : ρ * W + s < (ρ + 1) * W := by
  rw [Nat.add_mul]; omega

theorem cap_le {a ρ : Nat} (h : a < ρ) : (a + 1) * W ≤ ρ * W := Nat.mul_le_mul_right W h

end Values

/-! ## Ranked frames -/

section Frames

variable {P : Program S K} {rank : Member → Nat} {W : Nat}

theorem rootEnv_inv {pr : Prim S K} {C : Ctx S} {g : Nat} {e : Lazy S}
    (h : lookup (rootEnv P pr C) g = some e) :
    ∃ b ty, P.implicits[g]? = some (b, ty) ∧ e = rootLazy pr C b := by
  obtain ⟨⟨⟨b, ty⟩, i⟩, hm, heq⟩ := List.mem_map.1 (lookup_mem h)
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact ⟨b, ty, List.mem_zipIdx_iff_getElem?.1 hm, rfl⟩

theorem rootEnv_R (hR : Ranked P rank W) (pr : Prim S K) (C : Ctx S) :
    ∀ g e ty, implTy P g = some ty → lookup (rootEnv P pr C) g = some e →
      LazyR P rank W ((rank (.implicit g) + 1) * W) e ty := by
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
    exact LazyR.global ht hs (meas_lt hs)

theorem rootInst_R (hR : Ranked P rank W) (pr : Prim S K) (C : Ctx S) :
    InstR P rank W (rootInst P pr C) :=
  InstR.mk (by intro j e h; simp at h) (rootEnv_R hR pr C)

theorem rootProvider_R (hR : Ranked P rank W) (pr : Prim S K) (C : Ctx S) :
    FrameR P rank W (rootProvider P pr C) [] :=
  FrameR.mk (rootInst_R hR pr C) (rootEnv_R hR pr C) (by intro b ρb ty e h; simp [lookup_nil] at h)

theorem instFrame_R (hR : Ranked P rank W) {i : Inst S} {dd : Def S K}
    (hi : InstR P rank W i) (hd : P.defs[i.def_]? = some dd) :
    FrameR P rank W (instFrame i dd) [] := by
  have hpf : FrameR P rank W (Frame.mk i i.outer [] i.path) [] :=
    FrameR.mk hi hi.outer (by intro b ρb ty e h; simp [lookup_nil] at h)
  unfold instFrame
  refine FrameR.mk hi ?_ (by intro b ρb ty e h; simp [lookup_nil] at h)
  intro g e ty hg he
  rw [lookup_append] at he
  split at he
  · rename_i e' he'
    cases he
    obtain ⟨⟨g', t⟩, hm, heq⟩ := List.mem_map.1 (lookup_mem he')
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨ht, hs⟩ := hR.providers _ dd _ t ty hd hm hg
    exact LazyR.eval hpf ht hs (meas_lt hs)
  · exact hi.outer g e ty hg he

theorem elementFrames_R {fr : Frame S} {Γ : RCtx K} {name : String} {b ρl : Nat}
    {es : List (Lazy S)} {te : Ty K} (h : FrameR P rank W fr Γ)
    (hes : ∀ e ∈ es, LazyR P rank W ((ρl + 1) * W) e te) :
    ∀ f ∈ elementFrames fr name b es, FrameR P rank W f (Γ.push b ρl te) := by
  intro f hf
  unfold elementFrames at hf
  obtain ⟨⟨e, i⟩, hm, rfl⟩ := List.mem_map.1 hf
  have hmem : e ∈ es := by
    obtain ⟨_, _, h3⟩ := List.mem_zipIdx hm
    rw [h3]
    apply List.getElem_mem
  refine FrameR.mk h.inst h.env ?_
  intro b' ρb ty e' ht he'
  simp only [RCtx.push, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at ht he'
  rw [lookup_cons] at ht he'
  by_cases hb : b = b'
  · simp only [hb, ite_true, Option.some.injEq, Prod.mk.injEq] at ht he'
    obtain ⟨rfl, rfl⟩ := ht
    subst he'
    exact hes e hmem
  · simp only [hb, ite_false] at ht he'
    exact h.binders b' ρb ty e' ht he'

end Frames

/-! ## Combinators -/

section Combinators

variable {P : Program S K} {rank : Member → Nat} {W : Nat}

theorem strict_out {as : List (Analysis S)} {f : List (Value S) → Outcome S} {c : Nat} {ty : Ty K}
    (hne : ∀ a ∈ as, a.outcome ≠ .veto .outOfFuel)
    (hf : ∀ vs, as.map Analysis.outcome = vs.map Outcome.val → OutR P rank W c (f vs) ty) :
    OutR P rank W c (strict as f).outcome ty := by
  show OutR P rank W c (combine (as.map Analysis.outcome) f) ty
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
      OutR P rank W c (f vs) ty) :
    Agree P rank W c ty (strict (xs.map F) f) (strict (xs.map F') f) := by
  refine ⟨by rw [List.map_congr_left heq], strict_out ?_ hf⟩
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  exact hne x hx

theorem junction_agree {α : Type} (absorbing : Bool) {xs : List α} {F F' : α → Analysis S}
    {c : Nat} {ty : Ty K} (heq : ∀ x ∈ xs, F x = F' x)
    (hr : ∀ x ∈ xs, OutR P rank W c (F x).outcome ty) :
    Agree P rank W c ty (junction absorbing (xs.map F)) (junction absorbing (xs.map F')) := by
  refine ⟨by rw [List.map_congr_left heq], ?_⟩
  show OutR P rank W c (junctionOutcome absorbing ((xs.map F).map Analysis.outcome)) ty
  rcases junctionOutcome_cases absorbing ((xs.map F).map Analysis.outcome) with ⟨b, hb⟩ | hm
  · rw [hb]; exact ValR.bool
  · obtain ⟨a, ha, hao⟩ := List.mem_map.1 hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    rw [← hao]
    exact hr x hx

theorem dependent_agree {sel sel' : Analysis S} {g g' : Value S → Analysis S} {c : Nat}
    {ty : Ty K} (hs : sel = sel') (hne : sel.outcome ≠ .veto .outOfFuel)
    (hg : ∀ v, sel.outcome = .val v → Agree P rank W c ty (g v) (g' v)) :
    Agree P rank W c ty (dependent sel (restOf sel g)) (dependent sel' (restOf sel' g')) := by
  subst hs
  have hr : restOf sel g = restOf sel g' ∧ OutR P rank W c (restOf sel g).outcome ty := by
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
    (hc : c1 = c1') (hcn : c1.outcome ≠ .veto .outOfFuel) (hb : Agree P rank W c ty b b')
    (hd : Agree P rank W c ty d d') : Agree P rank W c ty (chooseA c1 b d) (chooseA c1' b' d') := by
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
      Agree P rank W c ty (Ef x) (Ef' x)) :
    Agree P rank W c ty (findA (xs.map fun x => (Cf x, Ef x)))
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
        Agree P rank W c ty (E p.2) (E' p.2)) →
      ∀ acc acc', Agree P rank W c ty acc acc' →
      Agree P rank W c ty (bs.foldl (fun acc (cb : Term S × Term S) => chooseA (E cb.1) (E cb.2) acc) acc)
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
    (hv : Agree P rank W c ty v v') (hb : bounds = bounds')
    (hbn : ∀ a ∈ bounds, a.outcome ≠ .veto .outOfFuel) :
    Agree P rank W c ty (refineA pr v bounds key preds) (refineA pr v' bounds' key preds) := by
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
def PrimR (P : Program S K) (rank : Member → Nat) (W c : Nat) (po : PrimOut S) (ty : Ty K) :
    Prop :=
  match po with
  | .ok v => ValR P rank W c v ty
  | _ => True

theorem primOutcome_R {po : PrimOut S} {c : Nat} {ty : Ty K} (h : PrimR P rank W c po ty) :
    OutR P rank W c (primOutcome po) ty := by
  cases po with
  | ok v => exact h
  | computation => exact outR_veto (by simp)
  | bug => exact outR_veto (by simp)

theorem apply_R {pr : Prim S K} (hflat : PrimFlat pr) (o : Op) (vs : List (Value S)) {c : Nat}
    {ty : Ty K} : PrimR P rank W c (pr.apply o vs) ty := by
  cases h : pr.apply o vs with
  | ok v => exact ValR.flat (hflat o vs v h)
  | computation => trivial
  | bug => trivial

theorem accStep_R {pr : Prim S K} (hflat : PrimFlat pr) (k : FoldKind) {w x : Value S} {c : Nat}
    {ty : Ty K} (hw : ValR P rank W c w ty) (hx : ValR P rank W c x ty) :
    PrimR P rank W c (accStep pr k w x) ty := by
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
      PrimR P rank W c acc ty → (∀ x ∈ xs, ValR P rank W c x ty) →
      PrimR P rank W c (xs.foldl (fun acc x => bindP acc (accStep pr k · x)) acc) ty := by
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
    {c : Nat} {ty : Ty K} (vs : List (Value S)) (hvs : ∀ v ∈ vs, ValR P rank W c v ty) :
    OutR P rank W c (accumulate pr k zero vs) ty := by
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

variable {P : Program S K} {rank : Member → Nat} {W : Nat} {pr : Prim S K} {C : Ctx S}
  {σ : Request S} {ev ev' : Frame S → Term S → Analysis S} {μ : Nat}

theorem call_agree (hev : GoodEv P rank W μ ev ev') {fr : Frame S} {Γ : RCtx K} {ρ : Nat}
    {t : Term S} {ty : Ty K} {c : Nat} (hfr : FrameR P rank W fr Γ) (ht : Bnd P rank Γ ρ t ty)
    (hs : t.size < W) (hlt : ρ * W + t.size < μ) (hc : ρ * W + t.size ≤ c) :
    Agree P rank W c ty (ev fr t) (ev' fr t) :=
  (hev fr Γ ρ t ty hfr ht hs hlt).mono hc

theorem force_agree (hR : Ranked P rank W) (hev : GoodEv P rank W μ ev ev') {e : Lazy S}
    {c : Nat} {ty : Ty K} (he : LazyR P rank W c e ty) (hc : c ≤ μ) :
    Agree P rank W c ty (force P pr C ev e) (force P pr C ev' e) := by
  cases he with
  | val hv hle => exact ⟨rfl, ValR.mono (P := P) hv hle⟩
  | veto hr => exact ⟨rfl, hr⟩
  | eval hfr ht hs hlt =>
    exact call_agree hev hfr ht hs (Nat.lt_of_lt_of_le hlt hc) (Nat.le_of_lt hlt)
  | global ht hs hlt =>
    exact call_agree hev (rootProvider_R hR pr C) ht hs (Nat.lt_of_lt_of_le hlt hc)
      (Nat.le_of_lt hlt)

theorem rowsA_agree (hR : Ranked P rank W) (hev : GoodEv P rank W μ ev ev') {fr : Frame S}
    {d i : Nat} {dd : Def S K} {pd : ParamDecl S K} {rd : Nat}
    (hfr : FrameR P rank W fr []) (hd : P.defs[d]? = some dd) (hpd : dd.params[i]? = some pd)
    (hk : pd.kind = .rows rd) (hμ : (rank (.param d i) + 1) * W ≤ μ) :
    Agree P rank W ((rank (.param d i) + 1) * W) pd.ty (rowsA σ ev fr pd rd) (rowsA σ ev' fr pd rd) := by
  obtain ⟨ds, hty, hrd⟩ := hR.rows d dd i pd rd hd hpd hk
  unfold rowsA
  dsimp only
  split
  · refine ⟨rfl, ?_⟩
    rw [hty]
    refine ValR.list ?_
    intro e he
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    exact LazyR.val (ValR.inst (InstR.mk (by intro j e h; simp at h) hfr.env) hrd) (Nat.le_refl _)
  · exact agree_veto (by simp)
  · split
    · rename_i t ht
      obtain ⟨hb, hs⟩ := hR.defaults d dd i pd t hd hpd ht
      have hlt := meas_lt (ρ := rank (.param d i)) hs
      obtain ⟨he, ho⟩ := call_agree hev hfr hb hs (Nat.lt_of_lt_of_le hlt hμ) (Nat.le_of_lt hlt)
      exact ⟨by rw [he], ho⟩
    · exact ⟨rfl, ValR.nil⟩

theorem paramA_agree (hR : Ranked P rank W) (hev : GoodEv P rank W μ ev ev') {fr : Frame S}
    {d i : Nat} {dd : Def S K} {pd : ParamDecl S K}
    (hfr : FrameR P rank W fr []) (hdef : fr.inst.def_ = d) (hd : P.defs[d]? = some dd)
    (hpd : dd.params[i]? = some pd) (hμ : (rank (.param d i) + 1) * W ≤ μ) :
    Agree P rank W ((rank (.param d i) + 1) * W) pd.ty (paramA P pr C σ ev fr pd i)
      (paramA P pr C σ ev' fr pd i) := by
  have hbs : ∀ t ∈ (pd.preds.map predBounds).flatten,
      ev fr t = ev' fr t ∧ (ev fr t).outcome ≠ .veto .outOfFuel := by
    intro t ht
    obtain ⟨⟨ty', hb⟩, hs⟩ := hR.bounds d dd i pd t hd hpd ht
    have hlt := meas_lt (ρ := rank (.param d i)) hs
    obtain ⟨he, ho⟩ := call_agree hev hfr hb hs (Nat.lt_of_lt_of_le hlt hμ) (Nat.le_refl _)
    exact ⟨he, ho.ne⟩
  have hbeq : ((pd.preds.map predBounds).flatten).map (ev fr) =
      ((pd.preds.map predBounds).flatten).map (ev' fr) :=
    List.map_congr_left (fun t ht => (hbs t ht).1)
  have hbne : ∀ a ∈ ((pd.preds.map predBounds).flatten).map (ev fr),
      a.outcome ≠ .veto .outOfFuel := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact (hbs t ht).2
  unfold paramA
  dsimp only
  split
  · rename_i rd hk
    exact rowsA_agree hR hev hfr hd hpd hk hμ
  · split
    · rename_i arg harg
      have ha := hfr.inst.args i arg (lookup_mem harg) dd pd (by rw [hdef]; exact hd) hpd
      rw [hdef] at ha
      exact refineA_agree pr (force_agree hR hev ha hμ) hbeq hbne
    · split
      · rename_i v hv
        split
        · rename_i hfit
          refine refineA_agree pr ⟨rfl, ?_⟩ hbeq hbne
          show ValR P rank W _ (placeValue pr C v) pd.ty
          apply ValR.flat
          cases v with
          | bool b => exact Or.inl ⟨b, rfl⟩
          | scalar s => exact Or.inr ⟨_, rfl⟩
          | list es => cases pd.ty <;> simp [fitsTy] at hfit
          | inst i => cases pd.ty <;> simp [fitsTy] at hfit
        · exact agree_veto (by simp)
      · exact agree_veto (by simp)
      · split
        · rename_i t ht
          obtain ⟨hb, hs⟩ := hR.defaults d dd i pd t hd hpd ht
          have hlt := meas_lt (ρ := rank (.param d i)) hs
          obtain ⟨he, ho⟩ := refineA_agree pr (key := none) (preds := pd.preds)
            (call_agree hev hfr hb hs (Nat.lt_of_lt_of_le hlt hμ) (Nat.le_of_lt hlt)) hbeq hbne
          exact ⟨by rw [he], ho⟩
        · exact ⟨rfl, ValR.nil⟩
        · exact agree_veto (by simp)

theorem member_agree {fr : Frame S} {d : Nat} {k k' : Def S K → Frame S → Analysis S} {c : Nat}
    {ty : Ty K}
    (hk : ∀ dd, fr.inst.def_ = d → P.defs[d]? = some dd →
      Agree P rank W c ty (k dd (instFrame fr.inst dd)) (k' dd (instFrame fr.inst dd))) :
    Agree P rank W c ty (member P fr d k) (member P fr d k') := by
  unfold member
  split
  · rename_i hdef
    split
    · rename_i dd hdd
      exact hk dd hdef.symm hdd
    · exact agree_bug
  · exact agree_bug

theorem listOp_agree (hev : GoodEv P rank W μ ev ev') {fr : Frame S} {Γ : RCtx K} {ρl : Nat}
    {l : Term S} {b : Nat} {te ty : Ty K} {c : Nat}
    {k k' : List (Lazy S) → List (Frame S) → Analysis S}
    (hfr : FrameR P rank W fr Γ) (hl : Bnd P rank Γ ρl l (.list te)) (hs : l.size < W)
    (hlt : ρl * W + l.size < μ)
    (hk : ∀ es name, P.binders[b]? = some name →
      (∀ e ∈ es, LazyR P rank W (ρl * W + l.size) e te) →
      Agree P rank W c ty (k es (elementFrames fr name b es)) (k' es (elementFrames fr name b es))) :
    Agree P rank W c ty (listOp P ev fr l b k) (listOp P ev' fr l b k') := by
  obtain ⟨he, ho⟩ := call_agree hev hfr hl hs hlt (Nat.le_refl _)
  unfold listOp
  apply dependent_agree he ho.ne
  intro v hv
  rw [hv] at ho
  cases v with
  | list es =>
    simp only []
    split
    · rename_i name hn
      exact hk es name hn (ValR.elems ho)
    · exact agree_bug
  | _ => exact agree_bug

theorem selectA_agree {fr : Frame S} {instant : S} {c : Nat} {ty : Ty K} :
    ∀ (cands : List (Option S × Term S)) (chosen : Option (Term S)),
      (∀ p ∈ cands, Agree P rank W c ty (ev fr p.2) (ev' fr p.2)) →
      (∀ t, chosen = some t → Agree P rank W c ty (ev fr t) (ev' fr t)) →
      Agree P rank W c ty (selectA pr C ev fr instant cands chosen)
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

/-- `step` demands only ranked terms of smaller measure, on which `ev` and `ev'` agree: the
two steps agree, and the outcome is ranked with the term's measure as cap. -/
theorem step_good (hR : Ranked P rank W) (hflat : PrimFlat pr) {fr : Frame S} {Γ : RCtx K}
    {ρ : Nat} {t : Term S} {ty : Ty K} (hfr : FrameR P rank W fr Γ) (ht : Bnd P rank Γ ρ t ty)
    (hs : t.size < W) (hev : GoodEv P rank W (ρ * W + t.size) ev ev') :
    Agree P rank W (ρ * W + t.size) ty (step P pr C σ ev fr t) (step P pr C σ ev' fr t) := by
  /- A subterm, at the same bound. -/
  have sub : ∀ {t' : Term S} {ty' : Ty K}, Bnd P rank Γ ρ t' ty' → t'.size < t.size →
      Agree P rank W (ρ * W + t.size) ty' (ev fr t') (ev' fr t') := fun ht' hlt =>
    call_agree hev hfr ht' (by omega) (by omega) (by omega)
  cases ht with
  | lit =>
    rename_i l
    cases l with
    | bool b => exact ⟨rfl, ValR.bool⟩
    | scalar s => exact ⟨rfl, ValR.scalar⟩
  | veto => exact agree_veto (by simp)
  | @param _ _ d i dd pd hdd hpd hlt =>
    simp only [step]
    have hc := cap_le (W := W) hlt
    refine Agree.mono (c := (rank (.param d i) + 1) * W) (member_agree ?_)
      (by simp only [Term.size]; omega)
    intro dd' hdef hdd'
    rw [hdd] at hdd'
    cases hdd'
    simp only [hpd]
    exact paramA_agree hR hev (instFrame_R hR hfr.inst (by rw [hdef]; exact hdd)) hdef hdd hpd
      (by simp only [Term.size]; omega)
  | @result _ _ d i dd r hdd hr hlt =>
    simp only [step]
    have hc := cap_le (W := W) hlt
    apply member_agree
    intro dd' hdef hdd'
    rw [hdd] at hdd'
    cases hdd'
    simp only [hr]
    obtain ⟨hb, hs'⟩ := hR.results d dd i r hdd hr
    have hm := meas_lt (W := W) (ρ := rank (.result d i)) hs'
    exact call_agree hev (instFrame_R hR hfr.inst (by rw [hdef]; exact hdd)) hb hs'
      (by simp only [Term.size]; omega) (by simp only [Term.size]; omega)
  | @rows _ _ d i dd pd hdd hpd hlt =>
    simp only [step]
    have hc := cap_le (W := W) hlt
    apply member_agree
    intro dd' hdef hdd'
    rw [hdd] at hdd'
    cases hdd'
    simp only [hpd]
    split
    · rename_i rd hk
      exact (rowsA_agree hR hev (instFrame_R hR hfr.inst (by rw [hdef]; exact hdd)) hdd hpd hk
        (by simp only [Term.size]; omega)).mono (by simp only [Term.size]; omega)
    · exact agree_bug
  | @bound _ _ b ρb _ hb hlt =>
    simp only [step]
    have hc := cap_le (W := W) hlt
    split
    · rename_i e he
      exact (force_agree hR hev (hfr.binders b ρb _ e hb he) (by simp only [Term.size]; omega)).mono
        (by simp only [Term.size]; omega)
    · exact agree_bug
  | @implicit _ _ g _ hg hlt =>
    simp only [step]
    have hc := cap_le (W := W) hlt
    split
    · rename_i e he
      exact (force_agree hR hev (hfr.env g e _ hg he) (by simp only [Term.size]; omega)).mono
        (by simp only [Term.size]; omega)
    · exact agree_bug
  | @project _ _ r f ds _ hr hfield =>
    simp only [step]
    have hsz : r.size < (Term.project r f).size := by simp only [Term.size]; omega
    obtain ⟨he, ho⟩ := sub hr hsz
    apply dependent_agree he ho.ne
    intro v hv
    rw [hv] at ho
    cases v with
    | inst i =>
      obtain ⟨hi, hm⟩ := ValR.inst_elim ho
      simp only []
      split
      · rename_i dd hdd
        split
        · rename_i ft hft
          have h1 := fieldTerm_size hft
          have hr1 := Term.size_pos r
          exact call_agree hev (instFrame_R hR hi hdd) (hfield _ hm dd ft hdd hft)
            (by simp only [Term.size] at hs; omega) (by simp only [Term.size]; omega)
            (by simp only [Term.size]; omega)
        · exact agree_bug
      · exact agree_bug
    | _ => exact agree_bug
  | @apply _ _ d name args provides ds hmem hargs hprov =>
    simp only [step]
    refine ⟨rfl, ValR.inst (InstR.mk ?_ ?_) hmem⟩
    · intro j e hm dd pd hdd hpd
      obtain ⟨⟨j', t'⟩, hm', heq⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hsz := Term.sizeN_le hm'
      have hs' : t'.size < W := by simp only [Term.size] at hs; simp only at hsz; omega
      exact LazyR.eval hfr (hargs _ hm' dd pd hdd hpd) hs' (meas_lt hs')
    · intro g e ty' hg he
      rw [lookup_append] at he
      split at he
      · rename_i e' he'
        cases he
        obtain ⟨⟨g', t'⟩, hm', heq⟩ := List.mem_map.1 (lookup_mem he')
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hsz := Term.sizeN_le hm'
        have hs' : t'.size < W := by simp only [Term.size] at hs; simp only at hsz; omega
        exact LazyR.eval hfr (hprov _ hm' ty' hg) hs' (meas_lt hs')
      · exact hfr.env g e ty' hg he
  | @select _ _ key _ cands _ hk hc =>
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
  | @op _ _ o ts _ _ hts =>
    simp only [step]
    have hsub : ∀ x ∈ ts, ev fr x = ev' fr x ∧ (ev fr x).outcome ≠ .veto .outOfFuel := by
      intro x hx
      have := Term.sizeL_le hx
      obtain ⟨h1, h2⟩ := sub (hts x hx) (by simp only [Term.size]; omega)
      exact ⟨h1, h2.ne⟩
    exact strict_agree (fun x hx => (hsub x hx).1) (fun x hx => (hsub x hx).2)
      (fun vs _ => primOutcome_R (apply_R hflat o vs))
  | @and _ _ ts _ hts =>
    simp only [step]
    have hsub : ∀ x ∈ ts, Agree P rank W (ρ * W + (Term.and ts).size) _ (ev fr x) (ev' fr x) :=
      fun x hx => sub (hts x hx) (by have := Term.sizeL_le hx; simp only [Term.size]; omega)
    exact junction_agree false (fun x hx => (hsub x hx).1) (fun x hx => (hsub x hx).2)
  | @or _ _ ts _ hts =>
    simp only [step]
    have hsub : ∀ x ∈ ts, Agree P rank W (ρ * W + (Term.or ts).size) _ (ev fr x) (ev' fr x) :=
      fun x hx => sub (hts x hx) (by have := Term.sizeL_le hx; simp only [Term.size]; omega)
    exact junction_agree true (fun x hx => (hsub x hx).1) (fun x hx => (hsub x hx).2)
  | @choose _ _ d bs _ _ hd hc hb =>
    simp only [step]
    apply choose_agree (ev fr) (ev' fr) bs
    · intro p hp
      have := Term.sizeT_le hp
      obtain ⟨h1, h2⟩ := sub (hc p hp) (by simp only [Term.size]; omega)
      exact ⟨h1, h2.ne, sub (hb p hp) (by simp only [Term.size]; omega)⟩
    · exact sub hd (by simp only [Term.size]; omega)
  | @isVeto _ _ t' _ _ h =>
    simp only [step]
    obtain ⟨he, _⟩ := sub h (by simp only [Term.size]; omega)
    exact ⟨by rw [he], ValR.bool⟩
  | @listLit _ _ ts _ hts =>
    simp only [step]
    refine ⟨rfl, ValR.list ?_⟩
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    have := Term.sizeL_le hx
    exact LazyR.eval hfr (hts x hx) (by simp only [Term.size] at hs; omega)
      (by simp only [Term.size]; omega)
  | emptyList => exact ⟨rfl, ValR.nil⟩
  | @map _ _ ρl l b body _ _ hρ hl hbd =>
    simp only [step]
    have hc := cap_le (W := W) hρ
    have hm := meas_lt (W := W) (ρ := ρl) (s := l.size) (by simp only [Term.size] at hs; omega)
    apply listOp_agree hev hfr hl (by simp only [Term.size] at hs; omega)
      (by simp only [Term.size]; omega)
    intro es name _ hes
    refine ⟨rfl, ValR.list ?_⟩
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    exact LazyR.eval (elementFrames_R hfr (fun e he => (hes e he).mono (Nat.le_of_lt hm)) f hf)
      hbd (by simp only [Term.size] at hs; omega) (by simp only [Term.size]; omega)
  | @fold _ _ ρl k l b body zero _ _ hρ hl hbd =>
    simp only [step]
    have hc := cap_le (W := W) hρ
    have hm := meas_lt (W := W) (ρ := ρl) (s := l.size) (by simp only [Term.size] at hs; omega)
    apply listOp_agree hev hfr hl (by simp only [Term.size] at hs; omega)
      (by simp only [Term.size]; omega)
    intro es name _ hes
    have hfrs := elementFrames_R (name := name) (b := b) hfr
      (fun e he => (hes e he).mono (Nat.le_of_lt hm))
    have hbody : ∀ f ∈ elementFrames fr name b es,
        Agree P rank W (ρ * W + (Term.fold k l b body zero).size) _ (ev f body) (ev' f body) :=
      fun f hf => call_agree hev (hfrs f hf) hbd (by simp only [Term.size] at hs; omega)
        (by simp only [Term.size]; omega) (by simp only [Term.size]; omega)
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
  | @foldCount _ _ ρl l b body zero _ _ _ hρ hl _ =>
    simp only [step]
    have hc := cap_le (W := W) hρ
    have hsz : (Term.fold FoldKind.count l b body zero).size = l.size + body.size + 1 := rfl
    have hm := meas_lt (W := W) (ρ := ρl) (s := l.size) (by omega)
    apply listOp_agree hev hfr hl (by omega) (by omega)
    intro es name _ _
    exact ⟨rfl, ValR.scalar⟩
  | @filter _ _ ρl l b body _ _ hρ hl hbd =>
    simp only [step]
    have hc := cap_le (W := W) hρ
    have hm := meas_lt (W := W) (ρ := ρl) (s := l.size) (by simp only [Term.size] at hs; omega)
    apply listOp_agree hev hfr hl (by simp only [Term.size] at hs; omega)
      (by simp only [Term.size]; omega)
    intro es name _ hes
    have hfrs := elementFrames_R (name := name) (b := b) hfr
      (fun e he => (hes e he).mono (Nat.le_of_lt hm))
    refine strict_agree (fun f hf => (call_agree hev (hfrs f hf) hbd
        (by simp only [Term.size] at hs; omega) (by simp only [Term.size]; omega)
        (Nat.le_refl _)).1)
      (fun f hf => (call_agree hev (hfrs f hf) hbd
        (by simp only [Term.size] at hs; omega) (by simp only [Term.size]; omega)
        (Nat.le_refl _)).2.ne) ?_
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
    exact (hes _ (List.of_mem_zip hp).1).mono (by simp only [Term.size]; omega)
  | @sort _ _ ρl l b body desc _ _ hρ hl hbd =>
    simp only [step]
    have hc := cap_le (W := W) hρ
    have hm := meas_lt (W := W) (ρ := ρl) (s := l.size) (by simp only [Term.size] at hs; omega)
    apply listOp_agree hev hfr hl (by simp only [Term.size] at hs; omega)
      (by simp only [Term.size]; omega)
    intro es name _ hes
    have hfrs := elementFrames_R (name := name) (b := b) hfr
      (fun e he => (hes e he).mono (Nat.le_of_lt hm))
    refine strict_agree (fun f hf => (call_agree hev (hfrs f hf) hbd
        (by simp only [Term.size] at hs; omega) (by simp only [Term.size]; omega)
        (Nat.le_refl _)).1)
      (fun f hf => (call_agree hev (hfrs f hf) hbd
        (by simp only [Term.size] at hs; omega) (by simp only [Term.size]; omega)
        (Nat.le_refl _)).2.ne) ?_
    intro keys _
    unfold sortOutcome
    dsimp only
    split
    · refine ValR.list ?_
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (hes _ (List.of_mem_zip (List.mem_mergeSort.1 hp)).1).mono
        (by simp only [Term.size]; omega)
    · exact outR_veto (by simp)
  | @find _ _ ρl l b body _ _ hρ hl hbd =>
    simp only [step]
    have hc := cap_le (W := W) hρ
    have hm := meas_lt (W := W) (ρ := ρl) (s := l.size) (by simp only [Term.size] at hs; omega)
    apply listOp_agree hev hfr hl (by simp only [Term.size] at hs; omega)
      (by simp only [Term.size]; omega)
    intro es name _ hes
    have hfrs := elementFrames_R (name := name) (b := b) hfr
      (fun e he => (hes e he).mono (Nat.le_of_lt hm))
    apply findA_agree
    intro p hp
    have hp' := List.of_mem_zip hp
    obtain ⟨h1, h2⟩ := call_agree hev (hfrs _ hp'.2) hbd
      (by simp only [Term.size] at hs; omega) (by simp only [Term.size]; omega) (Nat.le_refl _)
    exact ⟨h1, h2.ne, (force_agree hR hev (hes _ hp'.1) (by simp only [Term.size]; omega)).mono
      (by simp only [Term.size]; omega)⟩
  | @first _ _ l _ hl =>
    simp only [step]
    obtain ⟨he, ho⟩ := call_agree hev hfr hl (by simp only [Term.size] at hs; omega)
      (by simp only [Term.size]; omega) (Nat.le_refl _)
    apply dependent_agree he ho.ne
    intro v hv
    rw [hv] at ho
    cases v with
    | list es =>
      cases es with
      | cons e _ =>
        exact (force_agree hR hev (ValR.elems ho e List.mem_cons_self)
          (by simp only [Term.size]; omega)).mono (by simp only [Term.size]; omega)
      | nil => exact agree_veto (by simp)
    | _ => exact agree_bug
  | @last _ _ l _ hl =>
    simp only [step]
    obtain ⟨he, ho⟩ := call_agree hev hfr hl (by simp only [Term.size] at hs; omega)
      (by simp only [Term.size]; omega) (Nat.le_refl _)
    apply dependent_agree he ho.ne
    intro v hv
    rw [hv] at ho
    cases v with
    | list es =>
      simp only []
      split
      · rename_i e he'
        exact (force_agree hR hev (ValR.elems ho e (List.mem_of_getLast? he'))
          (by simp only [Term.size]; omega)).mono (by simp only [Term.size]; omega)
      · exact agree_veto (by simp)
    | _ => exact agree_bug
  | @top _ _ l c _ _ hl hc =>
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
  | @append _ _ l r _ hl hr =>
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

end Step

/-! ## Theorem 2 -/

section Main

variable (P : Program S K) (rank : Member → Nat) (W : Nat) (pr : Prim S K) (C : Ctx S)

/-- Fuel above a term's measure suffices: any two such fuels give the same analysis,
whose outcome is ranked. -/
theorem eval_good (hR : Ranked P rank W) (hflat : PrimFlat pr) (σ : Request S) :
    ∀ k fr Γ ρ t ty, FrameR P rank W fr Γ → Bnd P rank Γ ρ t ty → t.size < W →
      ρ * W + t.size = k → ∀ n m, k < n → k < m →
      Agree P rank W k ty (eval P pr C σ n fr t) (eval P pr C σ m fr t) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro fr Γ ρ t ty hfr ht hs hk n m hn hm
    subst hk
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    show Agree P rank W _ ty (step P pr C σ (eval P pr C σ n) fr t)
      (step P pr C σ (eval P pr C σ m) fr t)
    apply step_good hR hflat hfr ht hs
    intro fr' Γ' ρ' t' ty' hfr' ht' hs' hlt
    exact ih _ hlt fr' Γ' ρ' t' ty' hfr' ht' hs' rfl n m (by omega) (by omega)

/-- Termination (theorem 2 of `CORE.md`, for programs without structural recursion): in a
ranked program with primitives that return booleans and scalars, every ranked term
evaluated in a ranked frame, under every request, has the fuel bound
`B = ρ * W + t.size + 1`: every fuel `n ≥ B` gives the same analysis as `B`, and its
outcome is not `veto outOfFuel`. -/
theorem termination (hR : Ranked P rank W) (hflat : PrimFlat pr) (σ : Request S)
    {fr : Frame S} {Γ : RCtx K} {ρ : Nat} {t : Term S} {ty : Ty K}
    (hfr : FrameR P rank W fr Γ) (ht : Bnd P rank Γ ρ t ty) (hs : t.size < W) :
    ∀ n, ρ * W + t.size + 1 ≤ n →
      eval P pr C σ n fr t = eval P pr C σ (ρ * W + t.size + 1) fr t ∧
        (eval P pr C σ n fr t).outcome ≠ .veto .outOfFuel := by
  intro n hn
  obtain ⟨he, ho⟩ := eval_good P rank W pr C hR hflat σ _ fr Γ ρ t ty hfr ht hs rfl n
    (ρ * W + t.size + 1) (by omega) (by omega)
  exact ⟨he, ho.ne⟩

/-- The frame the root's results are evaluated in (`evaluate`) is ranked. -/
theorem rootFrame_R (hR : Ranked P rank W) {d : Def S K} (hd : P.defs[C.root]? = some d) :
    FrameR P rank W (instFrame (rootInst P pr C) d) [] :=
  instFrame_R hR (rootInst_R hR pr C) hd

theorem le_sum_of_mem {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- The root's results terminate (`evaluate`): there is a fuel `B` such that every fuel
`n ≥ B` gives the same results as `B`, and none of them vetoes with `outOfFuel`. -/
theorem evaluate_terminates (hR : Ranked P rank W) (hflat : PrimFlat pr) (σ : Request S) :
    ∃ B, ∀ n, B ≤ n → evaluate P pr C σ n = evaluate P pr C σ B ∧
      ∀ rs, evaluate P pr C σ n = some rs → ∀ p ∈ rs, p.2.outcome ≠ .veto .outOfFuel := by
  cases hd : P.defs[C.root]? with
  | none => exact ⟨0, fun n _ => ⟨by simp [evaluate, hd], fun rs h => by simp [evaluate, hd] at h⟩⟩
  | some d =>
    let bound : ResultDecl S K × Nat → Nat := fun p =>
      rank (.result C.root p.2) * W + p.1.body.size + 1
    refine ⟨(d.results.zipIdx.map bound).sum, fun n hn => ?_⟩
    have hfr := rootFrame_R P rank W pr C hR hd
    have key : ∀ r ∈ d.results, ∀ m, (d.results.zipIdx.map bound).sum ≤ m →
        eval P pr C σ m (instFrame (rootInst P pr C) d) r.body =
          eval P pr C σ (d.results.zipIdx.map bound).sum (instFrame (rootInst P pr C) d) r.body ∧
        (eval P pr C σ m (instFrame (rootInst P pr C) d) r.body).outcome ≠ .veto .outOfFuel := by
      intro r hr m hm
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
      obtain ⟨hb, hs⟩ := hR.results C.root d i r hd hi
      have hle : rank (.result C.root i) * W + r.body.size + 1 ≤ (d.results.zipIdx.map bound).sum :=
        le_sum_of_mem (List.mem_map.2 ⟨(r, i), List.mem_zipIdx_iff_getElem?.2 hi, rfl⟩)
      have t1 := termination P rank W pr C hR hflat σ hfr hb hs m (by omega)
      have t2 := termination P rank W pr C hR hflat σ hfr hb hs _ (by omega)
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

/-! ## A ranked program

Definition 0 has a parameter `x` and a result `r` that reads it; definition 1 has a
result `s` that applies definition 0 with `x = 1` and projects `r`. The ranks are
`x ↦ 0`, `r ↦ 1`, `s ↦ 2`, and every term is smaller than `4`. -/

section Example

def exampleProgram : Program Nat Unit where
  defs := [
    { name := "A",
      params := [{ name := "x", kind := .scalar, ty := .scalar (), default := none, preds := [] }],
      results := [{ name := "r", ty := .scalar (), body := .param 0 0 }],
      providers := [] },
    { name := "B",
      params := [],
      results := [
        { name := "s",
          ty := .scalar (),
          body := .project (.apply 0 "a" [(0, .lit (.scalar 1))] []) "r" }],
      providers := [] }]
  implicits := []
  binders := []

def exampleRank : Member → Nat
  | .param _ _ => 0
  | .result 0 _ => 1
  | .result _ _ => 2
  | .implicit _ => 0

example : Ranked exampleProgram exampleRank 4 where
  defaults := by
    intro d dd i pd t hd hp ht
    rcases d with _ | _ | d <;> simp [exampleProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ht
  bounds := by
    intro d dd i pd t hd hp ht
    rcases d with _ | _ | d <;> simp [exampleProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ht
  results := by
    intro d dd i r hd hr
    rcases d with _ | _ | d <;> simp [exampleProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hr <;> subst hr
    · refine ⟨?_, by decide⟩
      show Bnd exampleProgram exampleRank [] 1 (.param 0 0) (.scalar ())
      exact @Bnd.param _ _ exampleProgram exampleRank [] 1 0 0 _ _ rfl rfl (by decide)
    · refine ⟨Bnd.project (ds := [0]) (Bnd.apply (List.mem_singleton_self 0) ?_ ?_) ?_, by decide⟩
      · intro p hp dd pd _ _
        simp only [List.mem_singleton] at hp
        subst hp
        exact Bnd.lit
      · intro p hp
        simp at hp
      · intro d hd dd ft hdd hft
        simp only [List.mem_singleton] at hd
        subst hd
        simp [exampleProgram] at hdd
        subst hdd
        simp [fieldTerm] at hft
        subst hft
        show Bnd exampleProgram exampleRank [] 2 (.result 0 0) (.scalar ())
        exact @Bnd.result _ _ exampleProgram exampleRank [] 2 0 0 _ _ rfl rfl (by decide)
  providers := by
    intro d dd g t ty hd hm
    rcases d with _ | _ | d <;> simp [exampleProgram] at hd <;> subst hd <;> simp at hm
  globals := by
    intro g t ty h
    simp [exampleProgram] at h
  rows := by
    intro d dd i pd rd hd hp hk
    rcases d with _ | _ | d <;> simp [exampleProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at hk

/-! ## A ranked count

Definition 0 has a list parameter `xs` of instances of definition 1 and a result `n`
that counts it, as the elaborator builds `count`: the body is the element itself, an
instance, while the count is a number. The ranks are `xs ↦ 0`, `n ↦ 2`; the list is
bounded by `1`, and every term is smaller than `4`. -/

def countProgram : Program Nat Unit where
  defs := [
    { name := "a",
      params := [{ name := "xs", kind := .list, ty := .list (.inst [1]), default := none, preds := [] }],
      results := [{ name := "n", ty := .scalar (), body := .fold .count (.param 0 0) 0 (.bound 0) none }],
      providers := [] },
    { name := "row", params := [], results := [], providers := [] }]
  implicits := []
  binders := ["y"]

def countRank : Member → Nat
  | .param _ _ => 0
  | .result _ _ => 2
  | .implicit _ => 0

example : Ranked countProgram countRank 4 where
  defaults := by
    intro d dd i pd t hd hp ht
    rcases d with _ | _ | d <;> simp [countProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ht
  bounds := by
    intro d dd i pd t hd hp ht
    rcases d with _ | _ | d <;> simp [countProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at ht
  results := by
    intro d dd i r hd hr
    rcases d with _ | _ | d <;> simp [countProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hr <;> subst hr
    refine ⟨Bnd.foldCount (ρl := 1) (te := .inst [1]) (tb := .inst [1]) (by decide) ?_ ?_, by decide⟩
    · exact @Bnd.param _ _ countProgram countRank [] 1 0 0 _ _ rfl rfl (by decide)
    · exact Bnd.bound (ρb := 1) (by simp [RCtx.push, lookup]) (by decide)
  providers := by
    intro d dd g t ty hd hm
    rcases d with _ | _ | d <;> simp [countProgram] at hd <;> subst hd <;> simp at hm
  globals := by
    intro g t ty h
    simp [countProgram] at h
  rows := by
    intro d dd i pd rd hd hp hk
    rcases d with _ | _ | d <;> simp [countProgram] at hd <;> subst hd <;>
      rcases i with _ | i <;> simp at hp <;> subst hp <;> simp at hk

end Example

end LemmaCore
