module

public import LemmaCore.Analysis

/-!
# The theorems of the Lemma IR, stated

The statements of the theorems and the lemma of range order of `CORE.md` 12, and of the
lemma of sites of `CORE.md` 7.2, as propositions, under the names of `CORE.md` 13:
`TypeSoundness` is proven as `LemmaCore.type_soundness : TypeSoundness`, and so on. Theorem 3 (determinism) holds by
construction, as `eval`, `Res.demanded` and `Res.analyzed` are Lean functions, and is not
stated (`CORE.md` 13).

Section 12 states them for an accepted program (6.5), a well-formed request (`ReqOK`,
7.2) and primitives that satisfy the primitive contract (8.1): together `Hyp`. The
primitive interface of 8.1 is part of `Hyp` too, as the description of what the
interface's ordering, equality and placement are.
-/

@[expose] public section
namespace LemmaCore

/-! ## Hypotheses and auxiliary notions (`CORE.md` 12) -/

/-- The hypotheses of section 12 (`CORE.md` 12): an accepted program, a well-formed
request, and primitives that satisfy the primitive interface and contract (8.1). -/
structure Hyp {C : Carrier} (pr : Prim C) (P : Program C) (σ : Request C) : Prop where
  accepted : Accepted P
  request : ReqOK P pr σ
  interface : pr.Interface
  contract : pr.Contract

section
variable {C : Carrier}

/-- A required parameter: no default term and not of a list type (`CORE.md` 5.1). -/
def Param.Required (p : Param C) : Prop := p.default = none ∧ ∀ T, p.ty ≠ .list T

/-- Two key sets are equal. -/
def KeySetEq (a b : List Key) : Prop := ∀ k, k ∈ a ↔ k ∈ b

/-- Equal reasons, with the keys of `missing` as a set (`CORE.md` 3.2). -/
def Reason.Same : Reason → Reason → Prop
  | .missing K, .missing K' => KeySetEq K K'
  | r, r' => r = r'

/-- Equal outcomes (`CORE.md` 3.2). -/
def Outcome.Same : Outcome C → Outcome C → Prop
  | .val v, .val v' => v = v'
  | .veto r, .veto r' => r.Same r'
  | _, _ => False

/-- The same outcome, open keys and asked keys (`CORE.md` 10.2). -/
def Ana.Same (a b : Ana C) : Prop := a.out.Same b.out ∧ KeySetEq a.K b.K ∧ KeySetEq a.A b.A

/-- A value stored in a value: the value itself, or one stored in a ready element thunk of
a list (`CORE.md` 7.2, lemma of sites, and 12, lemma of range order). -/
inductive Value.Stores : Value C → Value C → Prop where
  | self {v : Value C} : Value.Stores v v
  | elem {ℓs : List (Thunk C)} {u v : Value C} :
      Thunk.ready u ∈ ℓs → Value.Stores u v → Value.Stores (.list ℓs) v

/-- Two measure values are of one family; values that are not both measures are
unconstrained (`CORE.md` 12, theorem 6). -/
def SameFamily (u v : Value C) : Prop :=
  ∀ q F w q' G w', u = .meas q F w → v = .meas q' G w' → F = G

/-- The units of a literal argument (`CORE.md` 5.2). -/
def LitArg.units : LitArg → List UnitIdx
  | .lit _ u => [u]
  | .range _ u₁ _ u₂ => [u₁, u₂]

mutual
  /-- The units of the magnitudes of a request value (`CORE.md` 7.2). -/
  def ReqVal.units : ReqVal C → List UnitIdx
    | .mag _ u => [u]
    | .range a b => a.units ++ b.units
    | .list vs => ReqVal.unitsList vs
    | _ => []

  def ReqVal.unitsList : List (ReqVal C) → List UnitIdx
    | [] => []
    | v :: vs => v.units ++ ReqVal.unitsList vs
end

/-- The owner of `ω` in `Φ` is `w` (`CORE.md` 7.11). -/
def OwnerYields (ev : EvalRel C) (Φ : Frame C) : Owner → Option (Inst C) → Prop
  | .none, w => w = none
  | .path π, w => ∃ j, w = some j ∧ PathOut ev Φ π (.val (.inst j))

/-- The owner of a request value read for a parameter of type `T` in `Φᵢ` is `w`: none for
origins `·` and `several`, the instance of `π` for `one(π)` (`CORE.md` 7.8). -/
def ReqOwner (ev : EvalRel C) (Φi : Frame C) (T : Ty) (w : Option (Inst C)) : Prop :=
  match T.origins with
  | .one π :: _ => ∃ j, w = some j ∧ PathOut ev Φi π (.val (.inst j))
  | _ => w = none

/-- The rule of `e` in `Φ` demands the scale of unit `u` of `F` for owner `w` (`CORE.md` 3.3,
7.8, 7.11): a measure literal, `e in u` with the owner of its operand's value, a literal
argument, and the sizing of a request value. -/
inductive DemandsScale (pr : Prim C) (P : Program C) (σ : Request C) :
    Frame C → Term C → FamId → UnitIdx → Option (Inst C) → Prop where
  | measLit {Φ : Frame C} {n : Rat} {F : FamId} {u : UnitIdx} {ω : Owner} {w : Option (Inst C)} :
      OwnerYields (Evals pr P σ) Φ ω w → DemandsScale pr P σ Φ (.measLit n F u ω) F u w
  | inUnit {Φ : Frame C} {e : Term C} {u : UnitRef} {q : Rat} {w : Option (Inst C)} :
      Evals pr P σ Φ e (.val (.meas q u.fam w)) →
      DemandsScale pr P σ Φ (.inUnit e u) u.fam u.idx w
  | litArg {Φ : Frame C} {x : Label} {d : Def C} {p : Param C} {κ : LitArg} {F : FamId}
      {U : List UnitIdx} {π : Path} {u : UnitIdx} {j : Inst C} :
      P.def? Φ.inst.def_ = some d → d.param? x = some p → Φ.inst.args.lookup x = some (.lit κ) →
      (F, U, Origin.one π) ∈ p.ty.measures → u ∈ κ.units →
      PathOut (Evals pr P σ) (Φ.inst.frame d) π (.val (.inst j)) →
      DemandsScale pr P σ Φ (.param x) F u (some j)
  | request {Φ : Frame C} {x : Label} {d : Def C} {p : Param C} {rv : ReqVal C} {F : FamId}
      {u : UnitIdx} {w : Option (Inst C)} :
      P.def? Φ.inst.def_ = some d → d.param? x = some p → Φ.inst.args.lookup x = none →
      σ.values.lookup (Φ.inst.path ++ [.label x]) = some rv →
      F ∈ p.ty.families → u ∈ rv.units → ReqOwner (Evals pr P σ) (Φ.inst.frame d) p.ty w →
      DemandsScale pr P σ Φ (.param x) F u w

/-- A site of `missing` with key `k` (`CORE.md` 3.2): an occurrence of a parameter read of
an open, required parameter that the request does not provide, whose outcome is
`veto(missing({k}))`. -/
def MissingSite (P : Program C) (σ : Request C) (o : Occ C) (k : Key) : Prop :=
  ∃ x d p, o.e = .param x ∧ P.def? o.Φ.inst.def_ = some d ∧ d.param? x = some p ∧
    o.Φ.inst.args.lookup x = none ∧ σ.values.lookup k = none ∧ p.Required ∧
    k = o.Φ.inst.path ++ [.label x] ∧ o.out = .veto (.missing [k])

/-- The occurrence forms of the sites of the reasons other than `missing`, with their
messages (`CORE.md` 3.2). -/
def SiteForm (Φ : Frame C) : Term C → Reason → Prop
  | .prim .., .computation _ | .measLit .., .computation _ | .inUnit .., .computation _
  | .sum .., .computation _ | .product .., .computation _ | .param _, .computation _ => True
  | .range .., .computation m | .member .., .computation m | .sort .., .computation m =>
      m = msgNoOrdering
  | .first _, .computation m | .last _, .computation m => m = msgEmpty
  | .append .., .computation m => m = msgList
  | .top .., .computation m => m = msgCount
  | .find .., .computation m => m = msgNoMatch
  | .veto .computation m, .computation m' => m = m'
  | .param x, .invalidData k _ => k = Φ.inst.path ++ [.label x]
  | .veto .user m, .user m' => m = m'
  | _, _ => False

/-- An occurrence has exactly the reason `r` as a site (`CORE.md` 3.2, 12): it is of a site
form of `r`, its outcome is `veto(r)`, and no occurrence it demands has that outcome, so
the veto is not one it propagates. -/
def VetoSite (o : Occ C) (r : Reason) : Prop :=
  SiteForm o.Φ o.e r ∧ o.out = .veto r ∧
    ∀ en ∈ o.res.reads, en.demanded = true → en.node.ana.out ≠ .veto r

/-- The values that the rule of an entry reads: the values of the outcomes of the entries
it reads (`CORE.md` 10.2), a range value read as its two ends. -/
def Occ.readValues (o : Occ C) : List (Value C) :=
  o.res.reads.flatMap (fun en => match en.node.ana.out with
    | .val (.range lo hi) => [lo, hi]
    | .val v => [v]
    | .veto _ => [])

/-- The measure values that the rule of an entry of one of the forms of theorem 6 reads
are of one family (`CORE.md` 12, theorem 6): the operands of `prim` with
`op ∈ { add, sub, lt, le, gt, ge, is, round, floor, ceil }`, the ends of `range`, the value and the range ends
of `member`, the bodies of `sum`, the keys of `sort`, and the operand of `e in u`, of the
family of `u`. The other values these rules read (a list, an owner instance, a scale) are
not measures. -/
def DimOK (o : Occ C) : Prop :=
  match o.e with
  | .prim op _ _ =>
      [Op.add, .sub, .lt, .le, .gt, .ge, .is, .round, .floor, .ceil].contains op = true →
        ∀ u ∈ o.readValues, ∀ v ∈ o.readValues, SameFamily u v
  | .range _ _ | .member _ _ | .sum .. | .sort .. =>
      ∀ u ∈ o.readValues, ∀ v ∈ o.readValues, SameFamily u v
  | .inUnit _ u => ∀ q F w, Value.meas q F w ∈ o.readValues → F = u.fam
  | _ => True

/-- `σ'` extends `σ` with values for keys that `σ` does not provide, and every parameter
that constrains such a key is required (`CORE.md` 12, theorem 7). -/
def Extends (P : Program C) (σ σ' : Request C) : Prop :=
  σ'.root = σ.root ∧ σ'.instant = σ.instant ∧ (∀ kv ∈ σ.values, kv ∈ σ'.values) ∧
    ∀ k v, (k, v) ∈ σ'.values → (k, v) ∉ σ.values →
      k ∉ σ.values.map (·.1) ∧
        ∀ f x, Constrained P σ.root k f x → ∃ d p, P.def? f = some d ∧ d.param? x = some p ∧
          p.Required

/-- Instance `i` has a site (`CORE.md` 7.2): a site `(q, f, X)` of the request's root `f₀`
with `f` the definition of `i`, `i`'s path matching `q`, and `X` the parameters of `f` that
the bindings of `i` do not bind. -/
def Inst.Sited (P : Program C) (f₀ : DefId) (i : Inst C) : Prop :=
  ∃ q X, Site P f₀ q i.def_ X ∧ Matches i.path q ∧
    ∀ x, x ∈ X ↔ ∃ d, P.def? i.def_ = some d ∧ x ∈ d.paramNames ∧ x ∉ i.args.map (·.1)

end

/-! ## The lemma of sites (`CORE.md` 7.2) -/

/-- The lemma of sites (`CORE.md` 7.2): the instance of the frame of every reachable
occurrence, and every instance value a reachable occurrence yields or stores in a ready
element of a list (a request row), has a site. So every key
that evaluation reads at an open parameter is constrained by it (`Constrained`). -/
def Sites : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C), Hyp pr P σ →
    ∀ Φ e, Reachable pr P σ Φ e →
      Φ.inst.Sited P σ.root ∧
        ∀ v i, Evals pr P σ Φ e (.val v) → v.Stores (.inst i) → i.Sited P σ.root

/-! ## Theorem 1: type soundness (`CORE.md` 12) -/

/-- Theorem 1 (`CORE.md` 12). The frame of every reachable occurrence is well typed for a
scope in which its term is typed (7.13); and if a reachable occurrence `(Φ, e)` with `Φ`
well typed for `Γ` and `Γ ⊢ e : T` is defined, its result is not `stuck` and its outcome has
type `T` at `Φ`. -/
def TypeSoundness : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C), Hyp pr P σ →
    (∀ Φ e, Reachable pr P σ Φ e →
      ∃ Γ T, FrameOK P (Evals pr P σ) Φ Γ ∧ HasTy P Γ e T) ∧
    ∀ Φ e Γ T n, Reachable pr P σ Φ e → FrameOK P (Evals pr P σ) Φ Γ → HasTy P Γ e T →
      eval pr P σ n Φ e ≠ .none →
      ∃ nd, eval pr P σ n Φ e = .ok nd ∧ OutTy P (Evals pr P σ) Φ nd.ana.out T

/-- Theorem 1, first corollary (`CORE.md` 12): a value of origin `one(π)` is owned by
`π`'s instance; a value of origin `·` has no owner. -/
def OriginSoundness : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C), Hyp pr P σ →
    ∀ Φ e Γ F U o q G w, Reachable pr P σ Φ e → FrameOK P (Evals pr P σ) Φ Γ →
      HasTy P Γ e (.measure F U o) → Evals pr P σ Φ e (.val (.meas q G w)) →
      (∀ π, o = .one π → ∃ j, w = some j ∧ PathOut (Evals pr P σ) Φ π (.val (.inst j))) ∧
      (o = .dot → w = none)

/-- Theorem 1, second corollary (`CORE.md` 12): every scale that evaluation demands (7.11)
of a dynamic unit is evaluated in an instance of a declarer of the unit; `e in u` reads the
scale in the owner of its operand's value (`DemandsScale.inUnit`), so with a dynamic unit it
always finds it. -/
def ScaleOwner : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C), Hyp pr P σ →
    ∀ Φ e Γ T F u w fam, Reachable pr P σ Φ e → FrameOK P (Evals pr P σ) Φ Γ → HasTy P Γ e T →
      DemandsScale pr P σ Φ e F u w → P.fam? F = some fam → fam.UnitDynamic u →
      ∃ j e', w = some j ∧ fam.Declares j.def_ u e'

/-- Theorem 1, third corollary (`CORE.md` 12): every measure operand value of a `keep`
result has the result's owner or no owner. -/
def KeepOwner : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C), Hyp pr P σ →
    ∀ Φ op es j Γ T q F w, Reachable pr P σ Φ (.prim op es (.keep j)) →
      FrameOK P (Evals pr P σ) Φ Γ → HasTy P Γ (.prim op es (.keep j)) T →
      Evals pr P σ Φ (.prim op es (.keep j)) (.val (.meas q F w)) →
      ∀ e' ∈ es, ∀ q' F' w', Evals pr P σ Φ e' (.val (.meas q' F' w')) → w' = w ∨ w' = none

/-- The lemma of range order (`CORE.md` 12): every range value that a reachable occurrence
yields or stores has `base(v_lo) ≤ base(v_hi)`. -/
def RangeOrdered : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C), Hyp pr P σ →
    ∀ Φ e v lo hi, Reachable pr P σ Φ e → Evals pr P σ Φ e (.val v) →
      v.Stores (.range lo hi) → pr.Le lo hi

/-! ## Theorem 2: fuel monotonicity and termination (`CORE.md` 12) -/

/-- Theorem 2, monotonicity (`CORE.md` 12): for every program, request, frame and term, a
result that is not `none` at fuel `n` is the result at every fuel `m ≥ n`. -/
def FuelMonotone : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C) Φ e n m,
    eval pr P σ n Φ e ≠ .none → n ≤ m → eval pr P σ m Φ e = eval pr P σ n Φ e

/-- Theorem 2, termination (`CORE.md` 12): there is a bound `B`, depending on the program
and the request, such that every swept occurrence (10.4) has a result at fuel `B` that is
not `none`. Every occurrence in its analyzed sequence was evaluated at a fuel below `B`, so
by `FuelMonotone` it has a result at `B` that is not `none` too. -/
def Termination : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C), Hyp pr P σ →
    ∃ B, ∀ Φ e, Swept pr P σ Φ e → eval pr P σ B Φ e ≠ .none

/-! ## Theorem 4: veto provenance (`CORE.md` 12) -/

/-- Theorem 4 (`CORE.md` 12). Let a defined occurrence `(Φ, e)` have outcome `veto(r)`. For
`r = missing(K)`, `K` is non-empty and there is a non-empty set of occurrences in
`demanded(Φ, e)`, each a site of `missing` (so its key is unprovided and of a required
parameter), whose keys union to exactly `K`. For any other `r`, there is an occurrence in
`demanded(Φ, e)` that is a site of 3.2 with exactly the reason `r`. -/
def VetoProvenance : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C), Hyp pr P σ →
    ∀ Φ e n nd r, eval pr P σ n Φ e = .ok nd → nd.ana.out = .veto r →
      (∀ K, r = .missing K →
        K ≠ [] ∧ ∃ S : List (Occ C × Key), S ≠ [] ∧
          (∀ s ∈ S, s.1 ∈ nd.demanded Φ e ∧ MissingSite P σ s.1 s.2) ∧
          ∀ k, k ∈ K ↔ ∃ s ∈ S, s.2 = k) ∧
      (r.isMissing = false → ∃ o ∈ nd.demanded Φ e, VetoSite o r)

/-! ## Theorem 5: explanation faithfulness (`CORE.md` 12) -/

/-- Theorem 5 (`CORE.md` 12): for a defined occurrence, every outcome attached to an
occurrence of `demanded(Φ, e)` is the outcome of that occurrence. -/
def ExplanationFaithful : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C), Hyp pr P σ →
    ∀ Φ e n nd, eval pr P σ n Φ e = .ok nd →
      ∀ o ∈ nd.demanded Φ e, Evals pr P σ o.Φ o.e o.out

/-! ## Theorem 6: dimension soundness (`CORE.md` 12) -/

/-- Theorem 6 (`CORE.md` 12). Let `(Φ, e)` be as in theorem 1. In every entry of
`analyzed(Φ, e)` of the forms of `DimOK`, the measure values the entry's rule reads are of
one family; and the two ends of every range value of measures that an entry yields or
stores are of one family. -/
def DimensionSoundness : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C), Hyp pr P σ →
    ∀ Φ e Γ T n nd, Reachable pr P σ Φ e → FrameOK P (Evals pr P σ) Φ Γ → HasTy P Γ e T →
      eval pr P σ n Φ e = .ok nd →
      ∀ o ∈ nd.analyzed Φ e, DimOK o ∧
        ∀ v lo hi, o.out = .val v → v.Stores (.range lo hi) → SameFamily lo hi

/-! ## Theorem 7: stability and intake (`CORE.md` 12) -/

/-- Theorem 7, stability (`CORE.md` 12): let `σ'` extend `σ` (`Extends`), well formed, and
let `(Φ, e)` be reachable under both, with `Φ` well typed for `Γ` under both, `Γ ⊢ e : T`,
and an analysis under both. If `open(Φ, e)` is empty under `σ`, `e` has the same outcome
under `σ'`. -/
def Stability : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ σ' : Request C), Hyp pr P σ → Hyp pr P σ' →
    Extends P σ σ' →
    ∀ Φ e Γ T n n' nd nd', Reachable pr P σ Φ e → Reachable pr P σ' Φ e →
      FrameOK P (Evals pr P σ) Φ Γ → FrameOK P (Evals pr P σ') Φ Γ → HasTy P Γ e T →
      eval pr P σ n Φ e = .ok nd → eval pr P σ' n' Φ e = .ok nd' →
      nd.ana.K = [] → nd'.ana.out.Same nd.ana.out

/-- Theorem 7, intake (`CORE.md` 12): under the hypotheses of `Stability`, if `e` vetoes
under `σ` and `ask(Φ, e)` is empty, `e` vetoes under `σ'`. -/
def Intake : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ σ' : Request C), Hyp pr P σ → Hyp pr P σ' →
    Extends P σ σ' →
    ∀ Φ e Γ T n n' nd nd', Reachable pr P σ Φ e → Reachable pr P σ' Φ e →
      FrameOK P (Evals pr P σ) Φ Γ → FrameOK P (Evals pr P σ') Φ Γ → HasTy P Γ e T →
      eval pr P σ n Φ e = .ok nd → eval pr P σ' n' Φ e = .ok nd' →
      nd.ana.out.isVal = false → nd.ana.A = [] → nd'.ana.out.isVal = false

/-! ## Theorem 8: change points (`CORE.md` 12) -/

/-- Theorem 8 (`CORE.md` 12). Let `s` be an instant in the request's offset such that no
entry of the analyzed sequences of the swept occurrences under `σ[s]` is continuous. Then
for every instant `s₁` in the request's offset with `s ≤ s₁` and `s₁` before every boundary
greater than `s` (so before the earliest, or unbounded when there is none), the swept
occurrences under `σ[s₁]` are those under `σ[s]`, and each has the same outcome, open keys
and asked keys under both. -/
def ChangePoints : Prop :=
  ∀ (C : Carrier) (pr : Prim C) (P : Program C) (σ : Request C), Hyp pr P σ →
    ∀ s, pr.dateOffset s = pr.dateOffset σ.instant → ¬ Refused pr P σ s →
    ∀ s₁, pr.dateOffset s₁ = pr.dateOffset σ.instant → pr.Le (.date s) (.date s₁) →
      (∀ b, IsBoundary pr P σ s b → DLt pr s b → DLt pr s₁ b) →
      (∀ Φ e, Swept pr P (σ.at s₁) Φ e ↔ Swept pr P (σ.at s) Φ e) ∧
      ∀ Φ e, Swept pr P (σ.at s) Φ e → ∃ n₁ n nd₁ nd,
        eval pr P (σ.at s₁) n₁ Φ e = .ok nd₁ ∧ eval pr P (σ.at s) n Φ e = .ok nd ∧
        nd₁.ana.Same nd.ana

end LemmaCore
