module

public import Proofs.Query.RustSearchFold
public import Proofs.Query.AStepErrRead

/-! The premises of `strict_fold_spec` per folded maker.

`abstract_step` folds `prim`, `violate`, `range`, `member`, `lower`, `upper` and `sizeOf` (its
`folded` match), with the operand places `foldOperands` and the flag `violate` (`foldViolate`).
`FoldFacts` bundles what `strict_fold_spec` needs of the abstract side besides the records
(`Folded`, `OpRule`, `StrictLike`, `hf`, `hrig`, `hvi`); `foldFacts_of` gives it for every folded
maker at a good place of a typed world, with the size frame premise of `sizeOf` (the Rust panics
outside it). -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide RecordJoin

variable {w : Late.World}

/-- What `strict_fold_spec` needs of a folded maker at `π` with operand places `ps` and the flag
`violate`: the rule is an `OpRule`, strict over `f`, `f` gives no `present`, the values are rigid,
and with `violate` every value of the operands gives a violation. -/
def FoldFacts (w : Late.World) (π : Place) (ps : List Place) (violate : Bool) : Prop :=
  Folded π.expr ∧ ∃ (op : List Outcome → Option Outcome) (f : List Value → Option Outcome),
    OpRule w π ps op ∧ StrictLike ps op f ∧ (∀ vs o, f vs = some o → ¬ o.HasPresent) ∧
    (∀ M rs v, Late.AStep w M π rs (.val v) → Valid w M rs → v.Rigid) ∧
    (violate = true → ∀ vs, ∃ o, f vs = some o ∧ o.NoValue)

/-- The operand places of a folded maker, as the `folded` match of `abstract_step` gives them;
`sizeOf` reads the row of the unit in the table of the definition of its instance. -/
def foldOperands (c : Ctx) (π : Place) : Option (List Place) :=
  match π.expr with
  | .prim _ es | .violate _ es _ => some (es.map fun e => ⟨π.frame, e⟩)
  | .range a b | .member a b => some [⟨π.frame, a⟩, ⟨π.frame, b⟩]
  | .lower e | .upper e => some [⟨π.frame, e⟩]
  | .sizeOf m u =>
    (c.prog.definitions[π.frame.instance.definition]?).bind fun D =>
      (D.size m u).map fun e => [⟨π.frame, e⟩]
  | _ => none

/-- The flag `violate` of `abstract_step`. -/
def foldViolate : Expr → Bool
  | .violate .. => true
  | _ => false

theorem foldFacts_prim (Φ : Frame) (op : Op) (es : List Expr) :
    FoldFacts w ⟨Φ, .prim op es⟩ (es.map fun e => ⟨Φ, e⟩) false :=
  ⟨trivial, _, _, opRule_prim Φ op es, strictLike_strict _ _, primOut_notPresent _ _ _,
    fun _ _ _ h _ => prim_rigid h, fun h => nomatch h⟩

theorem foldFacts_violate (Φ : Frame) (g : Nat) (es : List Expr) (ty : Ty) :
    FoldFacts w ⟨Φ, .violate g es ty⟩ (es.map fun e => ⟨Φ, e⟩) true :=
  ⟨trivial, _, _, opRule_violate Φ g es ty, strictLike_strict _ _,
    fun _ _ h => by cases h; exact raise_notPresent (by simp),
    fun _ _ _ h _ => (violate_noValue h).elim,
    fun _ vs => ⟨_, rfl, fun v h => by cases h⟩⟩

theorem foldFacts_range {A : Annotations} (F : FamWorld w A) (Φ : Frame)
    (lo hi : Expr) (hg : Late.GoodP w A ⟨Φ, .range lo hi⟩) :
    FoldFacts w ⟨Φ, .range lo hi⟩ [⟨Φ, lo⟩, ⟨Φ, hi⟩] false :=
  ⟨trivial, _, _, opRule_range Φ lo hi, strictLike_strict _ _, rangeOut_notPresent,
    fun _ _ _ h hV => range_rigid F hg h hV, fun h => nomatch h⟩

theorem foldFacts_member (Φ : Frame) (x r : Expr) :
    FoldFacts w ⟨Φ, .member x r⟩ [⟨Φ, x⟩, ⟨Φ, r⟩] false :=
  ⟨trivial, _, _, opRule_member Φ x r, strictLike_strict _ _, memberOut_notPresent,
    fun _ _ _ h _ => member_rigid h, fun h => nomatch h⟩

theorem foldFacts_lower {A : Annotations} (F : FamWorld w A) (Φ : Frame) (e : Expr)
    (hg : Late.GoodP w A ⟨Φ, .lower e⟩) :
    FoldFacts w ⟨Φ, .lower e⟩ [⟨Φ, e⟩] false :=
  ⟨trivial, _, _, opRule_lower Φ e, strictLike_strict _ _, endOut_notPresent false,
    fun _ _ _ h hV => lower_rigid F hg h hV, fun h => nomatch h⟩

theorem foldFacts_upper {A : Annotations} (F : FamWorld w A) (Φ : Frame) (e : Expr)
    (hg : Late.GoodP w A ⟨Φ, .upper e⟩) :
    FoldFacts w ⟨Φ, .upper e⟩ [⟨Φ, e⟩] false :=
  ⟨trivial, _, _, opRule_upper Φ e, strictLike_strict _ _, endOut_notPresent true,
    fun _ _ _ h hV => upper_rigid F hg h hV, fun h => nomatch h⟩

theorem foldFacts_sizeOf {Φ : Frame} {m u : Nat} {D : Definition} {e : Expr}
    (hΦ : Φ = Φ.instance.sizeFrame) (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D)
    (he : D.size m u = some e) :
    FoldFacts w ⟨Φ, .sizeOf m u⟩ [⟨Φ, e⟩] false :=
  ⟨trivial, _, _, opRule_sizeOf hΦ hD he, strictLike_size _ _ _ _ _, sizeVal_notPresent _ _ _ _,
    fun _ _ _ h _ => sizeOf_rigid h, fun h => nomatch h⟩

/-- Every folded maker at a good place of a typed world has its `FoldFacts` over the operand
places and the flag of `abstract_step`; a size is read in its size frame. -/
theorem foldFacts_of {A : Annotations} (F : FamWorld w A) {π : Place}
    (hg : Late.GoodP w A π) (hsz : ∀ m u, π.expr = .sizeOf m u → π.frame = π.frame.instance.sizeFrame)
    {ps : List Place} (hps : foldOperands w.ctx π = some ps) :
    FoldFacts w π ps (foldViolate π.expr) := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp only [foldOperands, reduceCtorEq] at hps
  case prim op es => cases hps; exact foldFacts_prim Φ op es
  case violate g es ty => cases hps; exact foldFacts_violate Φ g es ty
  case range lo hi => cases hps; exact foldFacts_range F Φ lo hi hg
  case member a b => cases hps; exact foldFacts_member Φ a b
  case lower e => cases hps; exact foldFacts_lower F Φ e hg
  case upper e => cases hps; exact foldFacts_upper F Φ e hg
  case sizeOf m u =>
    obtain ⟨D, hD, e, he, rfl⟩ : ∃ D, w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧
        ∃ e, D.size m u = some e ∧ [(⟨Φ, e⟩ : Place)] = ps := by
      simpa [Option.bind_eq_some_iff] using hps
    exact foldFacts_sizeOf (hsz m u rfl) hD he

/-- The folded makers are exactly those with operand places. -/
theorem folded_of_operands {c : Ctx} {π : Place} {ps : List Place}
    (hps : foldOperands c π = some ps) : Folded π.expr := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp only [foldOperands, reduceCtorEq] at hps <;> trivial

end AbsStep

end Lemma.Ir

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin Lemma.Ir.AbsStep

/-- A memo that is some outcome everywhere. -/
theorem gets_everywhere (g : Place → Outcome) :
    ∀ ps : List Place, Gets (fun r => some (g r)) ps (ps.map g)
  | [] => .nil
  | _ :: ps => .cons rfl (gets_everywhere g ps)

open Classical in
/-- **The error read of a folded maker** (part EP): the first operand not given, after operands
given whose sets are not empty, is read by a step of the maker after outcomes of the world
(`AStepErrRead`). The operands before it have outcomes (their exact sets are not empty), the operand
and the rest a violation, so the strict operation gives a violation (`StrictLike.viol`). -/
theorem fold_errRead {w : Late.World} {gs : List Place} {R : Place → ARec} {π : Place}
    {πs : List Place} {op : List Outcome → Option Outcome} {f : List Value → Option Outcome}
    (hk : Folded π.expr) (hR : OpRule w π πs op) (hS : StrictLike πs op f)
    (hA : ∀ ρ ∈ gs, Late.ARec.Rep w ρ (R ρ)) {k : Nat} (hm : FirstMissing gs πs k)
    (hne : ∀ j < k, ∀ ρ, πs[j]? = some ρ → (R ρ).rep.isEmptyB = false) :
    ∃ σ, πs[k]? = some σ ∧ AStepErrRead w gs π σ := by
  obtain ⟨⟨σ, hσ, hσg⟩, hpre⟩ := hm
  have hk' : k < πs.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hσ
    cases hσ
  have hσk : πs[k] = σ := by
    rw [List.getElem?_eq_getElem hk'] at hσ
    exact Option.some.inj hσ
  have hout : ∀ (i : Nat) (hi : i < k), ∃ o, Late.MayOut w (πs[i]'(by omega)) o := by
    intro i hi
    have hg := hpre i hi _ (List.getElem?_eq_getElem (by omega))
    by_contra hn
    have := hne i hi _ (List.getElem?_eq_getElem (by omega))
    rw [(Decide.rep_isEmpty (hA _ hg)).mpr hn] at this
    cases this
  let fill : Outcome := w.ctx.raise π.frame .present
  let g : Place → Outcome := fun r =>
    if h : r ∈ gs ∧ ∃ o, Late.MayOut w r o then Classical.choose h.2 else fill
  have hgσ : g σ = fill := by simp [g, hσg]
  have hnall : ¬ (πs.map g).all Outcome.IsVal = true := by
    intro hall
    have := List.all_eq_true.mp hall (g σ) (List.mem_map_of_mem (List.mem_of_getElem? hσ))
    rw [hgσ] at this
    simp [fill, Ctx.raise, Outcome.IsVal] at this
  obtain ⟨o, hop, -⟩ := hS.viol (πs.map g) (by simp) hnall
  have hs : Step w.ctx (fun r => some (g r)) π πs o :=
    (step_opRule hk hR).mpr ⟨rfl, _, gets_everywhere g πs, hop⟩
  refine ⟨σ, hσ, _, πs, o, k, hs, hσ, throughOk_none (folded_through hk) (folded_bodyOp? hk), fun i hi r hr => ?_⟩
  have hil : i < πs.length := by omega
  have hrg := hpre i hi r hr
  rw [List.getElem?_eq_getElem hil] at hr
  cases hr
  refine ⟨hrg, fun o' hM => ?_⟩
  have hc : πs[i] ∈ gs ∧ ∃ o, Late.MayOut w πs[i] o := ⟨hrg, hout i hi⟩
  simp only [Option.some.injEq] at hM
  subst hM
  show Late.MayOut w πs[i] (g πs[i])
  simp only [g]
  split
  · next h => exact Classical.choose_spec h.2
  · next h => exact absurd hc h

/-- **The reads of a folded maker** are its operands. -/
theorem step_reads_fold {c : Ctx} {π : Place} {πs : List Place} (hf : foldOperands c π = some πs)
    {M : Memo} {rs : List Place} {o : Outcome} (hs : Step c M π rs o) : rs = πs := by
  cases hs with
  | prim => simp_all [foldOperands]
  | violate => simp_all [foldOperands]
  | range => simp_all [foldOperands]
  | member => simp_all [foldOperands]
  | lower => simp_all [foldOperands]
  | upper => simp_all [foldOperands]
  | sizeOf hΦ hD he =>
    simp only [foldOperands, hD, Option.bind_some, he, Option.map_some, Option.some.injEq] at hf
    exact hf
  | _ => simp [foldOperands] at hf

end Lemma.Link.QuerySearch
