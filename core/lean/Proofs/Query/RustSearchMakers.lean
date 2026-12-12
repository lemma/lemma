module

public import Proofs.Query.RustSearchFold
public import Proofs.Query.AStepErrRead

/-! Part C7a of goal 5 (proof plan 2.5): the premises of `strict_fold_spec` per folded maker.

`abstract_step` folds `prim`, `violate`, `range`, `member`, `lower`, `upper` and `sizeOf` (its
`folded` match), with the operand places `foldOperands` and the flag `violate` (`foldViolate`).
`FoldFacts` bundles what `strict_fold_spec` needs of the abstract side besides the records
(`Folded`, `OpRule`, `StrictLike`, `hf`, `hrig`, `hvi`); `foldFacts_of` gives it for every folded
maker at a good place of a typed world, with the size frame premise of `sizeOf` (the Rust panics
outside it). `strict_fold_facts_spec` is `strict_fold_spec` with `FoldFacts`. -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide RecordJoin

variable {w : World}

/-- What `strict_fold_spec` needs of a folded maker at `π` with operand places `ps` and the flag
`violate`: the rule is an `OpRule`, strict over `f`, `f` gives no `present`, the values are rigid,
and with `violate` every value of the operands gives a violation. -/
def FoldFacts (w : World) (π : Place) (ps : List Place) (violate : Bool) : Prop :=
  Folded π.expr ∧ ∃ (op : List Outcome → Option Outcome) (f : List Value → Option Outcome),
    OpRule w π ps op ∧ StrictLike ps op f ∧ (∀ vs o, f vs = some o → ¬ o.HasPresent) ∧
    (∀ M rs v, AStep w M π rs (.val v) → Valid w M rs → v.Rigid) ∧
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

theorem foldFacts_range {A : Annotations} {L : Limits} (H : TS.Hyp w A L) (Φ : Frame)
    (lo hi : Expr) (hg : GoodP w A ⟨Φ, .range lo hi⟩) :
    FoldFacts w ⟨Φ, .range lo hi⟩ [⟨Φ, lo⟩, ⟨Φ, hi⟩] false :=
  ⟨trivial, _, _, opRule_range Φ lo hi, strictLike_strict _ _, rangeOut_notPresent,
    fun _ _ _ h hV => range_rigid H hg h hV, fun h => nomatch h⟩

theorem foldFacts_member (Φ : Frame) (x r : Expr) :
    FoldFacts w ⟨Φ, .member x r⟩ [⟨Φ, x⟩, ⟨Φ, r⟩] false :=
  ⟨trivial, _, _, opRule_member Φ x r, strictLike_strict _ _, memberOut_notPresent,
    fun _ _ _ h _ => member_rigid h, fun h => nomatch h⟩

theorem foldFacts_lower {A : Annotations} {L : Limits} (H : TS.Hyp w A L) (Φ : Frame) (e : Expr)
    (hg : GoodP w A ⟨Φ, .lower e⟩) :
    FoldFacts w ⟨Φ, .lower e⟩ [⟨Φ, e⟩] false :=
  ⟨trivial, _, _, opRule_lower Φ e, strictLike_strict _ _, endOut_notPresent false,
    fun _ _ _ h hV => lower_rigid H hg h hV, fun h => nomatch h⟩

theorem foldFacts_upper {A : Annotations} {L : Limits} (H : TS.Hyp w A L) (Φ : Frame) (e : Expr)
    (hg : GoodP w A ⟨Φ, .upper e⟩) :
    FoldFacts w ⟨Φ, .upper e⟩ [⟨Φ, e⟩] false :=
  ⟨trivial, _, _, opRule_upper Φ e, strictLike_strict _ _, endOut_notPresent true,
    fun _ _ _ h hV => upper_rigid H hg h hV, fun h => nomatch h⟩

theorem foldFacts_sizeOf {Φ : Frame} {m u : Nat} {D : Definition} {e : Expr}
    (hΦ : Φ = Φ.instance.sizeFrame) (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D)
    (he : D.size m u = some e) :
    FoldFacts w ⟨Φ, .sizeOf m u⟩ [⟨Φ, e⟩] false :=
  ⟨trivial, _, _, opRule_sizeOf hΦ hD he, strictLike_size _ _ _ _ _, sizeVal_notPresent _ _ _ _,
    fun _ _ _ h _ => sizeOf_rigid h, fun h => nomatch h⟩

/-- Every folded maker at a good place of a typed world has its `FoldFacts` over the operand
places and the flag of `abstract_step`; a size is read in its size frame. -/
theorem foldFacts_of {A : Annotations} {L : Limits} (H : TS.Hyp w A L) {π : Place}
    (hg : GoodP w A π) (hsz : ∀ m u, π.expr = .sizeOf m u → π.frame = π.frame.instance.sizeFrame)
    {ps : List Place} (hps : foldOperands w.ctx π = some ps) :
    FoldFacts w π ps (foldViolate π.expr) := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp only [foldOperands, reduceCtorEq] at hps
  case prim op es => cases hps; exact foldFacts_prim Φ op es
  case violate g es ty => cases hps; exact foldFacts_violate Φ g es ty
  case range lo hi => cases hps; exact foldFacts_range H Φ lo hi hg
  case member a b => cases hps; exact foldFacts_member Φ a b
  case lower e => cases hps; exact foldFacts_lower H Φ e hg
  case upper e => cases hps; exact foldFacts_upper H Φ e hg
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
theorem fold_errRead {w : World} {gs : List Place} {R : Place → ARec} {π : Place}
    {πs : List Place} {op : List Outcome → Option Outcome} {f : List Value → Option Outcome}
    (hk : Folded π.expr) (hR : OpRule w π πs op) (hS : StrictLike πs op f)
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) {k : Nat} (hm : FirstMissing gs πs k)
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
  have hout : ∀ (i : Nat) (hi : i < k), ∃ o, MayOut w (πs[i]'(by omega)) o := by
    intro i hi
    have hg := hpre i hi _ (List.getElem?_eq_getElem (by omega))
    by_contra hn
    have := hne i hi _ (List.getElem?_eq_getElem (by omega))
    rw [(Decide.rep_isEmpty (hA _ hg)).mpr hn] at this
    cases this
  let fill : Outcome := w.ctx.raise π.frame .present
  let g : Place → Outcome := fun r =>
    if h : r ∈ gs ∧ ∃ o, MayOut w r o then Classical.choose h.2 else fill
  have hgσ : g σ = fill := by simp [g, hσg]
  have hnall : ¬ (πs.map g).all Outcome.IsVal = true := by
    intro hall
    have := List.all_eq_true.mp hall (g σ) (List.mem_map_of_mem (List.mem_of_getElem? hσ))
    rw [hgσ] at this
    simp [fill, Ctx.raise, Outcome.IsVal] at this
  obtain ⟨o, hop, hnv, -⟩ := hS.viol (πs.map g) (by simp) hnall
  have hd : o.DepthLE w.depthLimit := by
    cases o with
    | val v => exact absurd rfl (hnv v)
    | violation => trivial
  have hs : Step w.ctx (fun r => some (g r)) π πs o :=
    (step_opRule hk hR hd).mpr ⟨rfl, _, gets_everywhere g πs, hop⟩
  refine ⟨σ, hσ, _, πs, o, k, hs, hσ, fun i hi r hr => ?_⟩
  have hil : i < πs.length := by omega
  have hrg := hpre i hi r hr
  rw [List.getElem?_eq_getElem hil] at hr
  cases hr
  refine ⟨hrg, fun o' hM => ?_⟩
  have hc : πs[i] ∈ gs ∧ ∃ o, MayOut w πs[i] o := ⟨hrg, hout i hi⟩
  simp only [Option.some.injEq] at hM
  subst hM
  show MayOut w πs[i] (g πs[i])
  simp only [g]
  split
  · next h => exact Classical.choose_spec h.2
  · next h => exact absurd hc h

open Classical in
/-- `strict_fold_spec` with the abstract premises of the maker bundled as `FoldFacts`; the error
is the first operand not given, read by a step of the maker after outcomes of the world
(`fold_errRead`). -/
theorem strict_fold_facts_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
    {fold : eval.query.astep.Fold} {πs : List Place} {w : World} {Gs : Nat}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hsm : CellsSmall heap) (hd : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R)
    (ho : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) fold.operands.val πs)
    (hF : FoldFacts w π πs fold.violate)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hs : fold.violate = false → (∀ ρ ∈ πs, ρ ∈ ps) → (πs.map fun ρ => (R ρ).rep).any ARep.isTop = false →
      eval.query.astep.search heap depths { ctx := ctx, reps := rr, limit := limit } place
        .Values (Array.to_slice (Std.Array.empty eval.outcome.Entry))
        (alloc.vec.Vec.new eval.outcome.Place) ⦃ r =>
        ∃ g, r.1 = .Ok g ∧ SearchOk ctx.program.exprs.nodes.val w R .values π heap r.2.1 r.2.2.1 g ∧
          r.2.1.cells.val.length ≤ heap.cells.val.length + Gs ⦄)
    (hroom : πs.dedup.length + 2 ≤ Usize.max) :
    eval.query.astep.strict_fold ctx heap depths limit rr place fold ⦃ r =>
      (HeapExtends heap r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧ CellsSmall r.2.1 ∧
      DepthRep ctx.program.exprs.nodes.val r.2.1 r.2.2 ∧
      (∀ q, r.1 = .Err q → ∃ k, fold.operands.val[k]? = some q ∧ FirstMissing ps πs k ∧
        ∃ σ, πs[k]? = some σ ∧ AStepErrRead w ps π σ) ∧
      (((∀ ρ ∈ πs, ρ ∈ ps) → ∃ res, r.1 = .Ok res) ∧ FoldDet ps R πs r.1) ∧
      ∀ res, r.1 = .Ok res → ∃ a rds, RepRep ctx.program.exprs.nodes.val r.2.1 res.rep a ∧
        Exact (Clo (StepOut w π)) a ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) res.reads.val rds ∧ rds.Nodup ∧
        ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
      r.2.1.cells.val.length ≤ heap.cells.val.length + Gs ⦄ := by
  obtain ⟨hk, op, f, hR, hS, hf, hrig, hvi⟩ := hF
  refine spec_mono (strict_fold_spec hn hw hsm hd h ho hk hR hS hf hrig hvi hA hs hroom) ?_
  rintro r ⟨⟨h1, h2, h3, h4, herr, hall, hok⟩, hcl⟩
  refine ⟨⟨h1, h2, h3, h4, fun q hq => ?_, hall, hok⟩, hcl⟩
  obtain ⟨k, hk', hm, hne⟩ := herr q hq
  exact ⟨k, hk', hm, fold_errRead hk hR hS hA hm hne⟩

end Lemma.Link.QuerySearch
