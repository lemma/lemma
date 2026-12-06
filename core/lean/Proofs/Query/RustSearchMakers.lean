module

public import Proofs.Query.RustSearchFold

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

/-- `strict_fold_spec` with the abstract premises of the maker bundled as `FoldFacts`. -/
theorem strict_fold_facts_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
    {fold : eval.query.astep.Fold} {πs : List Place} {w : World}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hsm : CellsSmall heap) (hd : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R)
    (ho : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) fold.operands.val πs)
    (hF : FoldFacts w π πs fold.violate)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hs : (∀ ρ ∈ πs, ρ ∈ ps) → (πs.map fun ρ => (R ρ).rep).any ARep.isTop = false →
      eval.query.astep.search heap depths { ctx := ctx, reps := rr, limit := limit } place
        .Values (Array.to_slice (Std.Array.empty eval.outcome.Entry))
        (alloc.vec.Vec.new eval.outcome.Place) ⦃ r =>
        ∃ g, r.1 = .Ok g ∧ SearchOk ctx.program.exprs.nodes.val w R .values π heap r.2.1 r.2.2.1 g ⦄)
    (hroom : πs.length + 2 ≤ Usize.max) :
    eval.query.astep.strict_fold ctx heap depths limit rr place fold ⦃ r =>
      HeapExtends heap r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧ CellsSmall r.2.1 ∧
      DepthRep ctx.program.exprs.nodes.val r.2.1 r.2.2 ∧
      (∀ q, r.1 = .Err q → ∃ k, fold.operands.val[k]? = some q ∧ FirstMissing ps πs k) ∧
      ((∀ ρ ∈ πs, ρ ∈ ps) → ∃ res, r.1 = .Ok res) ∧
      ∀ res, r.1 = .Ok res → ∃ a rds, RepRep ctx.program.exprs.nodes.val r.2.1 res.rep a ∧
        Exact (Clo (StepOut w π)) a ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) res.reads.val rds ∧ rds.Nodup ∧
        ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs ⦄ := by
  obtain ⟨hk, op, f, hR, hS, hf, hrig, hvi⟩ := hF
  exact strict_fold_spec hn hw hsm hd h ho hk hR hS hf hrig hvi hA hs hroom

end Lemma.Link.QuerySearch
