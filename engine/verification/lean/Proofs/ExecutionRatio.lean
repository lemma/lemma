module
public import Specification.Ir.RatioStorage
public import Proofs.ExecutionMeasured
public import Proofs.ExecutionUnitBounds
public import Proofs.ExecutionStated
public import Proofs.ExecutionScalar
public import Proofs.ExecutionOrder
public import Proofs.Steps.GivenCloseRatio

/-! Checked conversion of a supplied percentage or permille. The
arithmetic borrows the input. The first heap write is the converted
ratio or the subject of the exact-limit violation. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {memo : outcome.Memo} {bound : Nat}

abbrev RatioCost (bound : Nat) := RatioWrites (ScalarWrites bound) (StrictWrites bound 0)

theorem RatioCost.layout {bits work events}
    (record : RatioCost bound events) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  have product : ∀ {xs}, ProductWrites xs → Addressable bits xs :=
    fun e => limb_layout e.1 (by change 2050 * 4 < _; omega)
  cases record with
  | arithmetic e => exact product e
  | value e more => exact (product e).append (more.layout le cells items)
  | fault e more => exact (product e).append (more.layout le (by omega) (by omega) (by omega))

theorem StrictHost.ratio_amount (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} (valid : WfHeap nodes h)
    (room : h.cells.val.length + 2 ≤ Usize.max) (small : h.cells.val.length ≤ bound)
    {r : math.rationals.Rational} {id : Usize} (good : Rational.Valid r)
    (intern : h.intern (.Amount (numDraft r) .Ratio) = ok (id,out)) :
    ∃ writes, ScalarWrites bound writes ∧ ∃ next,
      (h.try_amount host r .Ratio state = ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason, h.try_amount host r .Ratio state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  cases r with
  | Small x =>
    simp only [heap.Heap.try_amount,number_draft_eq,bind_ok,numDraft,heap.Heap.try_numeric]
    exact b.scalar_call width here paid valid room small (.ratio x) (le_max_left _ _) intern
  | Large parts =>
    obtain ⟨count,sum,length,le⟩ := large_count good
    simp only [heap.Heap.try_amount,number_draft_eq,bind_ok,numDraft,heap.Heap.try_numeric,sum,lift]
    exact b.scalar_call width here paid valid room small
      (.words (.ratio parts.negative _ _ length) le) (le_max_left _ _) intern

theorem StrictHost.supplied_ratio (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    {src : given.Sup} {Φ : Frame} (frame : FrameRep ctx.program.exprs.nodes.val h src.frame.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    {r : math.rationals.Rational} {u : request.RatioUnit} (good : Rational.Valid r)
    {answer : outcome.Outcome} (ordinary : given.reads_ratio ctx h src r u =
      ok (.Done (alloc.vec.Vec.new _) answer,out)) :
    let call := given.try_supplied_ratio (units.AmountBuffer.Blanket host) ctx h src r u state
    ∃ writes, RatioCost h.cells.val.length writes ∧ ∃ next,
      (call = ok (.Ok answer,out,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  obtain ⟨size,factor,valid,_⟩ := gvRatioUnitSize_proof u
  obtain ⟨result,events,meaning,cost,product⟩ := product_checked good valid false (by simp)
  have computed := product.direct
  obtain ⟨s,⟨made,active,grants⟩ | ⟨reason,denied,stop⟩⟩ :=
    b.compute_limbs width here paid product
  case inr =>
    refine ⟨_,.arithmetic cost,s,.inr ⟨reason,h,?_,heapExtends_refl _,wf.2.2.1,stop⟩⟩
    simp [given.try_supplied_ratio,factor,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [given.reads_ratio,given.try_supplied_ratio,factor,computed,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch] at ordinary
  simp only [given.try_supplied_ratio,factor,made,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Value value =>
    simp only [plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount,
      number_draft_eq,bind_ok,Std.bind_assoc] at ordinary
    obtain ⟨⟨id,dst⟩,intern,last⟩ := (bind_eq_ok ..).mp ordinary
    simp [uncurry] at last
    obtain ⟨rfl,rfl⟩ := last
    obtain ⟨_,stored,t,attempt⟩ :=
      b.ratio_amount width active grants wf.2.2.1 (by omega) le_rfl meaning.operand.1 intern
    refine ⟨_,.value cost stored,t,?_⟩
    simp only [units.AmountBuffer.Blanket.amount,← List.append_assoc]
    rcases attempt with ⟨saved,rest⟩ | ⟨reason,halt,stop⟩
    · exact .inl ⟨by simp [saved,uncurry],rest⟩
    · refine .inr ⟨reason,h,?_,heapExtends_refl _,wf.2.2.1,stop⟩
      simp [halt,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | TooLarge =>
    simp only [plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.limit,Std.bind_assoc] at ordinary
    obtain ⟨⟨violation,dst⟩,report,last⟩ := (bind_eq_ok ..).mp ordinary
    simp [uncurry] at last
    obtain ⟨rfl,rfl⟩ := last
    obtain ⟨_,stored,t,attempt⟩ :=
      b.raise_single width active grants env wf frame room (.limit .Mul) report
    refine ⟨_,.fault cost stored,t,?_⟩
    simp only [units.AmountBuffer.Blanket.limit,← List.append_assoc]
    rcases attempt with ⟨saved,rest⟩ | ⟨reason,part,halt,rest⟩
    · exact .inl ⟨by simp [saved,uncurry],rest⟩
    · refine .inr ⟨reason,part,?_,rest⟩
      simp [halt,uncurry]

theorem ratio_input {src : given.Sup} {rv : Usize} {known : given.KnownPaths}
    {d label : Nat} {t : Ty} {value : ReqVal}
    {r : math.rationals.Rational} {u : request.RatioUnit}
    (typed : TyRep src.ty t) (rep : ReqValRep ctx.request.values.val h rv.val value)
    (shape : Shape c d label t value)
    (node : ctx.request.values.val[rv.val]? = some (.Ratio r u))
    (cursor : Usize) :
    Rational.Valid r ∧ given.reads_top ctx h memo known src rv cursor =
      given.reads_ratio ctx h src r u := by
  cases rep with
  | bool get | num get | text get | amount get | list get | rows get | range get =>
    rw [node] at get
    cases Option.some.inj get
  | ratio get wf val =>
    rw [node] at get
    cases Option.some.inj get
    cases shape with
    | ratio fit =>
      have good := Rational.valid_iff.mpr ⟨wf,by rw [val]; exact fit⟩
      have ty : src.ty = .Elem (.Measure .Ratio) := by
        cases eq : src.ty <;> rw [eq] at typed
        case Elem e =>
          cases e <;> try contradiction
          case Measure measure => cases measure <;> first | rfl | contradiction
        all_goals contradiction
      obtain ⟨b,read,valid⟩ := rationals_fits_ok wf
      obtain rfl := valid.mpr (Rational.valid_iff.mp good).2
      refine ⟨good,?_⟩
      simp [given.reads_top,vec_index_ok node,ty,given.shape_top,given.try_shape_top,
        given.try_shape_elem,given.try_shape_leaf,given.direct_shape,given.reads_elem,
        given.leaf_type,given.reads_leaf,given.shape_leaf,read,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]

end Lemma.Ir.Execution
