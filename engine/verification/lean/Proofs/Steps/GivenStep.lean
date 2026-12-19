module
public import Proofs.Steps.GivenArg
public import Proofs.Steps.GivenAmountBase
public import Proofs.Steps.GivenReadsElem
public import Proofs.Steps.GivenReadsSpecs
public import Proofs.Steps.GivenSizeNodes

/-! The rule of `given` (`StepRefines.given`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine Classical

/-- A `given` reads no shape. -/
theorem gv_shapeCost_given (Φ : Frame) (l : Nat) (fb : Option Expr) :
    shapeCost ⟨Φ, .given l fb⟩ = 0 := rfl

/-- The exponents of the declared type of a member of a planned program are within `2^40`. -/
theorem gv_dimTy_of_wf {P : Program} {D : Nat} {T : Ty} (h : T.WF P D) : GvDimTy T := by
  have hm : ∀ m : Meas, m.WF P → GvDimMeas m := by
    intro m hw
    cases m with
    | ratio => trivial
    | dimension d =>
      intro k
      by_cases hk : k ∈ d.support
      · have := (hw.2 k hk).2
        have h1 := this.1
        have h2 := this.2
        have : (2 : Int) ^ 40 = 1099511627776 := by norm_num
        omega
      · have : d k = 0 := by simpa using hk
        simp [this]
  have he : ∀ e : Elem, e.WF P D → GvDimElem e := by
    intro e hw
    cases e with
    | measure m => exact hm m hw
    | range r =>
      cases r with
      | number => trivial
      | measure m => exact hm m hw
    | _ => trivial
  cases T with
  | elem e => exact he e h
  | list e => exact he e h
  | keyed _ _ => trivial

/-- What a result of the rule of the place `π` must be: sound, and complete for every extension of
the memo (`StepAt`). -/
def GivenPost (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry)
    (π : Place) (r : eval.outcome.Stepped × eval.heap.Heap) : Prop :=
  (HeapExtends heap r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2 ∧ CellsSmall r.2 ∧
    match r.1 with
    | .Done rs o =>
      (∃ rs' o', DoneRep ctx.program.exprs.nodes.val r.2 rs o rs' o') ∧
        ∀ rs' o', DoneRep ctx.program.exprs.nodes.val r.2 rs o rs' o' →
          Step c (Memo.ofEntries es) π rs' o' ∧
            r.2.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen +
              suppliedCost c π + shapeCost π
    | .Need q _ => (∃ πq, PlaceRep ctx.program.exprs.nodes.val r.2 q πq) ∧
        r.2.cells.val.length ≤ heap.cells.val.length + 16 + suppliedCost c π + shapeCost π) ∧
  ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
    Step c M' π rs' o' → o'.DimBounded →
    ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ rs o heap', r = (.Done rs o, heap') ∧
        DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
    ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ q k heap' πq, r = (.Need q k, heap') ∧
        PlaceRep ctx.program.exprs.nodes.val heap' q πq ∧
        ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

/-- `StepConcl` of a run that ends with the result. -/
theorem gv_concl_of_post {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {π : Place} {run : Result (eval.outcome.Stepped × eval.heap.Heap)}
    {r : eval.outcome.Stepped × eval.heap.Heap} (hrun : run = .ok r)
    (h : GivenPost ctx heap c es π r) : StepConcl ctx heap c es π run := by
  obtain ⟨hs, hc⟩ := h
  refine ⟨fun s heap' hr => ?_, fun M' rs' o' hM hstep hdb => ?_⟩
  · rw [hrun] at hr
    have := Result.ok_injective hr
    subst this
    exact hs
  · obtain ⟨h1, h2⟩ := hc M' rs' o' hM hstep hdb
    refine ⟨fun hall => ?_, fun hnot => ?_⟩
    · obtain ⟨rs, o, heap', hreq, hd⟩ := h1 hall
      exact ⟨rs, o, heap', by rw [hrun, hreq], hd⟩
    · obtain ⟨q, k, heap', πq, hreq, hp, hrest⟩ := h2 hnot
      exact ⟨q, k, heap', πq, by rw [hrun, hreq], hp, hrest⟩

/-- What `pass` of the place `π'` gives. -/
def GvPassed (nodes : List ir.program.Node) (heap : eval.heap.Heap) (es : List Entry)
    (π' : Place) : eval.outcome.Stepped → Prop
  | .Done rs o => ∃ o', DoneRep nodes heap rs o [π'] o' ∧ Memo.ofEntries es π' = some o'
  | .Need q _ => PlaceRep nodes heap q π' ∧ Memo.ofEntries es π' = none

theorem gv_pass {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} {p : eval.outcome.Place} {π' : Place}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (hm : MemoEntriesRep nodes heap memo es)
    (hd : (es.map (·.place)).Nodup)
    (hp : PlaceRep nodes heap p π') :
    eval.reads.pass memo p ⦃ r => GvPassed nodes heap es π' r ⦄ := by
  unfold eval.reads.pass eval.reads.pass_with_reads
  simp only [ite_true]
  have hg := gv_get hw hwe hm hd hp
  step with hg as ⟨o, ho⟩
  cases o with
  | none => simp only [spec_ok]; exact ⟨hp, ho⟩
  | some o1 =>
    obtain ⟨o', hor, hmo⟩ := ho
    dsimp only
    step with gv_one_place as ⟨v, hv⟩
    refine ⟨o', ⟨?_, hor⟩, hmo⟩
    rw [hv]; exact .cons hp .nil

/-- The place that a rule that forces a thunk gives. -/
theorem gv_post_forced {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {Φ : Frame} {l : Nat} {fb : Option Expr} {T : Ir.Thunk}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    {f : eval.reads.Forced}
    (harg : Φ.instance.argument l = some T)
    (hf : GvForced ctx.program.exprs.nodes.val heap es T f) :
    GivenPost ctx heap c es ⟨Φ, .given l fb⟩
      (match f with
        | .Need p => (eval.outcome.Stepped.Need p 0#usize, heap)
        | .Got rt o => (eval.outcome.Stepped.Done rt o, heap)) := by
  cases f with
  | Need p =>
    obtain ⟨e, Φ', πq, hteq, hpq, hπ, hnone⟩ := hf
    refine ⟨⟨HeapSpec.heapExtends_refl _, hwf, hcs, ⟨πq, hpq⟩, by simp only [gv_shapeCost_given]; omega⟩, ?_⟩
    intro M' rs' o' hM hstep _
    cases hstep with
    | givenBound hb h =>
      rw [harg] at hb
      obtain rfl := Option.some.inj hb
      subst hteq
      cases h with
      | pending hmem =>
        refine ⟨fun hall => ?_, fun _ => ⟨p, 0#usize, heap, πq, rfl, hpq, [], [], ?_, hnone, by simp⟩⟩
        · have := hall ⟨Φ', e⟩ (by simp)
          rw [hπ] at hnone
          exact absurd hnone this
        · rw [hπ]; rfl
    | givenSupplied hb => rw [harg] at hb; simp at hb
    | givenFallback hb => rw [harg] at hb; simp at hb
    | givenPresent hb => rw [harg] at hb; simp at hb
  | Got rt o =>
    obtain ⟨rs'', o'', hdone, hF⟩ := hf
    refine ⟨⟨HeapSpec.heapExtends_refl _, hwf, hcs, ⟨rs'', o'', hdone⟩, ?_⟩, ?_⟩
    · intro rs' o' hd'
      have e1 := Lists.placesFun hdone.1 hd'.1
      have e2 := Lists.outcomeFun hdone.2 hd'.2
      subst e1; subst e2
      exact ⟨.givenBound harg hF, by simp only [gv_shapeCost_given]; omega⟩
    · intro M' rs' o' hM hstep _
      cases hstep with
      | givenBound hb h =>
        rw [harg] at hb
        obtain rfl := Option.some.inj hb
        obtain ⟨e1, e2⟩ := Forces.fun (hF.mono hM) h
        subst e1; subst e2
        refine ⟨fun _ => ⟨rt, o, heap, rfl, hdone⟩, fun hnot => ?_⟩
        exact absurd (fun r hr => hF.in_memo r hr) hnot
      | givenSupplied hb => rw [harg] at hb; simp at hb
      | givenFallback hb => rw [harg] at hb; simp at hb
      | givenPresent hb => rw [harg] at hb; simp at hb

theorem gv_post_passed {ctx : eval.context.Ctx} {heap0 heap : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {Φ : Frame} {l : Nat} {e : Expr} {s : eval.outcome.Stepped}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hext : HeapExtends heap0 heap)
    (hcs : CellsSmall heap) (hlen : heap.cells.val.length ≤ heap0.cells.val.length + 1)
    (hb : Φ.instance.argument l = none) (hr : c.req (Φ.instance.path ++ [.label l]) = none)
    (hs : GvPassed ctx.program.exprs.nodes.val heap es ⟨Φ, e⟩ s) :
    GivenPost ctx heap0 c es ⟨Φ, .given l (some e)⟩ (s, heap) := by
  cases s with
  | Need q k =>
    obtain ⟨hpq, hnone⟩ := hs
    refine ⟨⟨hext, hwf, hcs, ⟨_, hpq⟩, by simp only [gv_shapeCost_given]; omega⟩, ?_⟩
    intro M' rs' o' hM hstep _
    cases hstep with
    | givenBound hb' => rw [hb] at hb'; simp at hb'
    | givenSupplied hb' hD hm hr' => rw [hr] at hr'; simp at hr'
    | givenFallback hb' hr' h =>
      refine ⟨fun hall => ?_, fun _ => ⟨q, k, heap, ⟨Φ, e⟩, rfl, hpq, [], [], rfl, hnone, by simp⟩⟩
      exact absurd hnone (hall _ (by simp))
  | Done rs o =>
    obtain ⟨o', hd, hmemo⟩ := hs
    refine ⟨⟨hext, hwf, hcs, ⟨_, _, hd⟩, ?_⟩, ?_⟩
    · intro rs' o'' hd'
      have e1 := Lists.placesFun hd.1 hd'.1
      have e2 := Lists.outcomeFun hd.2 hd'.2
      subst e1; subst e2
      exact ⟨.givenFallback hb hr hmemo, by simp only [gv_shapeCost_given]; omega⟩
    · intro M' rs' o'' hM hstep _
      cases hstep with
      | givenBound hb' => rw [hb] at hb'; simp at hb'
      | givenSupplied hb' hD hm hr' => rw [hr] at hr'; simp at hr'
      | givenFallback hb' hr' h =>
        have := Option.some.inj ((hM _ _ hmemo).symm.trans h)
        subst this
        refine ⟨fun _ => ⟨rs, o, heap, rfl, hd⟩, fun hnot => ?_⟩
        exact absurd (fun r hr => by simp at hr; subst hr; simp [hmemo]) hnot

theorem gv_post_present {ctx : eval.context.Ctx} {heap0 heap : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {Φ : Frame} {l : Nat} {o : eval.outcome.Outcome}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hb : Φ.instance.argument l = none) (hr : c.req (Φ.instance.path ++ [.label l]) = none)
    (ho : OutcomeRep ctx.program.exprs.nodes.val heap o (c.raise Φ .present))
    (hext : HeapExtends heap0 heap) (hcs : CellsSmall heap)
    (hlen : heap.cells.val.length ≤ heap0.cells.val.length + 4) :
    GivenPost ctx heap0 c es ⟨Φ, .given l none⟩
      (eval.outcome.Stepped.Done (alloc.vec.Vec.new eval.outcome.Place) o, heap) := by
  have hnil : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
      (alloc.vec.Vec.new eval.outcome.Place).val [] := List.Forall₂.nil
  refine ⟨⟨hext, hwf, hcs, ⟨[], _, hnil, ho⟩, ?_⟩, ?_⟩
  · intro rs' o' hd'
    have e1 : rs' = [] := by
      have := hd'.1
      rw [gv_vec_new_val] at this
      exact (List.forall₂_nil_left_iff.mp this)
    have e2 := Lists.outcomeFun ho hd'.2
    subst e1; subst e2
    exact ⟨.givenPresent hb hr, by simp only [gv_shapeCost_given]; omega⟩
  · intro M' rs' o' hM hstep _
    cases hstep with
    | givenBound hb' => rw [hb] at hb'; simp at hb'
    | givenSupplied hb' hD hm hr' => rw [hr] at hr'; simp at hr'
    | givenPresent hb' hr' =>
      exact ⟨fun _ => ⟨_, _, heap, rfl, hnil, ho⟩, fun hnot => absurd (by simp) hnot⟩

theorem gv_concl_bind {α : Type} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {π : Place} {m : Result α} {x : α}
    {k : α → Result (eval.outcome.Stepped × eval.heap.Heap)} (hm : m = ok x)
    (h : StepConcl ctx heap c es π (k x)) : StepConcl ctx heap c es π (Std.bind m k) := by
  simp only [hm, bind_ok]; exact h

theorem gv_units_cost (fs : List (Key × Nat × Nat × Int)) :
    4 * fs.length ≤ (fs.map fun f => 8 * (f.1.length + 3)).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem gv_leafCells_cost (v : ReqVal) : leafCells v ≤ v.cost := by
  cases v with
  | amount n fs => have := gv_units_cost fs; simp only [leafCells, ReqVal.cost]; omega
  | _ => simp [leafCells, ReqVal.cost] <;> omega

theorem gv_elemCells_cost (v : ReqVal) : elemCells v ≤ v.cost := by
  cases v with
  | range a b =>
    have := gv_leafCells_cost a
    have := gv_leafCells_cost b
    simp only [elemCells, ReqVal.cost]
    omega
  | amount n fs => exact gv_leafCells_cost (.amount n fs)
  | _ => simp [elemCells, leafCells, ReqVal.cost] <;> omega

theorem gv_elemCells_costs (xs : List ReqVal) : (xs.map elemCells).sum ≤ ReqVal.costs xs := by
  induction xs with
  | nil => simp [ReqVal.costs]
  | cons x xs ih =>
    have := gv_elemCells_cost x
    simp only [List.map_cons, List.sum_cons, ReqVal.costs]
    omega

/-- Reading the supplied value of a member adds at most the cells that the value is worth. -/
theorem gv_topCells_cost (v : ReqVal) : topCells v ≤ v.cost := by
  cases v with
  | list xs => have := gv_elemCells_costs xs; simp only [topCells, ReqVal.cost]; omega
  | rows n => simp [topCells, ReqVal.cost]
  | range a b => exact gv_elemCells_cost (.range a b)
  | amount n fs => exact gv_elemCells_cost (.amount n fs)
  | _ => simp [topCells, elemCells, leafCells, ReqVal.cost]

theorem gv_concl_supplied {ctx : eval.context.Ctx} {heap0 heap1 : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {mm : MemberDecl}
    {rv : ReqVal} {reads : Nat} {run : Result (eval.outcome.Stepped × eval.heap.Heap)}
    (hext : HeapExtends heap0 heap1) (hlen1 : heap1.cells.val.length ≤ heap0.cells.val.length + 1)
    (hb : Φ.instance.argument l = none)
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some mm)
    (hr : c.req (Φ.instance.path ++ [.label l]) = some rv)
    (hRS : ReadsSupAtF ctx heap1 c es Φ Φ.instance l mm.ty mm.ty rv (topCells rv) reads run) :
    StepConcl ctx heap0 c es ⟨Φ, .given l fb⟩ run := by
  obtain ⟨hs, hc⟩ := hRS
  have hsc : suppliedCost c ⟨Φ, .given l fb⟩ = rv.cost := by simp [suppliedCost, hr]
  have htc := gv_topCells_cost rv
  refine ⟨fun s heap' hrun => ?_, fun M' rs' o' hM hstep hdb => ?_⟩
  · obtain ⟨hex, hwf, hcs', hlen, hrest⟩ := hs s heap' hrun
    refine ⟨(HeapSpec.heapExtends_trans hext hex), hwf, hcs', ?_⟩
    cases s with
    | Done rs o =>
      obtain ⟨-, hdr, hall⟩ := hrest
      refine ⟨hdr, fun rs' o' hd => ?_⟩
      exact ⟨.givenSupplied hb hD hm hr (hall rs' o' hd), by rw [hsc, gv_shapeCost_given]; omega⟩
    | Need q _ => exact ⟨hrest, by rw [hsc, gv_shapeCost_given]; omega⟩
  · cases hstep with
    | givenBound hb' => rw [hb] at hb'; simp at hb'
    | givenFallback hb' hr' h => rw [hr] at hr'; simp at hr'
    | givenPresent hb' hr' => rw [hr] at hr'; simp at hr'
    | givenSupplied hb' hD' hm' hr' h =>
      rw [hD] at hD'
      obtain rfl := Option.some.inj hD'
      rw [hm] at hm'
      obtain rfl := Option.some.inj hm'
      rw [hr] at hr'
      obtain rfl := Option.some.inj hr'
      exact hc M' _ o' hM h hdb

/-- The environment of a rule, in a heap that extends the heap and is well formed. -/
theorem gv_stepEnv_ext {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (hext : HeapExtends heap heap') (hwf : WfHeap ctx.program.exprs.nodes.val heap') :
    StepEnvCore ctx heap' c memo es := by
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  refine ⟨⟨hP, hAnn, gv_requestRep_ext hext hReq⟩, ⟨hWP, hWA, hwf, ?_, hT⟩, hRepr, hδ, hSet,
    gv_memoRep_ext hext hMemo, hAns⟩
  obtain ⟨h1, h2⟩ := hWR
  refine ⟨h1, fun e he => ?_⟩
  obtain ⟨a, b⟩ := h2 e he
  have : heap.cells.val.length ≤ heap'.cells.val.length := hext.length_le
  exact ⟨by omega, b⟩

/-- The fallback of a `given`, in the Rust and in the Lean. -/
def GvFbRep (nodes : List ir.program.Node) : Option Usize → Option Expr → Prop
  | none, none => True
  | some j, some e => ExprRep nodes j.val e
  | _, _ => False

theorem gv_step_given (hRaise : GvRaise) (hTop : Helper.readsTop)
    (hCopy : GvCopyTy)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {l : Nat} {fb : Option Expr} {lU : Usize} {fbU : Option Usize}
    {known : eval.given.KnownPaths}
    (hE : StepEnvCore ctx heap c memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hRoom : HeapStepRoom heap)
    (hcs : CellsSmall heap)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hl : NatRep lU l)
    (hfb : GvFbRep ctx.program.exprs.nodes.val fbU fb)
    (hKnown : ∀ rv, Φ.instance.argument l = none →
      c.req (Φ.instance.path ++ [.label l]) = some rv → ReqStepRoom rv ∧
      ∀ D m, c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
        KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es)
          (Shape c Φ.instance.definition l m.ty rv) known rv ∧
        KnownReadsRoom heap known rv) :
    StepConcl ctx heap c es ⟨Φ, .given l fb⟩
      (eval.given.step_given ctx heap memo place (lU, fbU) 0#usize known) := by
  have hE' := hE
  have hroom := hRoom.slack
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  unfold eval.given.step_given
  simp only [uncurry_apply_pair]
  obtain ⟨inst, hinstEq, hinst⟩ := gv_spec_ok (gv_frame_instance hΦ)
  rw [hinstEq]
  simp only [bind_ok]
  obtain ⟨o, hoEq, ho⟩ := gv_spec_ok (gv_instance_argument hinst lU)
  rw [hoEq]
  simp only [bind_ok]
  cases o with
  | some tid =>
    dsimp only
    obtain ⟨T, harg, hT⟩ := ho
    rw [hl.1] at harg
    obtain ⟨f, hfEq, hf⟩ := gv_spec_ok (gv_force hWH hWP.1 hMemo hAns.1 hT)
    rw [hfEq]
    cases f with
    | Got rt o1 =>
      exact gv_concl_of_post (r := (eval.outcome.Stepped.Done rt o1, heap)) (by simp)
        (gv_post_forced hWH hcs harg hf)
    | Need p =>
      exact gv_concl_of_post (r := (eval.outcome.Stepped.Need p 0#usize, heap)) (by simp)
        (gv_post_forced hWH hcs harg hf)
  | none =>
    dsimp only
    have harg0 : Φ.instance.argument l = none := by rw [← hl.1]; exact ho
    obtain ⟨base, hbaseEq, hbase⟩ := gv_spec_ok (gv_instance_path hinst)
    rw [hbaseEq]
    simp only [bind_ok]
    have hr1 : heap.cells.val.length + 2 ≤ Usize.max := by omega
    obtain ⟨key, heap1, hpp, hext1, hlen1, hcs1, hwf1, hkey, -⟩ :=
      gv_path_push_small hI hWH hr1 hbase
        (show SegRep (eval.heap.Seg.Label lU) (Segment.label l) from hl) hcs
    rw [hpp]
    simp only [bind_ok]
    have hreq1 := gv_requestRep_ext hext1 hReq
    have hlk := given_request_lookup hwf1 hreq1 hkey
    obtain ⟨o1, hlkEq, hlk'⟩ := gv_spec_ok hlk
    refine gv_concl_bind hlkEq ?_
    have hΦ1 : FrameRep ctx.program.exprs.nodes.val heap1 place.frame.val Φ :=
      Lists.frameMono hext1 hΦ
    have hMemo1 := gv_memoRep_ext hext1 hMemo
    cases o1 with
    | none =>
      dsimp only
      have hreqn : c.req (Φ.instance.path ++ [.label l]) = none := by
        rcases hlk' with ⟨_, h⟩ | ⟨v', x, h, _⟩
        · exact h
        · simp at h
      cases fbU with
      | none =>
        have hfb' : fb = none := by cases fb <;> simp_all [GvFbRep]
        subst hfb'
        obtain ⟨o2, heap2, hraise, hext2, hlen2, hcs2, hwf2, ho2⟩ :=
          hRaise ctx heap1 c place.frame Φ .Present .present ⟨hP, hWP, hwf1, hδ, hT⟩ hΦ1 trivial
            (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens]) (by omega) hcs1
        rw [hraise]
        simp only [bind_ok]
        exact gv_concl_of_post rfl (gv_post_present hwf2 harg0 hreqn ho2 (HeapSpec.heapExtends_trans hext1 hext2) hcs2 (by omega))
      | some e =>
        obtain ⟨e', hee, hexpr⟩ : ∃ e', fb = some e' ∧
            ExprRep ctx.program.exprs.nodes.val e.val e' := by
          cases fb with
          | none => simp [GvFbRep] at hfb
          | some e' => exact ⟨e', rfl, by simpa [GvFbRep] using hfb⟩
        subst hee
        have hpl : PlaceRep ctx.program.exprs.nodes.val heap1
            ({ frame := place.frame, expr := e } : eval.outcome.Place) ⟨Φ, e'⟩ := ⟨hΦ1, hexpr⟩
        obtain ⟨s, hpassEq, hpass⟩ := gv_spec_ok (gv_pass hwf1 hWP.1 hMemo1 hAns.1 hpl)
        refine gv_concl_bind hpassEq ?_
        exact gv_concl_of_post rfl (gv_post_passed hwf1 hext1 hcs1 hlen1 harg0 hreqn hpass)
    | some v =>
      dsimp only
      obtain ⟨rv, hreqrv, hrvrep⟩ : ∃ x, c.req (Φ.instance.path ++ [.label l]) = some x ∧
          ReqValRep ctx.request.values.val heap1 v.val x := by
        rcases hlk' with ⟨h, _⟩ | ⟨v', x, h, hrv, hx⟩
        · simp at h
        · obtain rfl := Option.some.inj h; exact ⟨x, hx, hrv⟩
      have hinst1 := gv_instanceRep_ext hext1 hinst
      obtain ⟨d, hdEq, hd⟩ := gv_spec_ok (gv_instance_definition hinst1)
      refine gv_concl_bind hdEq ?_
      obtain ⟨o2, hmEq, hm⟩ := gv_spec_ok (given_member hP hT d lU)
      refine gv_concl_bind hmEq ?_
      have e1 : d.val = Φ.instance.definition := hd.1
      have e2 : lU.val = l := hl.1
      cases o2 with
      | none =>
        dsimp only
        refine ⟨fun s heap' h => by simp at h, fun M' rs' o' hM hstep hdb => ?_⟩
        exfalso
        cases hstep with
        | givenBound hb' => rw [harg0] at hb'; simp at hb'
        | givenFallback hb' hr' h => rw [hreqrv] at hr'; simp at hr'
        | givenPresent hb' hr' => rw [hreqrv] at hr'; simp at hr'
        | givenSupplied hb' hD hm' hr' h =>
          rw [e1, e2] at hm
          simp [hD, hm'] at hm
      | some mm =>
        dsimp only
        obtain ⟨D, md, hD, hmmd, hmr⟩ : ∃ (D : Definition) (md : MemberDecl),
            c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some md ∧
            MemberRep ctx.program.exprs.nodes.val mm md := by
          rw [e1, e2] at hm
          cases hdef : c.prog.definitions[Φ.instance.definition]? with
          | none => simp [hdef] at hm
          | some D =>
            cases hmem : D.member l with
            | none => simp [hdef, hmem] at hm
            | some md =>
              simp only [hdef, hmem] at hm
              obtain ⟨m', hm', hmr⟩ := hm
              obtain rfl := Option.some.inj hm'
              exact ⟨D, md, rfl, hmem, hmr⟩
        refine gv_concl_bind (hCopy mm.ty) ?_
        have hsup : SupRep ctx.program.exprs.nodes.val heap1
            { frame := place.frame, «instance» := inst, definition := d, label := lU, ty := mm.ty }
            Φ Φ.instance l md.ty := ⟨hΦ1, hinst1, rfl, hd, hl, hmr.2.1⟩
        have hE1 := gv_stepEnv_ext hE' hext1 hwf1
        obtain ⟨hstep, hkn⟩ := hKnown rv harg0 hreqrv
        obtain ⟨hkr, hkroom⟩ := hkn D md hD hmmd
        obtain ⟨ns, hns, hnsum⟩ := gv_knownReadsRoom_ext hext1 hkroom
        have hrs := hTop ctx heap1 c memo es known _ v Φ Φ.instance l md.ty rv ns hE1 hPd
          (sizeNodes_of_program hP) ⟨D, md, hD, hmmd⟩ hsup hrvrep
          (gv_dimTy_of_wf ((hSet.planned.htyped.2.2 _ D hD).2.1 md
            (List.mem_of_find?_eq_some hmmd)).1) hstep
            (hRepr.2.2.1.2.1 _ _ hreqrv).2.2
          (gv_knownRep_ext hext1 hkr) hns hnsum
          (ReadRoom.of_step hRoom hstep hlen1) hcs1
        exact gv_concl_supplied hext1 hlen1 harg0 hD hmmd hreqrv hrs

theorem StepEnv.cellsSmall {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnv ctx heap c memo es) :
    CellsSmall heap := h.2.2.2.2.2.2.2.2

/-- `StepRefines.given`: the rule of `given` refines the Lean (`Step.givenBound`, `givenSupplied`,
`givenFallback`, `givenPresent`), from the specifications of the functions that it uses and the room
that the machine keeps in the heap. -/
theorem stepRefines_given (hRaise : GvRaise) (hTop : Helper.readsTop)
    (hCopy : GvCopyTy) :
    StepRefines.given := by
  rintro ctx heap c memo es place ⟨Φ, e⟩ known l fb lu fbu ⟨hE, hπ, -, -, hSd⟩ he hnode hKnown
  simp only at he hKnown
  subst he
  obtain ⟨hΦ, hexpr⟩ := hπ
  have hrep : NatRep lu l ∧ GvFbRep ctx.program.exprs.nodes.val fbu fb := by
    cases hexpr with
    | givenNone h hl =>
      rw [hnode] at h
      cases h
      exact ⟨hl, by simp [GvFbRep]⟩
    | givenSome h hl he =>
      rw [hnode] at h
      cases h
      exact ⟨hl, he⟩
  exact gv_step_given hRaise hTop hCopy hE.core (hSd.pending l fb rfl)
    hE.2.2.2.2.2.2.2.1 hE.cellsSmall hΦ hrep.1 hrep.2 hKnown

end Lemma.Link
