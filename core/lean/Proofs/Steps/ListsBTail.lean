module
public import Proofs.Steps.ListsBFold
public import Proofs.Steps.ListsBSort
public import Proofs.Steps.ListsBKeep
public import Proofs.Steps.ListsBReads
public import Proofs.Steps.ListsBNodup
public import Proofs.Steps.ListsElement
public import Proofs.Steps.PureOutcomes

/-! Package S3 part B: the rules `filter`, `sort`, `sum` and `product` read the list and the
condition, key or body at each element (`step_elementwise`). The Lean rule of the four is the same
(`EWRule`); what they do with the values read is their tail (`ewTail`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

/-- The rule of the four, for the expression `e` over the list `l` and the body `body`: the list is a
value, the element places read their outcomes, and the strict operator `F` gives the outcome; or the
list is no value, and the rule passes it on. -/
def EWRule (M : Memo) (Φ : Frame) (e l body : Expr)
    (F : List Thunk → List Value → Option Outcome) (rs : List Place) (o : Outcome) : Prop :=
  (∃ ts os v, M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧
      Gets M (elementPlaces e Φ ts body) os ∧ strict os (F ts) = some o ∧
      rs = ⟨Φ, l⟩ :: elementPlaces e Φ ts body) ∨
    (∃ o', M ⟨Φ, l⟩ = some o' ∧ o'.NoValue ∧ o = o' ∧ rs = [⟨Φ, l⟩])

theorem ew_filter_iff (c : Ctx) (M : Memo) (Φ : Frame) (l cond : Expr) (rs : List Place)
    (o : Outcome) :
    Step c M ⟨Φ, .filter l cond⟩ rs o ↔
      EWRule M Φ (.filter l cond) l cond
        (fun ts vs => some (.val (.list (keep ts vs)))) rs o := by
  constructor
  · intro h
    cases h with
    | filter hl hv h ho => exact .inl ⟨_, _, _, hl, hv, h, ho, rfl⟩
    | filterNone hl hn => exact .inr ⟨_, hl, hn, rfl, rfl⟩
  · rintro (⟨ts, os, v, hl, hv, h, ho, rfl⟩ | ⟨o', hl, hn, rfl, rfl⟩)
    · exact .filter hl hv h ho
    · exact .filterNone hl hn

theorem ew_sort_iff (c : Ctx) (M : Memo) (Φ : Frame) (l key : Expr) (dir : Direction)
    (rs : List Place) (o : Outcome) :
    Step c M ⟨Φ, .sort l key dir⟩ rs o ↔
      EWRule M Φ (.sort l key dir) l key
        (fun ts vs => some (.val (.list (sortThunks (dir == .desc) ts vs)))) rs o := by
  constructor
  · intro h
    cases h with
    | sort hl hv h ho => exact .inl ⟨_, _, _, hl, hv, h, ho, rfl⟩
    | sortNone hl hn => exact .inr ⟨_, hl, hn, rfl, rfl⟩
  · rintro (⟨ts, os, v, hl, hv, h, ho, rfl⟩ | ⟨o', hl, hn, rfl, rfl⟩)
    · exact .sort hl hv h ho
    · exact .sortNone hl hn

theorem ew_sum_iff (c : Ctx) (M : Memo) (Φ : Frame) (l body : Expr) (ty : Elem)
    (rs : List Place) (o : Outcome) :
    Step c M ⟨Φ, .sum l body ty⟩ rs o ↔
      EWRule M Φ (.sum l body ty) l body (fun _ vs => sumOut c Φ ty vs) rs o := by
  constructor
  · intro h
    cases h with
    | sum hl hv h ho => exact .inl ⟨_, _, _, hl, hv, h, ho, rfl⟩
    | sumNone hl hn => exact .inr ⟨_, hl, hn, rfl, rfl⟩
  · rintro (⟨ts, os, v, hl, hv, h, ho, rfl⟩ | ⟨o', hl, hn, rfl, rfl⟩)
    · exact .sum hl hv h ho
    · exact .sumNone hl hn

theorem ew_product_iff (c : Ctx) (M : Memo) (Φ : Frame) (l body : Expr)
    (rs : List Place) (o : Outcome) :
    Step c M ⟨Φ, .product l body⟩ rs o ↔
      EWRule M Φ (.product l body) l body (fun _ vs => productOut c Φ vs) rs o := by
  constructor
  · intro h
    cases h with
    | product hl hv h ho => exact .inl ⟨_, _, _, hl, hv, h, ho, rfl⟩
    | productNone hl hn => exact .inr ⟨_, hl, hn, rfl, rfl⟩
  · rintro (⟨ts, os, v, hl, hv, h, ho, rfl⟩ | ⟨o', hl, hn, rfl, rfl⟩)
    · exact .product hl hv h ho
    · exact .productNone hl hn

/-- What `step_elementwise` does with the values read, for each kind (the match of the Rust). -/
def ewTail (ctx : eval.context.Ctx) (heap2 : eval.heap.Heap) (place : eval.outcome.Place)
    (kind : eval.steps_lists.Kind) (ts vs : alloc.vec.Vec Usize)
    (reads1 : alloc.vec.Vec eval.outcome.Place) :
    Result (eval.outcome.Stepped × eval.heap.Heap) :=
  match kind with
  | eval.steps_lists.Kind.Filter => do
    let s2 := alloc.vec.Vec.deref ts
    let s3 := alloc.vec.Vec.deref vs
    let kept ← eval.lists.keep heap2 s2 s3
    let (i, heap3) ← eval.cells.value_list heap2 kept
    ok (eval.outcome.Stepped.Done reads1 (eval.outcome.Outcome.Val i), heap3)
  | eval.steps_lists.Kind.Sort desc => do
    let s2 := alloc.vec.Vec.deref ts
    let s3 := alloc.vec.Vec.deref vs
    let sorted ← eval.lists.sort_thunks heap2 desc s2 s3
    let (i, heap3) ← eval.cells.value_list heap2 sorted
    ok (eval.outcome.Stepped.Done reads1 (eval.outcome.Outcome.Val i), heap3)
  | eval.steps_lists.Kind.Sum ty => do
    let s2 := alloc.vec.Vec.deref vs
    let (out, heap3) ← eval.lists.sum_out ctx heap2 place.frame ty s2
    match out with
    | none => fail .panic
    | some o => ok (eval.outcome.Stepped.Done reads1 o, heap3)
  | eval.steps_lists.Kind.Product => do
    let s2 := alloc.vec.Vec.deref vs
    let (out, heap3) ← eval.lists.product_out ctx heap2 place.frame s2
    match out with
    | none => fail .panic
    | some o => ok (eval.outcome.Stepped.Done reads1 o, heap3)

theorem lb_deref_ids (v : alloc.vec.Vec Usize) : (alloc.vec.Vec.deref v).val.map (·.val) = ids v := by
  simp [ids, deref_val]

theorem lb_vals_rep {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {vs : alloc.vec.Vec Usize} {xs : List Value}
    (h : List.Forall₂ (ValueRep nodes cells) (ids vs) xs) :
    ValuesRep nodes cells (alloc.vec.Vec.deref vs) xs := by
  unfold ValuesRep
  rw [lb_deref_ids]
  exact h

theorem lb_thunks_rep {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {ts : alloc.vec.Vec Usize} {ts' : List Thunk}
    (h : List.Forall₂ (ThunkRep nodes cells) (ids ts) ts') :
    List.Forall₂ (ThunkRep nodes cells) ((alloc.vec.Vec.deref ts).val.map (·.val)) ts' := by
  rw [lb_deref_ids]
  exact h

/-- The tail of `filter`. -/
theorem ewTail_filter {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hP : PureEnv ctx heap c) (place : eval.outcome.Place) (ts vs : alloc.vec.Vec Usize)
    (reads1 : alloc.vec.Vec eval.outcome.Place) (ts' : List Thunk) (xs : List Value)
    (hts : List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val) (ids ts) ts')
    (hvs : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs)
    (hlen : ts'.length ≤ 2 ^ 30) :
    ewTail ctx heap place eval.steps_lists.Kind.Filter ts vs reads1 ⦃ r =>
      ∃ o heap3, r = (eval.outcome.Stepped.Done reads1 o, heap3) ∧
        OutcomeRep ctx.program.exprs.nodes.val heap3.cells.val o
          (.val (.list (keep ts' xs))) ∧ Grew ctx.program.exprs.nodes.val heap heap3 1 ⦄ := by
  unfold ewTail
  obtain ⟨kept, hk, hkr⟩ := pure_keep ctx heap c (alloc.vec.Vec.deref ts) (alloc.vec.Vec.deref vs)
    ts' xs hP (lb_thunks_rep hts) (lb_vals_rep hvs)
  dsimp only
  rw [hk]
  simp only [Std.bind_ok]
  have hl30 : kept.val.length ≤ 2 ^ 30 := by
    have h1 := hkr.length_eq
    simp only [ids, List.length_map] at h1
    have h2 : (keep ts' xs).length ≤ ts'.length := by
      unfold keep
      exact (List.length_filterMap_le _ _).trans (by simp)
    omega
  have hl1 : heap.cells.val.length < Usize.max := by
    have := hP.2.2.2.2.1
    unfold HeapRoom at this
    omega
  step with value_list_spec heap kept (keep ts' xs) hP.2.2.1 hl1 hl30 hkr as ⟨i, heap3, hg, hv⟩
  exact ⟨_, _, rfl, rfl, OutcomeRep.val hv, hg⟩

theorem lb_sortThunks_length (d : Bool) (ts' : List Thunk) (xs : List Value) :
    (sortThunks d ts' xs).length ≤ ts'.length := by
  unfold sortThunks
  rw [← lbAcc_full d xs ts' (min xs.length ts'.length) le_rfl]
  simp only [List.length_map]
  rw [lb_acc_length d xs ts' _ le_rfl]
  omega

/-- The tail of `sort`. -/
theorem ewTail_sort {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hP : PureEnv ctx heap c) (place : eval.outcome.Place) (desc : Bool)
    (ts vs : alloc.vec.Vec Usize)
    (reads1 : alloc.vec.Vec eval.outcome.Place) (ts' : List Thunk) (xs : List Value)
    (hts : List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val) (ids ts) ts')
    (hvs : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs)
    (hlen : ts'.length ≤ 2 ^ 30) :
    ewTail ctx heap place (eval.steps_lists.Kind.Sort desc) ts vs reads1 ⦃ r =>
      ∃ o heap3, r = (eval.outcome.Stepped.Done reads1 o, heap3) ∧
        OutcomeRep ctx.program.exprs.nodes.val heap3.cells.val o
          (.val (.list (sortThunks desc ts' xs))) ∧ Grew ctx.program.exprs.nodes.val heap heap3 1 ⦄ := by
  unfold ewTail
  obtain ⟨sorted, hk, hkr⟩ := pure_sortThunks ctx heap c desc (alloc.vec.Vec.deref ts)
    (alloc.vec.Vec.deref vs) ts' xs hP (lb_thunks_rep hts) (lb_vals_rep hvs)
  dsimp only
  rw [hk]
  simp only [Std.bind_ok]
  have hl30 : sorted.val.length ≤ 2 ^ 30 := by
    have h1 := hkr.length_eq
    simp only [ids, List.length_map] at h1
    have h2 := lb_sortThunks_length desc ts' xs
    omega
  have hl1 : heap.cells.val.length < Usize.max := by
    have := hP.2.2.2.2.1
    unfold HeapRoom at this
    omega
  step with value_list_spec heap sorted (sortThunks desc ts' xs) hP.2.2.1 hl1 hl30 hkr as
    ⟨i, heap3, hg, hv⟩
  exact ⟨_, _, rfl, rfl, OutcomeRep.val hv, hg⟩

theorem lb_purePre {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hP : PureEnv ctx heap c) : PurePre ctx heap c :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.2⟩

theorem lb_room36 {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hP : PureEnv ctx heap c) : heap.cells.val.length + 2 ^ 36 ≤ Usize.max := by
  have := hP.2.2.2.2.1
  unfold HeapRoom at this
  omega

theorem lb_h45 {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hP : PureEnv ctx heap c) : 2 ^ 45 ≤ Usize.max := by
  have := hP.2.2.2.2.1
  unfold HeapRoom at this
  omega

/-- The tail of `sum`. -/
theorem ewTail_sum (hprim : LbPrimOut) {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hP : PureEnv ctx heap c) (place : eval.outcome.Place) (Φ : Frame) (ty : ir.syntax.Elem)
    (T : Elem) (ts vs : alloc.vec.Vec Usize) (reads1 : alloc.vec.Vec eval.outcome.Place)
    (xs : List Value)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (hT : ElemRep ty T)
    (hvs : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs)
    (hn : xs.length ≤ 2 ^ 30) (hside : FoldSide .add T xs) :
    (sumOut c Φ T xs = none ∧
      ∃ e, ewTail ctx heap place (eval.steps_lists.Kind.Sum ty) ts vs reads1 = .fail e) ∨
    (∃ o', sumOut c Φ T xs = some o' ∧
      ewTail ctx heap place (eval.steps_lists.Kind.Sum ty) ts vs reads1 ⦃ r =>
        ∃ o heap3, r = (eval.outcome.Stepped.Done reads1 o, heap3) ∧
          OutcomeRep ctx.program.exprs.nodes.val heap3.cells.val o o' ∧
          Grew ctx.program.exprs.nodes.val heap heap3 (3 * xs.length + 1) ⦄) := by
  unfold ewTail
  obtain ⟨⟨out, heap3⟩, hr, hg, hrep⟩ := spec_imp_exists
    (lb_sum_out_spec hprim (lb_purePre hP) (lb_room36 hP) place.frame Φ ty T
      (alloc.vec.Vec.deref vs) xs hn (lb_h45 hP) hside hΦ hT (lb_vals_rep hvs))
  dsimp only
  rw [hr]
  simp only [Std.bind_ok]
  cases out with
  | none =>
    left
    refine ⟨?_, .panic, rfl⟩
    cases hs : sumOut c Φ T xs with
    | none => rfl
    | some o' => rw [hs] at hrep; exact hrep.elim
  | some o =>
    right
    cases hs : sumOut c Φ T xs with
    | none => rw [hs] at hrep; exact hrep.elim
    | some o' =>
      rw [hs] at hrep
      refine ⟨o', rfl, ?_⟩
      exact (spec_ok _).mpr ⟨_, _, rfl, hrep, hg⟩

/-- The tail of `product`. -/
theorem ewTail_product (hprim : LbPrimOut) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hP : PureEnv ctx heap c) (place : eval.outcome.Place) (Φ : Frame)
    (ts vs : alloc.vec.Vec Usize) (reads1 : alloc.vec.Vec eval.outcome.Place)
    (xs : List Value)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (hvs : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs)
    (hn : xs.length ≤ 2 ^ 30) (T : Elem) (hside : FoldSide .mul T xs) :
    (productOut c Φ xs = none ∧
      ∃ e, ewTail ctx heap place eval.steps_lists.Kind.Product ts vs reads1 = .fail e) ∨
    (∃ o', productOut c Φ xs = some o' ∧
      ewTail ctx heap place eval.steps_lists.Kind.Product ts vs reads1 ⦃ r =>
        ∃ o heap3, r = (eval.outcome.Stepped.Done reads1 o, heap3) ∧
          OutcomeRep ctx.program.exprs.nodes.val heap3.cells.val o o' ∧
          Grew ctx.program.exprs.nodes.val heap heap3 (3 * xs.length + 2) ⦄) := by
  unfold ewTail
  obtain ⟨⟨out, heap3⟩, hr, hg, hrep⟩ := spec_imp_exists
    (lb_product_out_spec hprim (lb_purePre hP) (lb_room36 hP) place.frame Φ
      (alloc.vec.Vec.deref vs) xs hn (lb_h45 hP) T hside hΦ (lb_vals_rep hvs))
  dsimp only
  rw [hr]
  simp only [Std.bind_ok]
  cases out with
  | none =>
    left
    refine ⟨?_, .panic, rfl⟩
    cases hs : productOut c Φ xs with
    | none => rfl
    | some o' => rw [hs] at hrep; exact hrep.elim
  | some o =>
    right
    cases hs : productOut c Φ xs with
    | none => rw [hs] at hrep; exact hrep.elim
    | some o' =>
      rw [hs] at hrep
      refine ⟨o', rfl, ?_⟩
      exact (spec_ok _).mpr ⟨_, _, rfl, hrep, hg⟩

end Lemma.Link.Lists
