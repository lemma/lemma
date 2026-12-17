module
public import Proofs.Steps.GrowQuant
public import Proofs.Steps.ListsBStep

/-! The cells of `filter` and `sort` (`StepRefinesGrow.filter`, `StepRefinesGrow.sort`),
relative to the objects they intern: the elements of the list (`element`), the frame of each
element that the body is read in (`element_place`), and the objects of the outcome (`strict`,
`value_list`). The rule of the four kinds of `step_elementwise` is `ew_grow`; what each kind does
with the values read is its tail (`EWTailGrow`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1 Lemma.Link.Lists Lemma.Link.Apply
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (srcsOf)

/-- The loop `first_missing`, from the element `k0`: it adds no cell besides the elements and their
frames. -/
theorem fm_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place)
    (list : eval.steps_lists.ListAt) (expr : Usize)
    (Φ : Frame) (op xe : Expr) (x : Value) (ts' : List Ir.Thunk)
    (hmemo : MemoReads nodes heap memo es) (hwf : WfHeap nodes heap)
    (hprog : WfExprs nodes) (hroom : ListRoom heap)
    (hΦ : FrameRep nodes heap place.frame.val Φ)
    (hop : ExprRep nodes place.expr.val op) (hxe : ExprRep nodes expr.val xe)
    (hv : ValueRep nodes heap list.v.val x) (hts : x.asList? = some ts')
    (hn : list.n.val = ts'.length) (hn30 : ts'.length ≤ 2 ^ 30) (k0 : Usize) {S : List SObj}
    (hSe : ∀ y ∈ GrowObjs.elems ts', y ∈ S)
    (hSf : ∀ Φ' ∈ GrowObjs.extFrames op Φ ts', SObj.frame Φ' ∈ S) :
    eval.steps_lists.first_missing_loop heap memo place list expr k0 ⦃ r =>
      Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.steps_lists.first_missing_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Usize) => list.n.val - q.2.val)
    (inv := fun q => q.1 = heap)
  · rintro ⟨hp, k⟩ hh
    simp only at hh ⊢
    subst hh
    unfold eval.steps_lists.first_missing_loop.body
    by_cases hlt : k < list.n
    · have hk : k.val < ts'.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨t, heap1, i, q, heap2, he1, hri, hi, he2, hg, hqr, hm2, hsame⟩ :=
        lb_elem_place hp memo es place list.v k expr Φ op xe x ts' hmemo hwf hprog hroom hΦ hop
          hxe hv hts hn30 hk
      obtain ⟨og, hrg, hog⟩ := spec_imp_exists (s1_get_spec hg.2.1 hprog hm2 hqr)
      simp only [he1, hri, he2, hrg, Std.bind_ok, uncurry]
      cases hM : Memo.ofEntries es ⟨Φ.extend op ts'[k.val] (k.val + 1), xe⟩ with
      | none =>
        rw [hM] at hog
        cases og with
        | some o1 => exact hog.elim
        | none =>
          simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, spec_ok]
          exact elem_place_growS hp list.v k place.expr place.frame expr x ts' Φ op hwf hprog
            hroom hΦ hop hv hts hk hn30 hSe (hSf _ (extFrames_mem hk)) he1 hi he2
      | some o0 =>
        rw [hM] at hog
        cases og with
        | none => exact hog.elim
        | some o1 =>
          obtain ⟨-, hh2, -⟩ := hsame (by rw [hM]; simp)
          subst hh2
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte, spec_ok]
          exact ⟨trivial, by scalar_tac⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      exact grow_refl _ _ _
  · rfl

/-- The tail of a kind of `step_elementwise`, for the values `xs` of the elements that satisfy
`Sd`: for every list `S` that holds the objects of the outcome `F` gives and the objects `X` of the
kind, it panics where `F` gives none, or it adds no cell besides objects of `S`. -/
def EWTailGrow (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (place : eval.outcome.Place)
    (kind : eval.steps_lists.Kind) (c : Ctx) (Φ : Frame)
    (F : List Thunk → List Value → Option Outcome) (X : List Thunk → List Value → List SObj)
    (Sd : List Value → Prop) : Prop :=
  ∀ (ts vs : alloc.vec.Vec Usize) (reads1 : alloc.vec.Vec eval.outcome.Place)
    (ts' : List Thunk) (xs : List Value),
    List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap) (ids ts) ts' →
    List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap) (ids vs) xs →
    ts'.length ≤ 2 ^ 30 → xs.length = ts'.length → Sd xs → ∀ S : List SObj,
    (∀ y ∈ optObjs c Φ (F ts' xs) ++ X ts' xs, y ∈ S) →
    (F ts' xs = none ∧ ∃ e', ewTail ctx heap place kind ts vs reads1 = .fail e') ∨
    ewTail ctx heap place kind ts vs reads1 ⦃ r => Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄

/-- **The rule of the four kinds of `step_elementwise` adds no cell besides the elements of the
list, their frames, the objects of its outcome and those of its tail.** -/
theorem ew_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (Φ : Frame) (e l body : Expr) (xl xb : Usize)
    (kind : eval.steps_lists.Kind) (F : List Thunk → List Value → Option Outcome)
    (X : List Thunk → List Value → List SObj) (Sd : List Value → Prop)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val e)
    (hl : ExprRep ctx.program.exprs.nodes.val xl.val l)
    (hb : ExprRep ctx.program.exprs.nodes.val xb.val body)
    (hTail : EWTailGrow ctx heap place kind c Φ F X Sd)
    (hSd : ∀ x ts' os' xs, Memo.ofEntries es ⟨Φ, l⟩ = some (.val x) → x.asList? = some ts' →
      Gets (Memo.ofEntries es) (elementPlaces e Φ ts' body) os' →
      os'.mapM Outcome.value? = some xs → Sd xs)
    (hiff : ∀ M rs o, Step c M ⟨Φ, e⟩ rs o ↔ EWRule M Φ e l body F rs o) {S : List SObj}
    (hSe : ∀ y ∈ GrowObjs.elems (GrowObjs.listOf (Memo.ofEntries es) Φ l), y ∈ S)
    (hSf : ∀ Φ' ∈ GrowObjs.extFrames e Φ (GrowObjs.listOf (Memo.ofEntries es) Φ l),
      SObj.frame Φ' ∈ S)
    (hSx : ∀ x ts' os' xs, Memo.ofEntries es ⟨Φ, l⟩ = some (.val x) → x.asList? = some ts' →
      Gets (Memo.ofEntries es) (elementPlaces e Φ ts' body) os' →
      os'.mapM Outcome.value? = some xs → ∀ y ∈ X ts' xs, y ∈ S)
    (hSo : ∀ y ∈ stepObjs c (Memo.ofEntries es) ⟨Φ, e⟩, y ∈ S) :
    ∀ s heap', eval.steps_lists.step_elementwise ctx heap memo place { l := xl, expr := xb } kind
      0#usize = .ok (s, heap') → Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
  intro s heap' hstep
  suffices hout : Out (eval.steps_lists.step_elementwise ctx heap memo place
      { l := xl, expr := xb } kind 0#usize) True
      (fun r => Grow ctx.program.exprs.nodes.val S 0 heap r.2) by
    rcases hout with ⟨-, e', he'⟩ | hsp
    · rw [he'] at hstep
      simp at hstep
    · exact spec_at (P := fun r => Grow ctx.program.exprs.nodes.val S 0 heap r.2) hsp hstep
  obtain ⟨hmemo, hwf, hprog⟩ := lb_stepEnv_parts hE
  have hroom := listRoom_of_env hE
  have hP := lb_pureEnv_self hE
  unfold eval.steps_lists.step_elementwise
  have hlo := list_operand_spec heap memo es place.frame xl Φ l hmemo hwf hprog hΦ hl hroom
  rcases hlo with ⟨v, hv, hn, e', he⟩ | hlo
  · exact out_bind_fail trivial he
  refine out_bind hlo ?_
  rintro ⟨lr, heap1⟩ ⟨hh1, hmatch⟩
  have hh' : heap = heap1 := hh1.symm
  subst hh'
  cases lr with
  | Need p => exact out_ok (grow_refl _ _ _)
  | Pass p o => exact out_bind (lb_one_read p) (fun _ _ => out_ok (grow_refl _ _ _))
  | Elements p v n =>
    cases hm : Memo.ofEntries es ⟨Φ, l⟩ with
    | none => rw [hm] at hmatch; exact hmatch.elim
    | some om =>
      cases om with
      | violation ss hs => rw [hm] at hmatch; exact hmatch.elim
      | val x =>
        rw [hm] at hmatch
        obtain ⟨hpp, hvx, ts', hts, hn', hn30⟩ := hmatch
        have hlist : GrowObjs.listOf (Memo.ofEntries es) Φ l = ts' := by
          rw [listOf_of hm, asTs_of hts]
        rw [hlist] at hSe hSf
        have hfm : eval.steps_lists.first_missing_loop heap memo place { v, n } xb 0#usize ⦃ r =>
            FirstMissingPost ctx.program.exprs.nodes.val heap es e Φ ts' body (0#usize).val r ∧
              Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
          have h1 := lb_first_missing_loop_spec heap memo es place { v, n } xb Φ e body x ts'
            hmemo hwf hprog hroom hΦ hop hb hvx hts hn' hn30 0#usize
          have h2 := fm_grow heap memo es place { v, n } xb Φ e body x ts' hmemo hwf hprog hroom
            hΦ hop hb hvx hts hn' hn30 0#usize hSe hSf
          obtain ⟨r, hr, hp1⟩ := spec_imp_exists h1
          rw [hr] at h2 ⊢
          have h3 := (spec_ok _).1 h2
          exact (spec_ok _).2 ⟨hp1, h3⟩
        refine out_bind hfm ?_
        rintro ⟨fm, heap2⟩ ⟨hpost, hgr2⟩
        cases fm with
        | some qk =>
          obtain ⟨q, j⟩ := qk
          exact out_ok hgr2
        | none =>
          obtain ⟨hh2, hall⟩ := hpost
          have hh2' : heap = heap2 := hh2.symm
          subst hh2'
          refine out_bind (lb_element_reads_spec heap memo es place v n xb Φ e body x ts' hmemo
            hwf hprog hroom hΦ hop hb hvx hts (by omega) hn30
            (fun j hj _ => hall j hj (Nat.zero_le _))) ?_
          rintro ⟨⟨ts, elements, os⟩, heap3⟩ hpost
          obtain ⟨hh3, hts2, hel2, os', hos', hgets⟩ := hpost
          have hh3' : heap = heap3 := hh3.symm
          subst hh3'
          rw [hn', List.take_length] at hts2
          rw [hn', List.take_of_length_le (by rw [lb_elementPlaces_length])] at hel2 hgets
          refine out_bind (lb_one_read p) ?_
          intro reads hreads
          have hreads' : reads.val = [p] := hreads
          have hell : elements.val.length = ts'.length := by
            have := hel2.length_eq
            simpa [lb_elementPlaces_length] using this
          have hcap : reads.val.length + elements.val.length ≤ Usize.max := by
            rw [hreads', hell]
            have : Usize.max ≥ 2 ^ 31 := by scalar_tac
            simp
            omega
          refine out_bind (lb_ew_loop_spec elements reads hcap) ?_
          intro reads1 hreads1
          have hosl : os'.length = ts'.length := by
            have := s1_gets_length hgets
            simpa [lb_elementPlaces_length] using this
          have hrule : ∀ o, strict os' (F ts') = some o →
              Step c (Memo.ofEntries es) ⟨Φ, e⟩ (⟨Φ, l⟩ :: elementPlaces e Φ ts' body) o :=
            fun o ho => (hiff _ _ _).mpr (.inl ⟨ts', os', x, hm, hts, hgets, ho, rfl⟩)
          have hroom2 : heap.cells.val.length + 2 ≤ Usize.max := by
            have := hroom.1
            omega
          obtain ⟨sr, heapS, hsr, hgS, hspec⟩ := s1_spec_exists_pair
            (s1_strict hwf (s1_pure_room hP) (alloc.vec.Vec.deref os)
              (by rw [deref_val]; exact hos'))
          obtain ⟨sr2, heapS2, hsr2, hgrow⟩ := s1_spec_exists_pair
            (s1_strict_grow hwf hroom2 (alloc.vec.Vec.deref os)
              (by rw [deref_val]; exact hos'))
          rw [hsr] at hsr2
          obtain ⟨e1, e2⟩ := Prod.mk.inj (s1_ok_inj hsr2)
          subst e1 e2
          refine out_bind (lb_spec_of_ok hsr (rfl : (sr, heapS) = (sr, heapS))) ?_
          intro sr' hsr'
          subst hsr'
          cases sr with
          | Violation o =>
            obtain ⟨hnall, -⟩ := hspec
            refine out_ok (hgrow S fun y hy => hSo y ?_)
            cases hnd : Outcome.combined os' with
            | none => rw [hnd] at hy; simp [srcsOf] at hy
            | some o'' =>
              rw [hnd] at hy
              have hstrict : strict os' (F ts') = some o'' := by
                rw [lb_strict_needed hnall, hnd]
              rw [stepObjs_of_step (hrule o'' hstrict)]
              exact srcsOf_sub_outObjs c Φ o'' y hy
          | Values vs =>
            have hS : heap = heapS := (s1_strict_values_heap hsr).symm
            subst hS
            obtain ⟨xs, hxs, hvs⟩ := hspec
            have hxl : xs.length = ts'.length := by
              rw [lb_mapM_value_length hxs, hosl]
            show Out (ewTail ctx heap place kind ts vs reads1) _ _
            have hSt : ∀ y ∈ optObjs c Φ (F ts' xs) ++ X ts' xs, y ∈ S := by
              intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · exact hSo y (optObjs_sub_stepObjs (f := F ts') hrule (lb_strict_values hxs _)
                  y hy)
              · exact hSx x ts' os' xs hm hts hgets hxs y hy
            rcases hTail ts vs reads1 ts' xs hts2 hvs hn30 hxl (hSd x ts' os' xs hm hts hgets hxs)
                S hSt with ⟨-, e', he'⟩ | hspec2
            · exact .inl ⟨trivial, e', he'⟩
            · exact .inr hspec2

/-- The tail of `filter`. -/
theorem ewTailGrow_filter {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hP : PureEnv ctx heap c) (place : eval.outcome.Place) (Φ : Frame) :
    EWTailGrow ctx heap place eval.steps_lists.Kind.Filter c Φ
      (fun ts vs => some (.val (.list (keep ts vs)))) (fun _ _ => []) (fun _ => True) := by
  rintro ts vs reads1 ts' xs hts hvs hlen - - S hS
  right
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
  have hl1 : heap.cells.val.length + 2 ≤ Usize.max := by
    have := hP.2.2.2.2.1
    have := this.slack
    omega
  step with value_list_grow heap kept (keep ts' xs) hP.2.2.1 hl1 hl30 hkr
    (hS _ (by simp [optObjs, outObjs, operandObjs])) as ⟨i, heap3, hg, hv, hgr⟩
  exact hgr

/-- The tail of `sort`. -/
theorem ewTailGrow_sort {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hP : PureEnv ctx heap c) (place : eval.outcome.Place) (Φ : Frame) (desc : Bool) :
    EWTailGrow ctx heap place (eval.steps_lists.Kind.Sort desc) c Φ
      (fun ts vs => some (.val (.list (sortThunks desc ts vs)))) (fun _ _ => [])
      (fun xs => ∃ K : Elem, K.Ordered ∧ ∀ x ∈ xs, x.OfElem K) := by
  rintro ts vs reads1 ts' xs hts hvs hlen - hK S hS
  right
  unfold ewTail
  obtain ⟨sorted, hk, hkr⟩ := pure_sortThunks ctx heap c desc (alloc.vec.Vec.deref ts)
    (alloc.vec.Vec.deref vs) ts' xs hP (lb_thunks_rep hts) (lb_vals_rep hvs) hK
  dsimp only
  rw [hk]
  simp only [Std.bind_ok]
  have hl30 : sorted.val.length ≤ 2 ^ 30 := by
    have h1 := hkr.length_eq
    simp only [ids, List.length_map] at h1
    have h2 := lb_sortThunks_length desc ts' xs
    omega
  have hl1 : heap.cells.val.length + 2 ≤ Usize.max := by
    have := hP.2.2.2.2.1
    have := this.slack
    omega
  step with value_list_grow heap sorted (sortThunks desc ts' xs) hP.2.2.1 hl1 hl30 hkr
    (hS _ (by simp [optObjs, outObjs, operandObjs])) as ⟨i, heap3, hg, hv, hgr⟩
  exact hgr

/-- **`StepRefinesGrow.filter`**: `filter` adds no cell besides the elements of the list, their
frames and the objects of its outcome. -/
theorem stepGrow_filter : StepRefinesGrow.filter := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv hpl hfam - - - s heap' hstep S hS
  have hΦ := hpl.1
  simp only at hΦ
  cases e <;> simp only [Fam.filter] at hfam
  case filter le ce =>
    have hop := hpl.2
    simp only at hop
    have hin : ∀ y ∈ GrowObjs.filterSort (Memo.ofEntries es) ⟨Φ, .filter le ce⟩, y ∈ S :=
      fun y hy => hS y (List.mem_append_left _ hy)
    simp only [GrowObjs.filterSort] at hin
    cases hpl.2 with
    | filter hn hx hy =>
      rw [step_eq_filter hn] at hstep
      exact ew_grow henv place Φ (.filter le ce) le ce _ _ eval.steps_lists.Kind.Filter _
        (fun _ _ => []) _ hΦ hop hx hy (ewTailGrow_filter (lb_pureEnv_self henv) place Φ)
        (fun _ _ _ _ _ _ _ _ => trivial) (fun M rs o => ew_filter_iff c M Φ le ce rs o)
        (fun y hy => hin y (List.mem_append_left _ hy))
        (fun Φ' h => hin _ (List.mem_append_right _ (List.mem_map.mpr ⟨Φ', h, rfl⟩)))
        (fun _ _ _ _ _ _ _ _ y hy => by simp at hy)
        (fun y hy => hS y (List.mem_append_right _ hy)) s heap' hstep

/-- **`StepRefinesGrow.sort`**: `sort` adds no cell besides the elements of the list, their frames
and the objects of its outcome. -/
theorem stepGrow_sort : StepRefinesGrow.sort := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv hpl hfam - - hEx s heap' hstep S hS
  have hΦ := hpl.1
  simp only at hΦ
  cases e <;> simp only [Fam.sort] at hfam
  case sort le ke dir =>
    have hop := hpl.2
    simp only at hop
    have hin : ∀ y ∈ GrowObjs.filterSort (Memo.ofEntries es) ⟨Φ, .sort le ke dir⟩, y ∈ S :=
      fun y hy => hS y (List.mem_append_left _ hy)
    simp only [GrowObjs.filterSort] at hin
    cases hpl.2 with
    | sort hn hx hy =>
      rename_i d
      rw [step_eq_sort hn] at hstep
      cases d with
      | Asc =>
        exact ew_grow henv place Φ (.sort le ke (directionIr .Asc)) le ke _ _
          (eval.steps_lists.Kind.Sort false) _ (fun _ _ => []) _ hΦ hop hx hy
          (ewTailGrow_sort (lb_pureEnv_self henv) place Φ false) (hEx.sort _ _ _ rfl)
          (fun M rs o => ew_sort_iff c M Φ le ke (directionIr .Asc) rs o)
          (fun y hy => hin y (List.mem_append_left _ hy))
          (fun Φ' h => hin _ (List.mem_append_right _ (List.mem_map.mpr ⟨Φ', h, rfl⟩)))
          (fun _ _ _ _ _ _ _ _ y hy => by simp at hy)
          (fun y hy => hS y (List.mem_append_right _ hy)) s heap' hstep
      | Desc =>
        exact ew_grow henv place Φ (.sort le ke (directionIr .Desc)) le ke _ _
          (eval.steps_lists.Kind.Sort true) _ (fun _ _ => []) _ hΦ hop hx hy
          (ewTailGrow_sort (lb_pureEnv_self henv) place Φ true) (hEx.sort _ _ _ rfl)
          (fun M rs o => ew_sort_iff c M Φ le ke (directionIr .Desc) rs o)
          (fun y hy => hin y (List.mem_append_left _ hy))
          (fun Φ' h => hin _ (List.mem_append_right _ (List.mem_map.mpr ⟨Φ', h, rfl⟩)))
          (fun _ _ _ _ _ _ _ _ y hy => by simp at hy)
          (fun y hy => hS y (List.mem_append_right _ hy)) s heap' hstep

end Lemma.Link
