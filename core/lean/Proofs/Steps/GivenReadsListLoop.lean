module
public import Proofs.Steps.GivenReadsList

/-! Package F2-C3: the loop that reads the items of a supplied list in order (`reads_top`):
soundness (what the loop gives when it ends is a `ReadsSup`) and completeness (it ends with what a
derivation says). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The first part of `ReadsSupAtF`, for one result. -/
def RsfSoundC (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry)
    (Φ : Frame) (I : Instance) (l : Nat) (Tm T : Ty) (rv : ReqVal) (st : eval.outcome.Stepped)
    (heap' : eval.heap.Heap) : Prop :=
  HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
    CellsSmall heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + rv.cost ∧
    match st with
    | .Done rs o =>
      (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
        ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o' →
          ReadsSup c (Memo.ofEntries es) Φ I l Tm T rv rs' o'
    | .Need q =>
      ∃ πq, PlaceRep ctx.program.exprs.nodes.val heap'.cells.val q πq

/-- The second part of `ReadsSupAtF`. -/
def RsfCompleteC (ctx : eval.context.Ctx) (c : Ctx) (es : List Entry)
    (Φ : Frame) (I : Instance) (l : Nat) (Tm T : Ty) (rv : ReqVal)
    (run : Result (eval.outcome.Stepped × eval.heap.Heap)) : Prop :=
  ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
    ReadsSup c M' Φ I l Tm T rv rs' o' → o'.DimBounded →
    ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ rs o heap', run = .ok (.Done rs o, heap') ∧
        DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
    ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ q heap' πq, run = .ok (.Need q, heap') ∧
        PlaceRep ctx.program.exprs.nodes.val heap'.cells.val q πq ∧
        ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

theorem rsf_of_parts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {Φ : Frame} {I : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal}
    {run : Result (eval.outcome.Stepped × eval.heap.Heap)}
    (hs : ∀ st heap', run = .ok (st, heap') → RsfSoundC ctx heap c es Φ I l Tm T rv st heap')
    (hc : RsfCompleteC ctx c es Φ I l Tm T rv run) :
    ReadsSupAtF ctx heap c es Φ I l Tm T rv run := ⟨hs, hc⟩

/-- A partial specification of a loop: when it ends, its result satisfies `post`. -/
theorem gvr_loop_partial {α β : Type} (measure : α → Nat) (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hBody : ∀ x, inv x → ∀ r, body x = ok r →
      match r with
      | .done y => post y
      | .cont x' => inv x' ∧ measure x' < measure x) :
    ∀ (n : Nat) (x : α), measure x = n → inv x → ∀ y, loop body x = ok y → post y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hinv y hy
    unfold loop at hy
    obtain ⟨cf, hcf, hrest⟩ := gvr_bind_ok_inv hy
    have hb := hBody x hinv cf hcf
    cases cf with
    | done z =>
      have := Result.ok_injective hrest
      subst this
      exact hb
    | cont x' =>
      exact ih (measure x') (hx ▸ hb.2) x' rfl hb.1 y hrest


/-- The readings of the items of a list, from `reads_elem` at every heap. -/
theorem gvr_list_call (hElem : Helper.readsElem)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {s : eval.given.Sup} {Φ : Frame}
    {I : Instance} {l : Nat} {Tm : Ty} {e : ir.syntax.Elem} {E : Elem}
    (hE : StepEnvCore ctx heap c L memo es) (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap.cells.val s Φ I l Tm)
    (hel : ElemRep e E) (hdim : GvDimElem E) (ids : List Usize) (xs : List ReqVal) :
    SeqCall ctx heap c es Φ I l Tm E (fun u hk => eval.given.reads_elem ctx hk memo s e u) ids xs := by
  intro k u x hk hu hx hreq hext hwf hcs hbd hroom
  have hE' := gvr_stepEnv_ext hE hext hwf
  exact hElem ctx hk c L memo es s e u Φ I l Tm E x hE' hSz hMem (gvr_supRep_ext hext hS) hel
    (gv_reqValRep_ext hext hreq) hdim hbd hroom hcs

theorem gvr_costs_ge (xs : List ReqVal) : 4 * xs.length ≤ ReqVal.costs xs := by
  induction xs with
  | nil => simp [ReqVal.costs]
  | cons x xs ih =>
    have := gvr_cost_ge x
    simp only [ReqVal.costs, List.length_cons]
    omega

theorem gvr_list_cost {xs : List ReqVal} :
    (ReqVal.list xs).cost = 16 + 2 * xs.length + ReqVal.costs xs := by
  simp [ReqVal.cost]

theorem gvr_list_loop_sound (hElem : Helper.readsElem)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {f i d lb : Usize} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {Φ : Frame} {I : Instance} {l : Nat} {E : Elem}
    {xs : List ReqVal}
    (hE : StepEnvCore ctx heap c L memo es) (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap.cells.val
      ({ frame := f, «instance» := i, definition := d, label := lb,
         ty := ir.syntax.Ty.List e } : eval.given.Sup) Φ I l (.list E))
    (hel : ElemRep e E) (hdimE : GvDimElem E)
    (hit : List.Forall₂ (ReqValRep ctx.request.values.val heap.cells.val) (ids items) xs)
    (hshape : Shape c I.definition l (.list E) (.list xs))
    (htot2 : heap.cells.val.length + 16 + 2 * xs.length + ReqVal.costs xs + 8 < Usize.max)
    (hn : xs.length ≤ 2 ^ 30) (hall : ∀ y ∈ xs, y.cost + 64 ≤ 2 ^ 32)
    (hcs : CellsSmall heap) (st : eval.outcome.Stepped) (heap' : eval.heap.Heap)
    (hrun : eval.given.reads_top_loop0 ctx.program ctx.annotations ctx.request.values
      ctx.request.entries heap memo f i d lb e items e (alloc.vec.Vec.new eval.outcome.Place)
      (alloc.vec.Vec.new eval.outcome.Outcome) 0#usize = .ok (st, heap')) :
    RsfSoundC ctx heap c es Φ I l (.list E) (.list E) (.list xs) st heap' := by
  obtain ⟨hP, hWP, hwf, hδ⟩ := gvr_env_parts hE
  have htot : heap.cells.val.length + ReqVal.costs xs + 8 < Usize.max := by omega
  have hitl : items.val.length = xs.length := by
    have := hit.length_eq; simpa [ids] using this
  have hcall := gvr_list_call hElem hE hSz hMem hS hel hdimE (ids := items.val) (xs := xs)
  have hreq : SeqReq ctx heap items.val xs := by
    intro k u x' hu hx'
    have := given_forall₂_getElem? hit k
    have e1 : (ids items)[k]? = some u.val := by simp [ids, hu]
    rw [e1, hx'] at this
    exact ⟨this, hall x' (List.mem_of_getElem? hx')⟩
  unfold eval.given.reads_top_loop0 at hrun
  refine gvr_loop_partial (fun q => items.val.length - q.2.2.2.val)
    (fun q => q.2.2.2.val ≤ items.val.length ∧
      SoundSt ctx heap c es Φ I l (.list E) E xs q.2.2.2.val q.1 q.2.1.val q.2.2.1.val)
    (fun y => RsfSoundC ctx heap c es Φ I l (.list E) (.list E) (.list xs) y.1 y.2) _ ?_ _
    (heap, alloc.vec.Vec.new eval.outcome.Place, alloc.vec.Vec.new eval.outcome.Outcome, 0#usize)
    rfl ?_ (st, heap') hrun
  · rintro ⟨h1, rd, os1, j⟩ ⟨hj, hst⟩ r hr
    simp only at hj hst hr ⊢
    unfold eval.given.reads_top_loop0.body at hr
    by_cases hlt : j.val < items.val.length
    · have hcmp : j < alloc.vec.Vec.len items := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte] at hr
      have hx : items.val[j.val]? = some items.val[j.val] := List.getElem?_eq_getElem hlt
      rw [gv_index_ok hx] at hr
      simp only [bind_ok] at hr
      obtain ⟨⟨s1, h1'⟩, hF, hrest⟩ := gvr_bind_ok_inv hr
      simp only [uncurry] at hrest
      have hjx : j.val < xs.length := by omega
      obtain ⟨xj, hxj⟩ : ∃ xj, xs[j.val]? = some xj := ⟨_, List.getElem?_eq_getElem hjx⟩
      have hstep := seq_step_sound hcall hreq htot hx hxj hst hF
      cases s1 with
      | Need p =>
        simp only [eval.given.split, bind_ok] at hrest
        obtain rfl := (Result.ok_injective hrest).symm
        obtain ⟨e1, e2, e3, e4, e5⟩ := hstep
        dsimp only
        refine ⟨e1, e2, e3, ?_, e5⟩
        rw [gvr_list_cost]; omega
      | Done ra oa =>
        simp only [eval.given.split, bind_ok] at hrest
        have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
        obtain ⟨hext1, hwf1, hcs1, hlen1, rs', os', hrs, hos, hitems⟩ := hst
        obtain ⟨hext2, hwf2, hcs2, hlen2, rs'', os'', hrs2, hos2, hitems2⟩ := hstep
        have hroomR : rd.val.length + ra.val.length ≤ Usize.max := by
          have h1 := hrs2.length_eq
          have h2 := gvr_items_reads_len hitems2
          have h3 := gvr_costs_take_le xs (j.val + 1)
          simp only [List.length_append] at h1
          omega
        obtain ⟨reads1, hreads1, hv1⟩ := s1_spec_exists (gvr_append_top rd ra hroomR)
        rw [hreads1] at hrest
        simp only [bind_ok] at hrest
        have hosl : os1.val.length < Usize.max := by
          have h1 := hos.length_eq
          have h2 := gvr_items_length_eq hitems
          simp only [List.length_take] at h2
          omega
        obtain ⟨os2, hos2e, hv2⟩ := s1_spec_exists (alloc.vec.Vec.push_spec os1 oa hosl)
        rw [hos2e] at hrest
        simp only [bind_ok] at hrest
        obtain ⟨j1, hj1e, hj1⟩ := s1_spec_exists
          (show (j + 1#usize) ⦃ z => z.val = j.val + 1 ⦄ by step*)
        rw [hj1e] at hrest
        simp only [bind_ok] at hrest
        obtain rfl := (Result.ok_injective hrest).symm
        dsimp only
        refine ⟨⟨by omega, hext2, hwf2, hcs2, ?_, rs'', os'', ?_, ?_, ?_⟩, by omega⟩
        · rw [hj1]; exact hlen2
        · rw [hv1]; exact hrs2
        · rw [hv2]; exact hos2
        · rw [hj1]; exact hitems2
    · have hcmp : ¬ (j < alloc.vec.Vec.len items) := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte] at hr
      change gvrListFin h1 rd os1 = ok r at hr
      obtain ⟨hext1, hwf1, hcs1, hlen1, rs', os', hrs, hos, hitems⟩ := hst
      have hjn : j.val = xs.length := by omega
      have hT : xs.take j.val = xs := by rw [List.take_of_length_le]; omega
      rw [hT] at hlen1 hitems
      have hosl := gvr_items_length_eq hitems
      have hos1l : os1.val.length = xs.length := by rw [← hosl]; exact hos.length_eq
      have hcge := gvr_costs_ge xs
      obtain ⟨y, hy, st', heap2, o, o', rfl, rfl, hext3, hwf3, hcs3, hlen3, hrep3, hstr⟩ :=
        s1_spec_exists (gvr_list_fin ⟨hP, hWP, hwf1, hδ, hcs1⟩ rd os1 (by omega) (by omega) hos)
      rw [hy] at hr
      obtain rfl := (Result.ok_injective hr).symm
      have hpl : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap2.cells.val) rd.val rs' :=
        Lists.placesMono hext3 hrs
      dsimp only
      refine ⟨hext1.trans hext3, hwf3, hcs3, ?_, ⟨rs', o', hpl, hrep3⟩, ?_⟩
      · rw [gvr_list_cost]; omega
      · intro rs2 o2 hd
        have e1 := Lists.placesFun hd.1 hpl
        have e2 := Lists.outcomeFun hd.2 hrep3
        subst e1 e2
        exact ReadsSup.list hshape hitems hstr
  · refine ⟨by simp, List.prefix_refl _, hwf, hcs, by simp [ReqVal.costs], [], [], .nil, .nil, ReadsItems.nil⟩


theorem gvr_flatten_split {α : Type} (rl : List (List α)) (k : Nat) :
    rl.flatten = (rl.take k).flatten ++ (rl.drop k).flatten := by
  rw [← List.flatten_append, List.take_append_drop]

theorem gvr_dim_items {c : Ctx} {M' : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {E : Elem} {xs : List ReqVal} {rl : List (List Place)} {osAll : List Outcome}
    (hdimE : GvDimElem E) (hlen : osAll.length = xs.length)
    (hper : ∀ (k : Nat) (x : ReqVal), xs[k]? = some x → ∃ r o, rl[k]? = some r ∧
      osAll[k]? = some o ∧ ReadsSup c M' Φ I l Tm (.elem E) x r o) :
    ∀ o ∈ osAll, o.DimBounded := by
  intro o ho
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ho
  have hkl : k < xs.length := by
    have := (List.getElem?_eq_some_iff.mp hk).1; omega
  obtain ⟨x, hx⟩ : ∃ x, xs[k]? = some x := ⟨_, List.getElem?_eq_getElem hkl⟩
  obtain ⟨r, o', _, ho', hd⟩ := hper k x hx
  rw [hk] at ho'
  obtain rfl := Option.some.inj ho'
  exact gvr_readsSup_dim hdimE hd

end Lemma.Link
