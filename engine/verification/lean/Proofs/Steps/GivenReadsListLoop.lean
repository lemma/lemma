module
public import Proofs.Steps.GivenStable

/-! The loop that reads the items of a supplied list in order (`reads_top`):
soundness (what the loop gives when it ends is a `ReadsSup`) and completeness (it ends with what a
derivation says). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The first part of `ReadsSupAtF`, for one result. -/
def RsfSoundC (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry)
    (Φ : Frame) (I : Instance) (l : Nat) (Tm T : Ty) (rv : ReqVal) (cells reads : Nat)
    (st : eval.outcome.Stepped) (heap' : eval.heap.Heap) : Prop :=
  HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
    CellsSmall heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + cells ∧
    match st with
    | .Done rs o =>
      rs.val.length ≤ reads ∧
      (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
        ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o' →
          ReadsSup c (Memo.ofEntries es) Φ I l Tm T rv rs' o'
    | .Need q _ =>
      ∃ πq, PlaceRep ctx.program.exprs.nodes.val heap' q πq

/-- The second part of `ReadsSupAtF`. -/
def RsfCompleteC (ctx : eval.context.Ctx) (c : Ctx) (es : List Entry)
    (Φ : Frame) (I : Instance) (l : Nat) (Tm T : Ty) (rv : ReqVal)
    (run : Result (eval.outcome.Stepped × eval.heap.Heap)) : Prop :=
  ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
    ReadsSup c M' Φ I l Tm T rv rs' o' → o'.DimBounded →
    ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ rs o heap', run = .ok (.Done rs o, heap') ∧
        DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
    ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ q k heap' πq, run = .ok (.Need q k, heap') ∧
        PlaceRep ctx.program.exprs.nodes.val heap' q πq ∧
        ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

theorem rsf_of_parts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {Φ : Frame} {I : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal}
    {cells reads : Nat} {run : Result (eval.outcome.Stepped × eval.heap.Heap)}
    (hs : ∀ st heap', run = .ok (st, heap') →
      RsfSoundC ctx heap c es Φ I l Tm T rv cells reads st heap')
    (hc : RsfCompleteC ctx c es Φ I l Tm T rv run) :
    ReadsSupAtF ctx heap c es Φ I l Tm T rv cells reads run := ⟨hs, hc⟩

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
    obtain ⟨cf, hcf, hrest⟩ := s1_bind_ok_inv hy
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
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {known : eval.given.KnownPaths}
    {s : eval.given.Sup} {Φ : Frame}
    {I : Instance} {l : Nat} {Tm : Ty} {e : ir.syntax.Elem} {E : Elem}
    (hE : StepEnvCore ctx heap c memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    (hel : ElemRep e E) (hdim : GvDimElem E) (ids : List Usize) (xs : List ReqVal)
    (bs : List Nat) (hK : SeqKnown ctx heap c es I l E known bs xs) :
    SeqCall ctx heap c es Φ I l Tm E elemCells bs
      (fun u hk => eval.given.reads_elem ctx hk memo known s e u) ids xs := by
  intro k u x hk hu hx hreq hext hwf hcs hroom
  obtain ⟨hstep, hnm, hkn, n, hn, hnsum, hb⟩ := hK k x hx
  have hE' := ga_stepEnv_ext hE hext hwf
  exact ⟨_, hb, hElem ctx hk c memo es known s e u Φ I l Tm E x n hE' hPd hSz hMem
    (ga_supRep_ext hext hS) hel (gv_reqValRep_ext hext hreq) hdim hstep hnm
    (gv_knownRep_ext hext hkn) (gv_knownReads_ext hext hn) hnsum hroom hcs⟩

/-- The supplied member of a list type that `reads_top` reads the items of. -/
abbrev gvrSup (f i d lb : Usize) (e : ir.syntax.Elem) : eval.given.Sup :=
  { frame := f, «instance» := i, definition := d, label := lb, ty := ir.syntax.Ty.List e }

/-- After the first pass over `j` items: the heap extends the heap, within the cost of the items. -/
def FirstSt (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (xs : List ReqVal) (j : Nat)
    (hk : eval.heap.Heap) : Prop :=
  HeapExtends heap hk ∧ WfHeap ctx.program.exprs.nodes.val hk ∧ CellsSmall hk ∧
    hk.cells.val.length ≤ heap.cells.val.length + seqCells elemCells (xs.take j)

/-- The item `t` gave `Done` in the first pass, at a heap of `FirstSt`, and `hh` extends the heap it
left. -/
def FirstHist (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (known : eval.given.KnownPaths) (s : eval.given.Sup) (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (xs : List ReqVal)
    (t : Nat) (hh : eval.heap.Heap) : Prop :=
  ∃ (u : Usize) (ht ht' : eval.heap.Heap) (r : alloc.vec.Vec eval.outcome.Place)
    (o : eval.outcome.Outcome), items.val[t]? = some u ∧ FirstSt ctx heap xs t ht ∧
    eval.given.reads_elem ctx ht memo known s e u = ok (.Done r o, ht') ∧ HeapExtends ht' hh

theorem firstHist_mono {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {known : eval.given.KnownPaths}
    {s : eval.given.Sup} {e : ir.syntax.Elem} {items : alloc.vec.Vec Usize} {xs : List ReqVal}
    {t : Nat} {hh hh' : eval.heap.Heap} (h : FirstHist ctx heap memo known s e items xs t hh)
    (hx : HeapExtends hh hh') : FirstHist ctx heap memo known s e items xs t hh' := by
  obtain ⟨u, ht, ht', r, o, hu, hst, hrun, hx'⟩ := h
  exact ⟨u, ht, ht', r, o, hu, hst, hrun, HeapSpec.heapExtends_trans hx' hx⟩

/-- An item that gave `Done` in the first pass gives the same `Done` again, and leaves the heap, in
a heap that extends the heap it left and a memo that extends the memo. -/
theorem gvr_hist_stable
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {known : eval.given.KnownPaths}
    {s : eval.given.Sup} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {Φ : Frame} {I : Instance} {l : Nat} {E : Elem}
    {xs : List ReqVal}
    (hE : StepEnvCore ctx heap c memo es) (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l (.list E))
    (hel : ElemRep e E) (hdimE : GvDimElem E)
    (hit : List.Forall₂ (ReqValRep ctx.request.values.val heap) (ids items) xs)
    {t : Nat} {u : Usize} {ht ht' hh : eval.heap.Heap} {r : alloc.vec.Vec eval.outcome.Place}
    {o : eval.outcome.Outcome} (hu : items.val[t]? = some u) (hst : FirstSt ctx heap xs t ht)
    (hrun : eval.given.reads_elem ctx ht memo known s e u = ok (.Done r o, ht'))
    (hx' : HeapExtends ht' hh)
    {memo' : eval.outcome.Memo} {es' : List Entry} (hE' : StepEnvCore ctx hh c memo' es')
    (hpre : memo.entries.val <+: memo'.entries.val) :
    eval.given.reads_elem ctx hh memo' known s e u = ok (.Done r o, hh) := by
  obtain ⟨hx, hwf, hcs, hlen⟩ := hst
  have hg := given_forall₂_getElem? hit t
  have e1 : (ids items)[t]? = some u.val := by simp [ids, hu]
  rw [e1] at hg
  obtain ⟨x, hxs⟩ : ∃ x, xs[t]? = some x := by
    cases h : xs[t]? with
    | none => rw [h] at hg; exact hg.elim
    | some x => exact ⟨x, rfl⟩
  rw [hxs] at hg
  exact gv_reads_elem_stable ctx ht ht' hh c memo memo' es es' known s e u Φ I l (.list E) E x r o
    (ga_stepEnv_ext hE hx hwf) hSz hMem (ga_supRep_ext hx hS) hel (gv_reqValRep_ext hx hg) hdimE
    hrun hx' hE' hpre

/-- The second pass over the items of a list, in a heap where each of them gives `Done` and leaves
the heap: the heap stays, and an invariant of the places and the outcomes that each item keeps holds
at the end. -/
theorem gvr_second_pass {ctx : eval.context.Ctx} {memo : eval.outcome.Memo}
    {known : eval.given.KnownPaths} {f i d lb : Usize}
    {e : ir.syntax.Elem} {items : alloc.vec.Vec Usize} {hmid : eval.heap.Heap}
    (Inv : Nat → alloc.vec.Vec eval.outcome.Place → alloc.vec.Vec eval.outcome.Outcome → Prop)
    (hitem : ∀ (t : Nat) (u : Usize), items.val[t]? = some u →
      ∃ (r : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome),
        eval.given.reads_elem ctx hmid memo known
          (gvrSup f i d lb e) e u = ok (.Done r o, hmid))
    (hstep : ∀ (t : Nat) (u : Usize) (rd : alloc.vec.Vec eval.outcome.Place)
      (os : alloc.vec.Vec eval.outcome.Outcome) (r : alloc.vec.Vec eval.outcome.Place)
      (o : eval.outcome.Outcome), items.val[t]? = some u → Inv t rd os →
      eval.given.reads_elem ctx hmid memo known
        (gvrSup f i d lb e) e u = ok (.Done r o, hmid) →
      rd.val.length + r.val.length ≤ Usize.max ∧ os.val.length < Usize.max ∧
      ∀ (rd' : alloc.vec.Vec eval.outcome.Place) (os' : alloc.vec.Vec eval.outcome.Outcome),
        rd'.val = rd.val ++ r.val → os'.val = os.val ++ [o] → Inv (t + 1) rd' os')
    (j : Usize) (rd : alloc.vec.Vec eval.outcome.Place) (os : alloc.vec.Vec eval.outcome.Outcome)
    (hj : j.val ≤ items.val.length) (hI : Inv j.val rd os) :
    eval.given.reads_top_loop0_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
      ctx.request.entries ctx.request.first hmid memo known f i d lb e items e rd os j ⦃ r =>
      r.1 = hmid ∧ Inv items.val.length r.2.1 r.2.2 ⦄ := by
  unfold eval.given.reads_top_loop0_loop0
  apply loop.spec_decr_nat (measure := fun q => items.val.length - q.2.2.2.val)
    (inv := fun q => q.1 = hmid ∧ q.2.2.2.val ≤ items.val.length ∧
      Inv q.2.2.2.val q.2.1 q.2.2.1)
  · rintro ⟨h1, rd1, os1, j1⟩ ⟨hh1, hj1, hI1⟩
    simp only at hh1 hj1 hI1 ⊢
    rw [hh1]
    unfold eval.given.reads_top_loop0_loop0.body
    by_cases hlt : j1.val < items.val.length
    · have hcmp : j1 < alloc.vec.Vec.len items := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : items.val[j1.val]? = some items.val[j1.val] := List.getElem?_eq_getElem hlt
      rw [Lemma.Link.HeapSpec.vec_index_ok hx]
      simp only [bind_ok]
      obtain ⟨r, o, hF⟩ := hitem j1.val _ hx
      obtain ⟨hr1, hr2, hr3⟩ := hstep j1.val _ rd1 os1 r o hx hI1 hF
      have hF' : eval.given.reads_elem
          { program := ctx.program, annotations := ctx.annotations, tables := ctx.tables,
            request := { values := ctx.request.values, entries := ctx.request.entries,
                         first := ctx.request.first } }
          hmid memo known (gvrSup f i d lb e) e items.val[j1.val] =
          ok (eval.outcome.Stepped.Done r o, hmid) := hF
      rw [hF']
      simp only [eval.given.split, bind_ok, uncurry]
      obtain ⟨reads1, hreads1, hv1⟩ := s1_spec_exists (gvr_append_top rd1 r hr1)
      rw [hreads1]
      simp only [bind_ok]
      obtain ⟨os2, hos2e, hv2⟩ := s1_spec_exists (alloc.vec.Vec.push_spec os1 o hr2)
      rw [hos2e]
      simp only [bind_ok]
      obtain ⟨j2, hj2e, hj2⟩ := s1_spec_exists
        (show (j1 + 1#usize) ⦃ z => z.val = j1.val + 1 ⦄ by step*)
      rw [hj2e]
      simp only [bind_ok, spec_ok]
      refine ⟨⟨trivial, by omega, ?_⟩, by omega⟩
      rw [hj2]
      exact hr3 reads1 os2 hv1 hv2
    · have hcmp : ¬ (j1 < alloc.vec.Vec.len items) := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j1.val = items.val.length := by omega
      exact ⟨by simp, by rw [← this]; exact hI1⟩
  · exact ⟨rfl, hj, hI⟩

/-- What the second pass keeps for the soundness: the places and the outcomes of the first `t`
items stand for a reading of them. -/
def SecondSt (ctx : eval.context.Ctx) (hmid : eval.heap.Heap) (c : Ctx) (es : List Entry)
    (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (E : Elem) (bs : List Nat) (xs : List ReqVal)
    (t : Nat)
    (reads : alloc.vec.Vec eval.outcome.Place) (os : alloc.vec.Vec eval.outcome.Outcome) : Prop :=
  reads.val.length ≤ (bs.take t).sum ∧
  ∃ rs' os', List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val hmid) reads.val rs' ∧
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val hmid) os.val os' ∧
    ReadsItems c (Memo.ofEntries es) Φ I l Tm E (xs.take t) rs' os'

/-- **The second pass over all the items of a list**, after a first pass over all of them that
left the heap `hk`: the heap stays `hk`, and the places and the outcomes stand for a reading of
the items (`SecondSt`). -/
theorem gvr_second_pass_all (hElem : Helper.readsElem)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {known : eval.given.KnownPaths}
    {f i d lb : Usize} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {Φ : Frame} {I : Instance} {l : Nat} {E : Elem}
    {xs : List ReqVal}
    (hE : StepEnvCore ctx heap c memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap
      (gvrSup f i d lb e) Φ I l (.list E))
    (hel : ElemRep e E) (hdimE : GvDimElem E)
    (hit : List.Forall₂ (ReqValRep ctx.request.values.val heap) (ids items) xs)
    {bs : List Nat} (hK : SeqKnown ctx heap c es I l E known bs xs)
    (hbs : bs.sum ≤ Usize.max)
    (htot : heap.cells.val.length + seqCells elemCells xs + 64 ≤ Usize.max)
    {hk : eval.heap.Heap} (hext1 : HeapExtends heap hk) (hwf1 : WfHeap ctx.program.exprs.nodes.val hk)
    (hH : ∀ t < items.val.length, FirstHist ctx heap memo known (gvrSup f i d lb e) e items xs t hk) :
    eval.given.reads_top_loop0_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
      ctx.request.entries ctx.request.first hk memo known f i d lb e items e
      (alloc.vec.Vec.new eval.outcome.Place) (alloc.vec.Vec.new eval.outcome.Outcome) 0#usize ⦃ r =>
      r.1 = hk ∧ items.val.length ≤ xs.length ∧
        SecondSt ctx hk c es Φ I l (.list E) E bs xs items.val.length r.2.1 r.2.2 ⦄ := by
  have hcall := gvr_list_call hElem hE hPd hSz hMem hS hel hdimE items.val xs bs hK
  have hreq : SeqReq ctx heap items.val xs := by
    intro k u x' hu hx'
    have := given_forall₂_getElem? hit k
    have e1 : (ids items)[k]? = some u.val := by simp [ids, hu]
    rw [e1, hx'] at this
    exact this
  have hitl : items.val.length = xs.length := by
    have := hit.length_eq; simpa [ids] using this
  have hE1 := ga_stepEnv_ext hE hext1 hwf1
  have hitem : ∀ (t : Nat) (u : Usize), items.val[t]? = some u →
      ∃ (r : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome),
        eval.given.reads_elem ctx hk memo known
          (gvrSup f i d lb e) e u = ok (.Done r o, hk) := by
    intro t u hu
    have htl : t < items.val.length := (List.getElem?_eq_some_iff.mp hu).1
    obtain ⟨u', ht, ht', r, o, hu', hst', hrun', hx'⟩ := hH t (by omega)
    rw [hu] at hu'
    obtain rfl := Option.some.inj hu'
    exact ⟨r, o, gvr_hist_stable hE hSz hMem hS hel hdimE hit hu hst' hrun' hx'
      hE1 (List.prefix_refl _)⟩
  have hstep : ∀ (t : Nat) (u : Usize) (rd : alloc.vec.Vec eval.outcome.Place)
      (os : alloc.vec.Vec eval.outcome.Outcome) (r : alloc.vec.Vec eval.outcome.Place)
      (o : eval.outcome.Outcome), items.val[t]? = some u →
      (t ≤ xs.length ∧ SecondSt ctx hk c es Φ I l (.list E) E bs xs t rd os) →
      eval.given.reads_elem ctx hk memo known
        (gvrSup f i d lb e) e u = ok (.Done r o, hk) →
      rd.val.length + r.val.length ≤ Usize.max ∧ os.val.length < Usize.max ∧
      ∀ (rd' : alloc.vec.Vec eval.outcome.Place) (os' : alloc.vec.Vec eval.outcome.Outcome),
        rd'.val = rd.val ++ r.val → os'.val = os.val ++ [o] →
        (t + 1 ≤ xs.length ∧ SecondSt ctx hk c es Φ I l (.list E) E bs xs (t + 1) rd' os') := by
    intro t u rd os r o hu ⟨htl, hrdl, rs', os', hrs, hos, hitems⟩ hF
    have ht : t < items.val.length := (List.getElem?_eq_some_iff.mp hu).1
    obtain ⟨u', h0, h0', r0, o0, hu', hst0, hrun0, hx0⟩ := hH t (by omega)
    rw [hu] at hu'
    obtain rfl := Option.some.inj hu'
    have hrun1 := gvr_hist_stable hE hSz hMem hS hel hdimE hit hu hst0 hrun0 hx0
      hE1 (List.prefix_refl _)
    rw [hF] at hrun1
    obtain ⟨rfl, rfl⟩ : r = r0 ∧ o = o0 := by
      have := Prod.mk.inj (Result.ok_injective hrun1)
      cases this.1
      exact ⟨rfl, rfl⟩
    obtain ⟨xt, hxt⟩ : ∃ xt, xs[t]? = some xt := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hc1 := seqCells_take_succ (w := elemCells) hxt
    have hle := seqCells_take_le elemCells xs (t + 1)
    obtain ⟨hext0, hwf0, hcs0, hlen0⟩ := hst0
    obtain ⟨b, hb, hRS⟩ := hcall t u xt h0 hu hxt (hreq t u xt hu hxt) hext0 hwf0 hcs0
      (by unfold ReadRoom; omega)
    obtain ⟨-, -, -, -, hrl0, ⟨r', o', hd0⟩, hsup⟩ := hRS.1 (.Done r o) h0' hrun0
    have hb1 := sum_take_succ hb
    have hb2 := sum_take_le bs (t + 1)
    have hd : DoneRep ctx.program.exprs.nodes.val hk r o r' o' :=
      ⟨Lists.placesMono hx0 hd0.1, Lemma.Link.HeapSpec.heapExtends_outcome hx0 hd0.2⟩
    have hitems2 := gvr_items_snoc hitems (hsup r' o' hd0)
    have hT2 : xs.take (t + 1) = xs.take t ++ [xt] := by rw [List.take_add_one, hxt]; rfl
    have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
    refine ⟨?_, ?_, ?_⟩
    · omega
    · have h1 := hos.length_eq
      have h2 := gvr_items_length_eq hitems
      simp only [List.length_take] at h2
      have hil : items.val.length ≤ Usize.max := by scalar_tac
      omega
    · intro rdv osv hrd hos'
      refine ⟨by omega, by rw [hrd, List.length_append]; omega, rs' ++ r', os' ++ [o'], ?_, ?_, ?_⟩
      · rw [hrd]; exact List.rel_append hrs hd.1
      · rw [hos']; exact List.rel_append hos (.cons hd.2 .nil)
      · rw [hT2]; exact hitems2
  exact (gvr_second_pass (ctx := ctx) (memo := memo) (f := f) (i := i) (d := d) (lb := lb)
      (e := e) (items := items) (hmid := hk)
      (fun t rd os => t ≤ xs.length ∧ SecondSt ctx hk c es Φ I l (.list E) E bs xs t rd os)
      hitem hstep 0#usize (alloc.vec.Vec.new eval.outcome.Place)
      (alloc.vec.Vec.new eval.outcome.Outcome) (by simp)
      ⟨by simp, by simp [alloc.vec.Vec.new], [], [], .nil, .nil, by simpa using ReadsItems.nil⟩)

theorem gvr_list_loop_sound (hElem : Helper.readsElem)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {known : eval.given.KnownPaths}
    {f i d lb : Usize} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {Φ : Frame} {I : Instance} {l : Nat} {E : Elem}
    {xs : List ReqVal}
    (hE : StepEnvCore ctx heap c memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap
      (gvrSup f i d lb e) Φ I l (.list E))
    (hel : ElemRep e E) (hdimE : GvDimElem E)
    (hit : List.Forall₂ (ReqValRep ctx.request.values.val heap) (ids items) xs)
    (hshape : Shape c I.definition l (.list E) (.list xs))
    {bs : List Nat} (hK : SeqKnown ctx heap c es I l E known bs xs)
    (hbs : bs.sum ≤ Usize.max)
    (htot2 : ReadRoom heap (topCells (.list xs)))
    (hn : xs.length ≤ stepRoom)
    (hcs : CellsSmall heap) (st : eval.outcome.Stepped) (heap' : eval.heap.Heap)
    (hrun : eval.given.reads_top_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
      ctx.request.entries ctx.request.first heap memo known f i d lb e items e 0#usize = .ok (st, heap')) :
    RsfSoundC ctx heap c es Φ I l (.list E) (.list E) (.list xs) (topCells (.list xs)) bs.sum st
        heap' ∧
      ∀ q k, st = .Need q k → k.val < xs.length ∧ ∀ t < k.val,
        FirstHist ctx heap memo known (gvrSup f i d lb e) e items xs t heap' := by
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  have htot2' : heap.cells.val.length + (16 + 2 * xs.length + seqCells elemCells xs) + 64 ≤
      Usize.max := htot2
  have htot : heap.cells.val.length + seqCells elemCells xs + 64 ≤ Usize.max := by omega
  have htop : topCells (.list xs) = 16 + 2 * xs.length + seqCells elemCells xs := rfl
  have hitl : items.val.length = xs.length := by
    have := hit.length_eq; simpa [ids] using this
  have hcall := gvr_list_call hElem hE hPd hSz hMem hS hel hdimE items.val xs bs hK
  have hreq : SeqReq ctx heap items.val xs := by
    intro k u x' hu hx'
    have := given_forall₂_getElem? hit k
    have e1 : (ids items)[k]? = some u.val := by simp [ids, hu]
    rw [e1, hx'] at this
    exact this
  unfold eval.given.reads_top_loop0 at hrun
  refine gvr_loop_partial (fun q => items.val.length - q.2.val)
    (fun q => q.2.val ≤ items.val.length ∧ FirstSt ctx heap xs q.2.val q.1 ∧
      ∀ t < q.2.val, FirstHist ctx heap memo known (gvrSup f i d lb e) e items xs t q.1)
    (fun y => RsfSoundC ctx heap c es Φ I l (.list E) (.list E) (.list xs) (topCells (.list xs)) bs.sum
        y.1 y.2 ∧
      ∀ q k, y.1 = .Need q k → k.val < xs.length ∧ ∀ t < k.val,
        FirstHist ctx heap memo known (gvrSup f i d lb e) e items xs t y.2) _ ?_ _
    (heap, 0#usize) rfl ?_ (st, heap') hrun
  · rintro ⟨hk, j⟩ ⟨hj, hst, hH⟩ r hr
    simp only at hj hst hH hr ⊢
    obtain ⟨hext1, hwf1, hcs1, hlen1⟩ := hst
    unfold eval.given.reads_top_loop0.body at hr
    by_cases hlt : j.val < items.val.length
    · have hcmp : j < alloc.vec.Vec.len items := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte] at hr
      have hx : items.val[j.val]? = some items.val[j.val] := List.getElem?_eq_getElem hlt
      rw [Lemma.Link.HeapSpec.vec_index_ok hx] at hr
      simp only [bind_ok] at hr
      obtain ⟨⟨s1, h1⟩, hF, hrest⟩ := s1_bind_ok_inv hr
      simp only [uncurry] at hrest
      have hjx : j.val < xs.length := by omega
      obtain ⟨xj, hxj⟩ : ∃ xj, xs[j.val]? = some xj := ⟨_, List.getElem?_eq_getElem hjx⟩
      have hc1 := seqCells_take_succ (w := elemCells) hxj
      have hle := seqCells_take_le elemCells xs (j.val + 1)
      obtain ⟨b, hb, hRS⟩ := hcall j.val _ xj hk hx hxj (hreq j.val _ xj hx hxj) hext1 hwf1 hcs1
        (by unfold ReadRoom; omega)
      obtain ⟨h1e, h1w, h1c, h1l, hmatch⟩ := hRS.1 s1 h1 hF
      cases s1 with
      | Need p kp =>
        simp only [eval.given.split, bind_ok] at hrest
        obtain rfl := (Result.ok_injective hrest).symm
        dsimp only
        refine ⟨⟨HeapSpec.heapExtends_trans hext1 h1e, h1w, h1c, ?_, hmatch⟩, ?_⟩
        · rw [htop]; omega
        · intro q k hq
          cases hq
          exact ⟨by omega, fun t ht => firstHist_mono (hH t ht) h1e⟩
      | Done ra oa =>
        simp only [eval.given.split, bind_ok] at hrest
        obtain ⟨j1, hj1e, hj1⟩ := s1_spec_exists
          (show (j + 1#usize) ⦃ z => z.val = j.val + 1 ⦄ by step*)
        rw [hj1e] at hrest
        simp only [bind_ok] at hrest
        obtain rfl := (Result.ok_injective hrest).symm
        dsimp only
        refine ⟨⟨by omega, ⟨HeapSpec.heapExtends_trans hext1 h1e, h1w, h1c, ?_⟩, ?_⟩, by omega⟩
        · rw [hj1]; omega
        · intro t ht
          rw [hj1] at ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
          · exact firstHist_mono (hH t ht) h1e
          · exact ⟨_, hk, h1, ra, oa, hx, ⟨hext1, hwf1, hcs1, hlen1⟩, hF,
              HeapSpec.heapExtends_refl _⟩
    · have hcmp : ¬ (j < alloc.vec.Vec.len items) := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte] at hr
      have hjn : j.val = xs.length := by omega
      have hTk : xs.take j.val = xs := by rw [List.take_of_length_le]; omega
      rw [hTk] at hlen1
      obtain ⟨⟨h2, reads, os⟩, hsp, hh2, -, hss⟩ := s1_spec_exists
        (gvr_second_pass_all hElem hE hPd hSz hMem hS hel hdimE hit hK hbs htot hext1 hwf1
          (fun t ht => hH t (by omega)))
      simp only at hss hh2
      rw [hh2] at hsp
      rw [hsp] at hr
      simp only [bind_ok] at hr
      change gvrListFin hk reads os = ok r at hr
      obtain ⟨hrdl, rs', os', hrs, hos, hitems⟩ := hss
      rw [hitl, List.take_length] at hitems
      have hosl := gvr_items_length_eq hitems
      have hos1l : os.val.length = xs.length := by rw [← hosl]; exact hos.length_eq
      obtain ⟨y, hy, st', heap2, o, o', rfl, rfl, hext3, hwf3, hcs3, hlen3, hrep3, hstr⟩ :=
        s1_spec_exists (gvr_list_fin ⟨hP, hWP, hwf1, hδ, hcs1, hT⟩ reads os (by omega) (by omega) hos)
      rw [hy] at hr
      obtain rfl := (Result.ok_injective hr).symm
      have hpl : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap2) reads.val rs' :=
        Lists.placesMono hext3 hrs
      dsimp only
      refine ⟨⟨HeapSpec.heapExtends_trans hext1 hext3, hwf3, hcs3, ?_,
        hrdl.trans (sum_take_le bs _), ⟨rs', o', hpl, hrep3⟩, ?_⟩, fun q k hq => by cases hq⟩
      · rw [htop]; omega
      · intro rs2 o2 hd
        have e1 := Lists.placesFun hd.1 hpl
        have e2 := Lists.outcomeFun hd.2 hrep3
        subst e1 e2
        exact ReadsSup.list hshape hitems hstr
  · refine ⟨by simp, ⟨HeapSpec.heapExtends_refl _, hwf, hcs, by simp [seqCells]⟩,
      fun t ht => by simp at ht⟩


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
