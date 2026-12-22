module
public import Proofs.Steps.GivenReadsRange

/-! The reading of a supplied range. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- What the reading of each of the items of a sequence needs: one step can read the item, its
texts are named, its paths are known, and the places read on them are `bs` at most. -/
def SeqKnownWithin (cap : Nat) (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry)
    (I : Instance) (l : Nat) (E : Elem) (known : eval.given.KnownPaths) (bs : List Nat)
    (xs : List ReqVal) : Prop :=
  ∀ (k : Nat) (x : ReqVal), xs[k]? = some x → ReqStepRoom x ∧ x.Named ∧
    KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es)
      (Shape c I.definition l (.elem E) x) known x ∧
    ∃ n, List.Forall₂ (KnownReads heap known) x.pathsRead n ∧ n.sum ≤ cap ∧
      bs[k]? = some (n.sum + n.length)

abbrev SeqKnown := SeqKnownWithin pathsRoom

/-- The readings of the ends of a range, from `reads_leaf` at every heap. -/
theorem gvr_range_call (hLeaf : Helper.readsLeaf)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {known : eval.given.KnownPaths}
    {s : eval.given.Sup} {Φ : Frame}
    {I : Instance} {l : Nat} {Tm : Ty} {en : ir.syntax.Elem} {E : Elem}
    (hE : StepEnvCore ctx heap c memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    (hel : ElemRep en E) (hnr : ∀ r, E ≠ .range r) (ids : List Usize) (xs : List ReqVal)
    (bs : List Nat) (hK : SeqKnown ctx heap c es I l E known bs xs) :
    SeqCall ctx heap c es Φ I l Tm E leafCells bs
      (fun u hk => eval.given.reads_leaf ctx hk memo known s (leafKind en) u) ids xs := by
  intro k u x hk hu hx hreq hext hwf hcs hroom
  obtain ⟨hstep, hnm, hkn, n, hn, hnsum, hb⟩ := hK k x hx
  have hE' := ga_stepEnv_ext hE hext hwf
  exact ⟨_, hb, hLeaf ctx hk c memo es known s en u Φ I l Tm E x n hE' hPd hSz hMem
    (ga_supRep_ext hext hS) hel hnr (gv_reqValRep_ext hext hreq) hstep hnm
    (gv_knownRep_ext hext hkn) (gv_knownReads_ext hext hn) hnsum hroom hcs⟩

/-- The end of a range that has its shape names the paths of an amount. -/
theorem gvr_end_paths {c : Ctx} {d l : Nat} {rr : RangeOf} {x : ReqVal}
    (h : Shape c d l (.elem rr.elem) x) : x.pathsRead = amountPaths x := by
  cases rr <;> cases h <;> simp [ReqVal.pathsRead, itemPaths, amountPaths]


theorem gvr_dim_range {rr : RangeOf} (h : GvDimElem (.range rr)) : GvDimElem rr.elem := by
  cases rr with
  | number => simp [RangeOf.elem, GvDimElem]
  | measure m => simpa [RangeOf.elem, GvDimElem] using h

theorem gvr_reads_range (hRaise : GvRaise) (hLeaf : Helper.readsLeaf)
    (hShapeElem : GvShapeElem) (hRO : GvRangeOut)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {known : eval.given.KnownPaths}
    {s : eval.given.Sup} {r : ir.syntax.RangeOf}
    {id : Usize} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty} {rr : RangeOf} {rv : ReqVal}
    {ns : List Nat}
    (hE : StepEnvCore ctx heap c memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    (hEl : ElemRep (.Range r) (.range rr))
    (hrv : ReqValRep ctx.request.values.val heap id.val rv) (hdim : GvDimElem (.range rr))
    (hstep : ReqStepRoom rv) (hnm : rv.Named)
    (hkn : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es)
      (Shape c I.definition l (.elem (.range rr)) rv) known rv)
    (hns : List.Forall₂ (KnownReads heap known) rv.pathsRead ns)
    (hnsum : ns.sum ≤ pathsRoom)
    (hhelper : ReadRoom heap (elemCells rv)) (hcs : CellsSmall heap) :
    ReadsSupAtF ctx heap c es Φ I l Tm (.elem (.range rr)) rv (elemCells rv)
      (ns.sum + ns.length) (eval.given.reads_elem ctx heap memo known s (.Range r) id) := by
  have hroom := hhelper
  unfold ReadRoom at hroom
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  have hrr : RangeOfRep r rr := hEl
  obtain ⟨rvR, hget⟩ := Lemma.Machine.reqValRep_node hrv
  unfold eval.given.reads_elem
  dsimp only
  rw [Lemma.Link.HeapSpec.vec_index_ok hget]
  simp only [bind_ok]
  obtain ⟨bsh, hb, hiff⟩ := hShapeElem ctx heap c memo es known _ s (.Range r) id rvR Φ I l Tm
    (.range rr) rv hE hMem hS hEl hget hrv hnm hkn
  rw [hb]
  simp only [bind_ok]
  by_cases hbb : bsh = true
  · have hshape := hiff.mp hbb
    simp only [hbb, ↓reduceIte]
    have hshape0 := hshape
    cases hshape with
    | @range rr' x y ha hb' =>
      cases hrv with
      | @range _ a b1 _ _ h hx hy =>
        rw [hget] at h
        obtain rfl := Option.some.inj h
        dsimp only
        obtain ⟨en, hen, hel, hnr⟩ := gvr_range_end hrr
        rw [hen]
        simp only [bind_ok]
        have hsx : ReqVal.Sub x (.range x y) := .single (by simp [ReqVal.parts])
        have hsy : ReqVal.Sub y (.range x y) := .single (by simp [ReqVal.parts])
        have hns' : List.Forall₂ (KnownReads heap known) (amountPaths x ++ amountPaths y) ns := by
          simpa [ReqVal.pathsRead, itemPaths] using hns
        obtain ⟨nsA, nsB, rfl, hnA, hnB⟩ := gvr_forall₂_split hns'
        have hlA : nsA.length ≤ stepRoom := by
          rw [← hnA.length_eq, amountPaths_length]; exact (hstep.sub hsx).amountUnits_le
        have hlB : nsB.length ≤ stepRoom := by
          rw [← hnB.length_eq, amountPaths_length]; exact (hstep.sub hsy).amountUnits_le
        simp only [List.sum_append, List.length_append] at hnsum ⊢
        have hK : SeqKnown ctx heap c es I l rr.elem known
            [nsA.sum + nsA.length, nsB.sum + nsB.length] [x, y] := by
          intro k x' hx'
          match k, hx' with
          | 0, hx' =>
            simp at hx'; subst hx'
            exact ⟨hstep.sub hsx, by cases hnm; assumption,
              (hkn.sub (y := x) (fun k hk => by
                have hk' : k ∈ x.pathsRead := hk
                rw [gvr_end_paths ha] at hk'
                show k ∈ (ReqVal.range x y).pathsRead
                simp [ReqVal.pathsRead, itemPaths, hk'])).of_holds hshape0,
              nsA, by rw [gvr_end_paths ha]; exact hnA, by omega, rfl⟩
          | 1, hx' =>
            simp at hx'; subst hx'
            exact ⟨hstep.sub hsy, by cases hnm; assumption,
              (hkn.sub (y := y) (fun k hk => by
                have hk' : k ∈ y.pathsRead := hk
                rw [gvr_end_paths hb'] at hk'
                show k ∈ (ReqVal.range x y).pathsRead
                simp [ReqVal.pathsRead, itemPaths, hk'])).of_holds hshape0,
              nsB, by rw [gvr_end_paths hb']; exact hnB, by omega, rfl⟩
          | k + 2, hx' => simp at hx'
        have hcall := gvr_range_call hLeaf hE hPd hSz hMem hS hel hnr [a, b1] [x, y] _ hK
        have hreq : SeqReq ctx heap [a, b1] [x, y] := by
          intro k u x' hu hx'
          match k, hu, hx' with
          | 0, hu, hx' => simp at hu hx'; subst hu hx'; exact hx
          | 1, hu, hx' => simp at hu hx'; subst hu hx'; exact hy
          | k + 2, hu, hx' => simp at hu
        have htot : heap.cells.val.length + seqCells leafCells [x, y] + 64 ≤ Usize.max := by
          simp only [elemCells, seqCells, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at hroom ⊢
          omega
        have hmax : 4294967295 ≤ Usize.max := by scalar_tac
        have hdimE := gvr_dim_range hdim
        refine ⟨?_, ?_⟩
        · intro st heap' hrun
          obtain ⟨⟨s1, heap1⟩, hF1, hrest⟩ := s1_bind_ok_inv hrun
          have hst0 : SoundSt ctx heap c es Φ I l Tm rr.elem leafCells
              [nsA.sum + nsA.length, nsB.sum + nsB.length] [x, y] 0 heap [] [] :=
            ⟨HeapSpec.heapExtends_refl _, hwf, hcs, by simp [seqCells], by simp, [], [], .nil,
              .nil, ReadsItems.nil⟩
          have h1 := seq_step_sound hcall hreq htot (k := 0) (u := a) (x := x) (by simp)
            (by simp) hst0 hF1
          simp only [uncurry] at hrest
          cases s1 with
          | Need p _ =>
            simp only [eval.given.split, bind_ok] at hrest
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrest)
            obtain ⟨e1, e2, e3, e4, e5⟩ := h1
            refine ⟨e1, e2, e3, ?_, e5⟩
            simp only [elemCells, seqCells, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at e4 ⊢
            omega
          | Done ra oa =>
            simp only [eval.given.split, bind_ok] at hrest
            obtain ⟨⟨s2, heap2⟩, hF2, hrest2⟩ := s1_bind_ok_inv hrest
            have h2 := seq_step_sound hcall hreq htot (k := 1) (u := b1) (x := y) (by simp)
              (by simp) h1 hF2
            simp only [uncurry] at hrest2
            cases s2 with
            | Need p _ =>
              simp only [bind_ok] at hrest2
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrest2)
              obtain ⟨e1, e2, e3, e4, e5⟩ := h2
              refine ⟨e1, e2, e3, ?_, e5⟩
              simp only [elemCells, seqCells, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil] at e4 ⊢
              omega
            | Done rb ob =>
              simp only [bind_ok] at hrest2
              obtain ⟨hext2, hwf2, hcs2, hlen2, hrd2, rs', os', hrs, hos, hitems⟩ := h2
              simp only [List.take_succ_cons, List.take_nil] at hitems
              have hlen2' : heap2.cells.val.length ≤
                  heap.cells.val.length + leafCells x + leafCells y := by
                simpa [seqCells, Nat.add_assoc] using hlen2
              have hrd2' : ra.val.length + rb.val.length ≤
                  nsA.sum + nsA.length + (nsB.sum + nsB.length) := by
                simpa using hrd2
              obtain ⟨r1, o1, r2, o2, hrs12, hos12, hx1, hy1⟩ := gvr_items_two hitems
              subst hrs12 hos12
              simp only [List.nil_append] at hrs hos
              have hoa : OutcomeRep ctx.program.exprs.nodes.val heap2 oa o1 :=
                (List.forall₂_cons.mp hos).1
              have hob : OutcomeRep ctx.program.exprs.nodes.val heap2 ob o2 :=
                (List.forall₂_cons.mp (List.forall₂_cons.mp hos).2).1
              have hl : ra.val.length + rb.val.length ≤ Usize.max := by omega
              have hfin := gvr_range_fin hRO ⟨hP, hWP, hwf2, hδ, hcs2, hT⟩
                (by simp only [elemCells] at hroom; omega) hl hoa hob
              change gvrRangeFin heap2 ra rb oa ob = ok (st, heap') at hrest2
              obtain ⟨r3, heap3, hr3, reads, o, o', rfl, hreads, hext3, hwf3, hcs3, hlen3, hrep3,
                hstr⟩ := s1_spec_exists_pair hfin
              rw [hr3] at hrest2
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrest2)
              have hpl : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap3)
                  reads.val (r1 ++ r2) := by
                rw [hreads]
                exact Lists.placesMono hext3 hrs
              refine ⟨(HeapSpec.heapExtends_trans hext2 hext3), hwf3, hcs3, ?_, ?_,
                ⟨r1 ++ r2, o', ⟨hpl, hrep3⟩⟩, ?_⟩
              · simp only [elemCells]; omega
              · rw [hreads, List.length_append]; omega
              · intro rs'' o'' hd
                have e1 := Lists.placesFun hd.1 hpl
                have e2 := Lists.outcomeFun hd.2 hrep3
                subst e1 e2
                exact ReadsSup.range hshape0 hx1 hy1 hstr
        · intro M' rs' o' hM hd hdb
          cases hd with
          | wrong hh => exact absurd hshape0 hh
          | range hs ha' hb'' ho =>
            rename_i ra' rb' oa' ob'
            have hrl : ∀ (k : Nat) (x0 : ReqVal), [x, y][k]? = some x0 →
                ∃ r o, [ra', rb'][k]? = some r ∧ [oa', ob'][k]? = some o ∧
                  ReadsSup c M' Φ I l Tm (.elem rr.elem) x0 r o := by
              intro k x0 hk
              match k, hk with
              | 0, hk => simp at hk; subst hk; exact ⟨ra', oa', rfl, rfl, ha'⟩
              | 1, hk => simp at hk; subst hk; exact ⟨rb', ob', rfl, rfl, hb''⟩
              | k + 2, hk => simp at hk
            have hdb2 : ∀ o ∈ [oa', ob'], o.DimBounded := by
              intro o ho'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
              rcases ho' with rfl | rfl
              · exact gvr_readsSup_dim hdimE ha'
              · exact gvr_readsSup_dim hdimE hb''
            have hst0 : CompSt ctx heap es leafCells
                [nsA.sum + nsA.length, nsB.sum + nsB.length] [x, y] [ra', rb'] [oa', ob'] 0 heap
                [] [] :=
              ⟨HeapSpec.heapExtends_refl _, hwf, hcs, by simp [seqCells], by simp, by simp, .nil,
                .nil⟩
            obtain ⟨rk, ko, hrk, hko, hDone1, hNeed1⟩ := seq_step_complete hcall hreq htot hM hdb2
              hrl (k := 0) (u := a) (x := x) (by simp) (by simp) hst0
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hrk hko
            subst hrk hko
            constructor
            · intro hall
              have hall1 : ∀ r ∈ ra', Memo.ofEntries es r ≠ none :=
                fun r hr => hall r (List.mem_append_left _ hr)
              have hall2 : ∀ r ∈ rb', Memo.ofEntries es r ≠ none :=
                fun r hr => hall r (List.mem_append_right _ hr)
              obtain ⟨r1v, o1v, heap1, hF1, hst1⟩ := hDone1 hall1
              obtain ⟨rk2, ko2, hrk2, hko2, hDone2, hNeed2⟩ := seq_step_complete hcall hreq htot
                hM hdb2 hrl (k := 1) (u := b1) (x := y) (by simp) (by simp) hst1
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
                at hrk2 hko2
              subst hrk2 hko2
              obtain ⟨r2v, o2v, heap2, hF2, hst2⟩ := hDone2 hall2
              obtain ⟨hext2, hwf2, hcs2, hlen2, hrd2, hmem2, hrs2, hos2⟩ := hst2
              have hlen2' : heap2.cells.val.length ≤
                  heap.cells.val.length + leafCells x + leafCells y := by
                simpa [seqCells, Nat.add_assoc] using hlen2
              have hrd2' : r1v.val.length + r2v.val.length ≤
                  nsA.sum + nsA.length + (nsB.sum + nsB.length) := by
                simpa using hrd2
              simp only [List.take_succ_cons, List.take_nil, List.nil_append, List.flatten_cons,
                List.flatten_nil, List.append_nil] at hrs2 hos2
              have hoa : OutcomeRep ctx.program.exprs.nodes.val heap2 o1v oa' :=
                (List.forall₂_cons.mp hos2).1
              have hob : OutcomeRep ctx.program.exprs.nodes.val heap2 o2v ob' :=
                (List.forall₂_cons.mp (List.forall₂_cons.mp hos2).2).1
              have hl : r1v.val.length + r2v.val.length ≤ Usize.max := by omega
              have hfin := gvr_range_fin hRO ⟨hP, hWP, hwf2, hδ, hcs2, hT⟩
                (by simp only [elemCells] at hroom; omega) hl hoa hob
              obtain ⟨r3, heap3, hr3, reads, o, o'', rfl, hreads, hext3, hwf3, hcs3, hlen3, hrep3,
                hstr⟩ := s1_spec_exists_pair hfin
              have e3 : o'' = o' := Option.some.inj (hstr.symm.trans ho)
              subst e3
              refine ⟨reads, o, heap3, ?_, ?_, ?_⟩
              · rw [hF1]
                simp only [uncurry, bind_ok, eval.given.split]
                rw [hF2]
                simp only [uncurry, bind_ok]
                exact hr3
              · rw [hreads]
                exact Lists.placesMono hext3 hrs2
              · exact hrep3
            · intro hnot
              by_cases hall1 : ∀ r ∈ ra', Memo.ofEntries es r ≠ none
              · obtain ⟨r1v, o1v, heap1, hF1, hst1⟩ := hDone1 hall1
                obtain ⟨rk2, ko2, hrk2, hko2, hDone2, hNeed2⟩ := seq_step_complete hcall hreq htot
                  hM hdb2 hrl (k := 1) (u := b1) (x := y) (by simp) (by simp) hst1
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
                  at hrk2 hko2
                subst hrk2 hko2
                have hall2 : ¬ ∀ r ∈ rb', Memo.ofEntries es r ≠ none := by
                  intro h
                  apply hnot
                  intro r hr
                  rcases List.mem_append.mp hr with h' | h'
                  · exact hall1 r h'
                  · exact h r h'
                obtain ⟨q, kq, heap2, hF2, hneed, πq, pre, post, hq, hrkp, hnone, hpre⟩ := hNeed2 hall2
                refine ⟨q, 0#usize, heap2, πq, ?_, hq, ra' ++ pre, post, ?_, hnone, ?_⟩
                · rw [hF1]
                  simp only [uncurry, bind_ok, eval.given.split]
                  rw [hF2]
                  simp only [uncurry, bind_ok]
                · rw [hrkp]; simp
                · intro r hr
                  rcases List.mem_append.mp hr with h' | h'
                  · exact hall1 r h'
                  · exact hpre r h'
              · obtain ⟨q, kq, heap1, hF1, hneed, πq, pre, post, hq, hrkp, hnone, hpre⟩ := hNeed1 hall1
                refine ⟨q, 0#usize, heap1, πq, ?_, hq, pre, post ++ rb', ?_, hnone, hpre⟩
                · rw [hF1]
                  simp only [uncurry, bind_ok, eval.given.split]
                · rw [hrkp]; simp
  · have hbf : bsh = false := by simpa using hbb
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hn : ¬ Shape c I.definition l (.elem (.range rr)) rv := fun h => hbb (hiff.mpr h)
    have hcost := gvr_cost_ge rv
    have hce : leafCells rv ≤ elemCells rv := by
      cases rv with
      | range a b => have := gvr_cost_ge a; show 4 ≤ 2 + leafCells a + leafCells b; omega
      | _ => simp [elemCells]
    obtain ⟨o, heap', hr, hext, hlen', hcs', hwf', ho⟩ :=
      gvr_wrong hRaise hE hS (by omega) hcs
    rw [hr]
    exact rsf_const rfl hext hwf' hcs' (by omega) ho (.wrong hn)
      (fun M' rs' o' d => readsSup_unshaped hn d)


theorem helper_readsElem_proof (hRaise : GvRaise) (hShapeLeaf : GvShapeLeaf)
    (hShapeElem : GvShapeElem) (hAmount : Helper.readsAmountNamed)
    (hRU : GvRatioUnitSize) : Helper.readsElem := by
  intro ctx heap c memo es known s e id Φ I l Tm E rv ns hE hPd hSz hMem hS hEl hrv hdim hstep hnm
    hkn hns hnsum hroom hcs
  by_cases hr : ∃ rr, E = .range rr
  · obtain ⟨rr, rfl⟩ := hr
    cases e with
    | Range r =>
      exact gvr_reads_range hRaise (helper_readsLeaf_proof hRaise hShapeLeaf hAmount hRU)
        hShapeElem gvRangeOut_proof hE hPd hSz hMem hS hEl hrv hdim hstep hnm hkn hns hnsum hroom
        hcs
    | _ => simp [ElemRep] at hEl
  · have hnr : ∀ r, E ≠ .range r := fun r h => hr ⟨r, h⟩
    have hne : ∀ r, e ≠ .Range r := by
      intro r h
      subst h
      cases E <;> simp [ElemRep] at hEl
      exact hr ⟨_, rfl⟩
    rw [gvr_elem_leaf hne]
    have hec : leafCells rv ≤ elemCells rv := by
      cases rv with
      | range a b => have := gvr_cost_ge a; show 4 ≤ 2 + leafCells a + leafCells b; omega
      | _ => simp [elemCells]
    exact rsf_mono_cells hec (helper_readsLeaf_proof hRaise hShapeLeaf hAmount hRU ctx heap c
      memo es known s e id Φ I l Tm E rv ns hE hPd hSz hMem hS hEl hnr hrv hstep hnm hkn hns hnsum
      (by unfold ReadRoom at hroom ⊢; omega) hcs)

end Lemma.Link
