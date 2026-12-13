module
public import Proofs.Query.RoomCountCloseTerms
public import Proofs.Query.RustCloseGlobalsRun
public import Proofs.Query.RustCloseBaseL
public import Proofs.Query.RustCloseKeys

/-! Route B, layer 6 (rd-run-20): **`Machine::globals` in the ledger**. The first loop
(`globals_follow_specL`) asks the world whether the closure follows each place of the global reads
and interns the path of its innermost root; the other loops (`globals_edges_spec`,
`globals_meet_spec`) intern only keys `zeroToOne` of the roots they meet (`NewKeysIn`). Each new key
an object of the universe (the covers), the heap grows as a step of the world in the ledger
(`mstepL_newKeys`). The world needs no room premise: the ledger bounds it. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomLedger
  Lemma.Ir.Closure

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {wid : Bool} {G : List Key → Prop}

/-- **A larger heap, each new cell the cell of a key of `X`, every nonempty key of `X` an object of
the universe or charged against the table**, is a step of the world of the run. -/
theorem mstepL_newKeys {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T)
    (he : HeapExtends heap heap') (hw' : WfHeap nodes heap') (hcs' : CellsSmall heap')
    {X : Key → Prop} (hn : NewKeysIn heap heap' X)
    (hU : ∀ k, X k → k ≠ [] → SObj.key k ∈ Λ.U.obj ∨ SObj.key k ∈ Λ.U.robj T) :
    MStepL nodes Λ ctx w wid G W heap ps T W heap' ps T :=
  mstepL_heap hM he hw' hcs' fun _ _ hl => by
    obtain ⟨ks, hnd, hks, hc⟩ := newKeysIn_count hw' he hn
    refine ⟨_, ledger_growR hl he (os := ks.map SObj.key) (hnd.map fun _ _ h => by injection h) ?_ ?_ ?_
      (by rw [List.length_map]; exact hc)⟩
    · intro o ho
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp ho
      by_cases h0 : k' = []
      · subst h0
        exact absurd (PathRep.nil hM.wf.1) ((hks _ hk').2.1 0)
      · exact hU k' (hks k' hk').1 h0
    · intro o ho
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp ho
      exact (hks k' hk').2.2
    · intro o ho i hi
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp ho
      exact (hks k' hk').2.1 i hi

/-- The state of the first loop of `globals`, in the ledger. -/
def G0InvL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (kind : ClosureKind)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (M : eval.query.machine.Machine) (items : List Usize) (P : List Nat)
    (q : WTup (eval.heap.Heap × alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec Usize × Usize)) :
    Prop :=
  ∃ (W1 : eval.query.world.World) (heap1 : eval.heap.Heap) (met : alloc.vec.Vec (Usize × Usize))
    (needed : alloc.vec.Vec Usize) (i : Usize) (ps1 : List Place) (T1 : List Key)
    (ms : List (Key × Place)),
    q = tup W1 (heap1, met, needed, i) ∧ i.val ≤ items.length ∧
    MStepL nodes Λ ctx w wid G W heap ps T W1 heap1 ps1 T1 ∧ PrivateKeep W heap W1 heap1 ∧
    VisitCalls nodes ctx w wid G (fun q => ∃ x ∈ P, ps[x]? = some q) ps T ps1 T1 ∧
    MetRep heap1 ps1 met.val ms ∧ ms.length ≤ i.val ∧ (∀ m ∈ ms, MetOf w kind ps P m) ∧
    (∀ j x π, j < i.val → items[j]? = some x → ps[x.val]? = some π →
      Closure.Follows w kind π → ∃ m ∈ ms, m.2 = π) ∧
    NeededOf met.val needed.val ∧ GlobalScan M items W heap i.val W1 heap1 met needed

/-- What the first loop of `globals` gives, in the ledger. -/
def G0DoneL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (kind : ClosureKind)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (M : eval.query.machine.Machine) (items : List Usize)
    (edges : alloc.vec.Vec (Usize × Usize × Usize)) (n : Nat) (P : List Nat)
    (q : WTup (eval.heap.Heap × alloc.vec.Vec (Usize × Usize × Usize) ×
      alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec Usize)) : Prop :=
  ∃ (W1 : eval.query.world.World) (heap1 : eval.heap.Heap) (met : alloc.vec.Vec (Usize × Usize))
    (needed : alloc.vec.Vec Usize) (ps1 : List Place) (T1 : List Key) (ms : List (Key × Place)),
    q = tup W1 (heap1, edges, met, needed) ∧
    MStepL nodes Λ ctx w wid G W heap ps T W1 heap1 ps1 T1 ∧ PrivateKeep W heap W1 heap1 ∧
    VisitCalls nodes ctx w wid G (fun q => ∃ x ∈ P, ps[x]? = some q) ps T ps1 T1 ∧
    MetRep heap1 ps1 met.val ms ∧ ms.length ≤ n ∧ (∀ m ∈ ms, MetOf w kind ps P m) ∧
    (∀ x ∈ P, ∀ π, ps[x]? = some π → Closure.Follows w kind π → ∃ m ∈ ms, m.2 = π) ∧
    NeededOf met.val needed.val ∧ GlobalScan M items W heap n W1 heap1 met needed

/-- The keys of the innermost roots of the places of `P` (in the table `ps`), and those keys with
every position `0` made `1`, are covered against the table `T`. -/
def RootsCover (U : Univ) (T : List Key) (ps : List Place) (P : List Nat) : Prop :=
  ∀ x ∈ P, ∀ π, ps[x]? = some π → ∀ n, Innermost (Place.path π) n →
    KeysCover U T ((Place.path π).take n) ∧
      KeysCover U T (Demand.zeroToOne ((Place.path π).take n))

/-- The roots of the edges `Es` of the global reads, with every position `0` made `1`, are covered
against the table `T`. -/
def EdgesCover (U : Univ) (T : List Key) (Es : List (Key × Key × Key)) : Prop :=
  ∀ e ∈ Es, KeysCover U T (Demand.zeroToOne e.1) ∧ KeysCover U T (Demand.zeroToOne e.2.2)

/-- **The innermost root of a key whose roots are first met in a covered table is covered**, the
empty root (no root) included. -/
theorem innermost_cover {U : Univ} {w : World} {T : List Key} (hT : TabCover U w T) {K : Key}
    (hF : QueryWorld.RootsFirst w T K) {n : Nat} (hn : Innermost K n) :
    KeysCover U T (K.take n) ∧ KeysCover U T (Demand.zeroToOne (K.take n)) := by
  rcases hn with ⟨rfl, -⟩ | ⟨hr, -⟩
  · simp only [List.take_zero]
    exact ⟨keysCover_nil, keysCover_nil⟩
  · exact keysCover_root (hT _ (List.mem_of_find?_eq_some (hF n hr)))

/-- **`RootsCover` of the places of a `Globals`** from `PlacesWf`: the innermost root of each is
first met in the table, which is covered. -/
theorem rootsCover_of {U : Univ} {w : World} {ps : List Place} {T : List Key} {P : List Nat}
    {Es : List (Key × Key × Key)} (hW : PlacesWf w ps T P Es) (hT : TabCover U w T) :
    RootsCover U T ps P := by
  intro x hx π hπ n hn
  obtain ⟨π', n', C, hπ', hF, hn', -⟩ := hW x hx
  rw [hπ] at hπ'
  cases hπ'
  obtain rfl := innermost_unique hn hn'
  exact innermost_cover hT hF hn

/-- **`EdgesCover` of the edges of a `Globals`** from `EdgesFirstMet` (the root each edge goes to is
first met in the table) and the roots the edges start at (the empty key or a root of the table). -/
theorem edgesCover_of {U : Univ} {w : World} {T : List Key} {Es : List (Key × Key × Key)}
    (hE : EdgesFirstMet w T Es) (hfrom : ∀ e ∈ Es, e.1 = [] ∨ e.1 ∈ T) (hT : TabCover U w T) :
    EdgesCover U T Es := by
  rintro ⟨F, rel, F'⟩ he
  refine ⟨?_, (keysCover_root (hT F' (List.mem_of_find?_eq_some (hE F rel F' he).1))).2⟩
  rcases hfrom _ he with h | h
  · dsimp only at h ⊢
    rw [h]
    exact keysCover_nil
  · exact (keysCover_root (hT F h)).2

/-- **The first loop of `globals`, in the ledger**: the places of the global reads that the closure
follows, each with the path of its innermost root, in steps of the world; the places asked for
(`hAsk`, a named premise: the places of a `Globals` are read, not asked by `QAsk`). -/
theorem globals_follow_specL
    (hwe : WfExprs nodes) {Ask : List Key → Place → Prop}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) {M : eval.query.machine.Machine}
    {kind : ClosureKind} (hk : KindRep M.out.closure kind) (gl : eval.query.world.Globals)
    {P : List Nat} (hP : IdSetRep gl.places P) (hPs : ∀ x ∈ P, x < ps.length)
    (hens : ∀ x ∈ P, ∀ π, ps[x]? = some π →
      EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask π)
    (hAsk : ∀ x ∈ P, ∀ π, ps[x]? = some π → ∀ T', T <+: T' → Ask T' π)
    (hUR : RootsCover Λ.U T ps P) :
    eval.query.machine.Machine.globals_loop0 M W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished
      W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths
      W.globals W.global_sets heap gl (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
      ⦃ G0DoneL nodes Λ ctx w wid G kind W heap ps T M gl.places.items.val gl.edges gl.places.items.val.length P ⦄ := by
  set items := gl.places.items.val with hitems
  have hPi : items.map (·.val) = P := hP.1
  have hil : items.length ≤ Usize.max := gl.places.items.property
  unfold eval.query.machine.Machine.globals_loop0
  apply loop.spec_decr_nat
    (measure := fun q => items.length - (wx q).2.2.2.val)
    (inv := G0InvL nodes Λ ctx w wid G kind W heap ps T M items P)
  · rintro x ⟨W1, heap1, met, needed, i, ps1, T1, ms, rfl, hi, hS1, memo, history, hm1, hml, hmo, hcmp, hnd, scan⟩
    dsimp only [tup]
    unfold eval.query.machine.Machine.globals_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len gl.places.items
    · have hlt' : i.val < items.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨c, hc⟩ : ∃ c, items[i.val]? = some c := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hcP : c.val ∈ P := by
        rw [← hPi]; exact List.mem_map.mpr ⟨c, List.mem_of_getElem? hc, rfl⟩
      obtain ⟨π, hπ⟩ : ∃ π, ps[c.val]? = some π :=
        ⟨_, List.getElem?_eq_getElem (hPs _ hcP)⟩
      have hπ1 : ps1[c.val]? = some π := getElem?_of_prefix hS1.pre hπ
      rw [vec_index_ok hc, bind_ok]
      have hst1 := hS1.stateL
      step with (with_call (placeTable_place_spec hst1.rep.table hπ1)) as ⟨q, placeCall, hq, hqt⟩
      clear hqt
      step with (with_call (follows_specL (M := M) hk hwe (hens _ hcP _ hπ) hst1 hq
        (hAsk _ hcP _ hπ _ hS1.tpre))) as ⟨b, W2, heap2, followCall, ps2, T2, hS2, keep2, hb, followOrigin⟩
      have hist2 := history.advance hS1.tpre hS1.state.run hS2.tpre hS2.pre ⟨c.val,hcP,hπ⟩ followOrigin
      have hS12 := hS1.trans hS2
      obtain ⟨i6, hi6, hi6v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      replace hi6v : i6.val = i.val + 1 := by simpa using hi6v
      have hcmp' : ∀ m : List (Key × Place), (∀ m' ∈ ms, m' ∈ m) → ∀ j x π', j < i.val + 1 →
          items[j]? = some x → ps[x.val]? = some π' → Closure.Follows w kind π' →
          (Closure.Follows w kind π → ∃ m0 ∈ m, m0.2 = π) → ∃ m0 ∈ m, m0.2 = π' := by
        intro m hsub j x π' hj hx hx' hf hnew
        by_cases hji : j < i.val
        · obtain ⟨m0, hm0, he⟩ := hcmp j x π' hji hx hx' hf
          exact ⟨m0, hsub _ hm0, he⟩
        · have hje : j = i.val := by omega
          subst hje
          rw [hc] at hx; cases hx
          rw [hπ] at hx'; cases hx'
          exact hnew hf
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi6]
        show (ok (cont (tup W2 (heap2, met, needed, i6))) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        have hnf : ¬ Closure.Follows w kind π := fun h => by simpa using hb.mpr h
        refine ⟨⟨W2, heap2, met, needed, i6, ps2, T2, ms, rfl, by omega, hS12, memo.trans keep2, hist2,
          metRep_mono hS2.ext (?_), hml.trans (by omega), hmo, ?_, hnd,
          by
            rw [hi6v]
            exact .next scan hc placeCall followCall keep2 ⟨rfl,rfl,rfl⟩
              (by rw [hm1.length_eq]; omega) (need_le_met hnd)⟩, ?_⟩
        · obtain ⟨U, hU⟩ := hS2.pre
          refine hm1.imp fun _ _ h => ⟨h.1, ?_⟩
          rw [← hU]; exact getElem?_append_of h.2
        · rw [hi6v]
          exact fun j x π' hj hx hx' hf => hcmp' ms (fun _ h => h) j x π' hj hx hx' hf
            (fun h => absurd h hnf)
        · simp [wx, tup]; omega
      | true =>
        simp only [↓reduceIte]
        have hf : Closure.Follows w kind π := hb.mp rfl
        have hst2 := hS2.stateL
        have hq2 : PlaceRep nodes heap2 q π :=
          placeRep_mono (nodesMono_refl nodes) hS2.ext hq
        have hpl : π.frame.instance.path.length ≤ heap2.cells.val.length :=
          placeRep_path_le hst2.wf hq2
        have hsm2 := hst2.small_le
        step with placeCopy hst2.wf hq2 (closeCells hst2) as ⟨segs, copy, hsegs⟩
        have hsl : segs.val.length < Usize.max := by rw [hsegs.length_eq]; omega
        step with (with_call (innermost_root_spec (segs := alloc.vec.Vec.deref segs)
          (by simpa [alloc.vec.Vec.deref] using hsegs) (by simpa [alloc.vec.Vec.deref] using hsl))) as
          ⟨len, innerCall, hl0, hlr, hlmax⟩
        have hinn : Innermost (Place.path π) len.val := by
          by_cases hz : len.val = 0
          · exact Or.inl ⟨hz, hl0 hz⟩
          · exact Or.inr ⟨hlr hz, hlmax⟩
        have hll : len.val ≤ π.frame.instance.path.length := by
          rcases hinn with ⟨h0, -⟩ | ⟨hr, -⟩
          · omega
          · exact hr.le_length
        step with (with_call (alloc.vec.Vec.index_RangeTo_spec segs { «end» := len }
          (by simp; rw [hsegs.length_eq]; exact hll))) as ⟨s1, sliceCall, hs1v, hs1l⟩
        have hs1 : List.Forall₂ SegRep s1.val (π.frame.instance.path.take len.val) := by
          rw [hs1v]
          simpa [List.slice] using List.forall₂_take len.val hsegs
        have hs1len : s1.val.length ≤ heap2.cells.val.length := by
          rw [hs1.length_eq]; simp; omega
        refine spec_bind (with_call (path_of_specL hst2 s1 _ hs1 (by omega)
          ((hUR _ hcP _ hπ _ hinn).1.mono (Λ.U.robjMono _ _ hS12.tpre)))) ?_
        rintro ⟨root, heap3⟩ ⟨pathCall,hroot, hS3'⟩
        dsimp only at hroot hS3'
        have hml' : met.val.length < Usize.max := by
          rw [← hm1.length_eq] at hml; omega
        step with (with_call (alloc.vec.Vec.push_spec met (root, c) hml')) as ⟨met2, pairCall, hmet2v⟩
        have hS3 : MStepL nodes Λ ctx w wid G W heap ps T W2 heap3 ps2 T2 := hS12.trans hS3'
        have hmR : MetRep heap3 ps2 met2.val (ms ++ [(π.frame.instance.path.take len.val, π)]) := by
          rw [hmet2v]
          obtain ⟨U, hU⟩ := hS2.pre
          refine List.rel_append ?_ (List.Forall₂.cons ⟨hroot, getElem?_of_prefix hS2.pre hπ1⟩
            List.Forall₂.nil)
          refine hm1.imp fun _ _ h => ⟨pathRep_mono (heapExtends_trans hS2.ext hS3'.ext) h.1, ?_⟩
          rw [← hU]; exact getElem?_append_of h.2
        have fin : ∀ v : alloc.vec.Vec Usize, NeededOf met2.val v.val →
            ((root = 0#usize ∨ root ∈ needed.val) ∧ v = needed ∨
              root ≠ 0#usize ∧ root ∉ needed.val ∧ needed.push root = ok v) →
            G0InvL nodes Λ ctx w wid G kind W heap ps T M items P
              (tup W2 (heap3, met2, v, i6)) ∧
            items.length - (wx (tup W2 (heap3, met2, v, i6))).2.2.2.val < items.length - i.val := by
          intro v hv change
          refine ⟨⟨W2, heap3, met2, v, i6, ps2, T2, ms ++ [(π.frame.instance.path.take len.val, π)],
            rfl, by omega, hS3, (memo.trans keep2).extend hS3'.ext, hist2, hmR, by simp; omega, ?_, ?_, hv,
            by
              rw [hi6v]
              exact .next scan hc placeCall followCall keep2
                ⟨segs,len,s1,root,copy,innerCall,sliceCall,Machine.GlobalBytes.pathBuilt pathCall (closeCells hS3.stateL),pairCall,change⟩
                (by rw [hmR.length_eq]; simp; omega) (need_le_met hv)⟩, by simp [wx, tup]; omega⟩
          · intro m hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hmo m hm
            · rw [List.mem_singleton] at hm
              subst hm
              exact ⟨c.val, hcP, len.val, hπ, hinn, rfl, hf⟩
          · rw [hi6v]
            exact fun j x π' hj hx hx' hf' => hcmp' _ (fun _ h => List.mem_append_left _ h) j x π'
              hj hx hx' hf' (fun _ => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
        have hmet2' : met2.val = met.val ++ [(root, c)] := hmet2v
        by_cases hr0 : root = 0#usize
        · simp only [hr0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, hi6]
          simp only [Std.uncurry_apply_pair, bind_ok]
          show (ok (cont (tup W2 (heap3, met2, needed, i6))) : Result _) ⦃ _ ⦄
          rw [spec_ok]
          exact fin needed (by rw [hmet2', hr0] at *; exact neededOf_snoc hnd (Or.inl rfl)) (.inl ⟨.inl hr0,rfl⟩)
        · have hr0' : (root != 0#usize) = true := by simpa using hr0
          simp only [hr0', ↓reduceIte, Lemma.Link.RoomUnit.contains_usize, bind_ok]
          by_cases hin : root ∈ needed.val
          · have hd : decide (root ∈ (alloc.vec.Vec.deref needed).val) = true := by
              simpa [alloc.vec.Vec.deref] using hin
            simp only [hd, ↓reduceIte, bind_ok, hi6, Std.uncurry_apply_pair]
            show (ok (cont (tup W2 (heap3, met2, needed, i6))) : Result _) ⦃ _ ⦄
            rw [spec_ok]
            exact fin needed (by rw [hmet2']; exact neededOf_snoc hnd (Or.inr hin)) (.inl ⟨.inr hin,rfl⟩)
          · have hnl : needed.val.length < Usize.max := by
              have := need_le_met hnd
              rw [← hm1.length_eq] at hml
              omega
            obtain ⟨n2, hn2, hn2v⟩ := QuerySearch.vpush_ok needed root hnl
            have hd : decide (root ∈ (alloc.vec.Vec.deref needed).val) = false := by
              simpa [alloc.vec.Vec.deref] using hin
            simp only [hd, Bool.false_eq_true, ↓reduceIte, hn2, bind_ok, hi6, Std.uncurry_apply_pair]
            show (ok (cont (tup W2 (heap3, met2, n2, i6))) : Result _) ⦃ _ ⦄
            rw [spec_ok]
            exact fin n2 (by rw [hmet2', hn2v]; exact neededOf_push hnd hr0 hin) (.inr ⟨hr0,hin,hn2⟩)
    · have hge : items.length ≤ i.val := by
        have : ¬ i.val < items.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = items.length := by omega
      refine ⟨W1, heap1, met, needed, ps1, T1, ms, rfl, hS1, memo, history, hm1, by omega, hmo, ?_, hnd, by rw [← hie]; exact scan⟩
      intro x hx π hπ hf
      rw [← hPi] at hx
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hcm
      exact hcmp j c π (by omega) (by rw [List.getElem?_eq_getElem hj, hjc]) hπ hf
  · exact ⟨W, heap, _, _, 0#usize, ps, T, [], rfl, by simp, MStepL.refl hM, PrivateKeep.refl W heap, (fun _ initial _ => initial),
      List.Forall₂.nil, by simp, by simp, by simp, by simp [NeededOf],.start⟩

/-- **`Machine::globals` in the ledger** of the global reads `gl` (places `P`, edges `Es`, of the walk
and spelling the innermost roots of the places, `EdgesWf`, `PlacesWf`): in a step of the world,
the closure grown by `GEdge` and `GMeet`, every pair met a followed place of `P` with its innermost
root, and every followed place of `P` a place of a node at the end of a walk along each spelled
path. The places of `P` asked for: the named premise `hAsk`. The keys interned are covered
(`RootsCover`, `EdgesCover`); the rooms of the machine vectors and of the keys of the edges are
explicit. -/
theorem globals_specL {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) (hwe : WfExprs nodes)
    (hGM : ∀ T, G T → GoodMet w T) {Ask : List Key → Place → Prop}
    (hsite : SiteSpec nodes ctx w) {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) {M : eval.query.machine.Machine} {a : AClosed}
    {kind : ClosureKind} (hk : KindRep M.out.closure kind) (h : MachRep vals heap ps M a)
    (hEB : EntryBase a) (hFx : NodesFixed w T a) (gl : eval.query.world.Globals) {P : List Nat}
    {Es : List (Key × Key × Key)} (hGR : GlobalsRep heap gl P Es) (hPs : ∀ x ∈ P, x < ps.length)
    (hEW : EdgesWf w Es) (hPW : PlacesWf w ps T P Es)
    (hens : ∀ x ∈ P, ∀ π, ps[x]? = some π →
      EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask π)
    (hAsk : ∀ x ∈ P, ∀ π, ps[x]? = some π → ∀ T', T <+: T' → Ask T' π)
    (hUR : RootsCover Λ.U T ps P) (hUE : EdgesCover Λ.U T Es)
    (placesBound : P.length ≤ Room.Dc Λ.P Λ.A Λ.N) (edgeBound : Es.length ≤ Room.Sw Λ.P Λ.A Λ.N)
    (hroomN : a.nodes + 2 * Es.length + gl.places.items.val.length + 2 < Usize.max)
    (hroomC : M.classes.entries.val.length + 2 * Es.length + gl.places.items.val.length + 3 ≤
      Usize.max)
    (hroomE : M.edge_index.entries.val.length + Es.length + 2 ≤ Usize.max)
    (hroomV : M.out.edges.val.length + Es.length < Usize.max)
    (hroomW : M.work.val.length + gl.places.items.val.length < Usize.max) :
    eval.query.machine.Machine.globals M W heap gl ⦃ r => ∃ (ps' : List Place) (T' : List Key)
      (a1 a' : AClosed) (ms : List (Key × Place)) (Nd : Nat → Prop),
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ PrivateKeep W heap r.2.1 r.2.2 ∧
      GlobalWork M W heap gl r.1 r.2.1 r.2.2 ∧
      VisitCalls nodes ctx w wid G (fun q => ∃ x ∈ P, ps[x]? = some q) ps T ps' T' ∧
      MachRep vals r.2.2 ps' r.1 a' ∧ EntryBase a' ∧ NodesFixed w T' a' ∧
      GEdge a Es Nd Es.length a1 ∧ GMeet a1 ms a' ∧ (∀ m ∈ ms, MetOf w kind ps P m) ∧
      (∀ x ∈ P, ∀ π, ps[x]? = some π → Closure.Follows w kind π → ∀ n C,
        Innermost (Place.path π) n → Spells Es ((Place.path π).take n) C →
        ∃ es m, CWalk a' 0 es m C ∧ π ∈ a'.places m ∧ a'.base m = (Place.path π).take n ∧
          a'.entry m = none ∧ ((Place.path π).take n = [] → m = 0)) ∧
      WorkMet ps' M.work.val r.1.work.val a a' ∧ AExt a a' ∧
      r.1.work.val.length ≤ M.work.val.length + gl.places.items.val.length ∧
      a'.nodes ≤ a.nodes + 2 * Es.length + gl.places.items.val.length ∧
      r.1.nodes = M.nodes ∧ r.1.out.closure = M.out.closure ∧ r.1.out.givens = M.out.givens ∧
      r.1.classes.entries.val.length ≤ M.classes.entries.val.length + 2 * Es.length +
        gl.places.items.val.length ∧
      r.1.edge_index.entries.val.length ≤ M.edge_index.entries.val.length + Es.length ∧
      r.1.out.edges.val.length ≤ M.out.edges.val.length + Es.length ⦄ := by
  set I := gl.places.items.val.length with hI
  set B := S Λ.P Λ.A Λ.N with hB
  unfold eval.query.machine.Machine.globals
  refine spec_bind (globals_follow_specL (M := M) (A := A) hwe hM hk gl hGR.1 hPs hens
    hAsk hUR) ?_
  rintro q0 ⟨W1, heap1, met, needed, ps1, T1, ms, rfl, hS1, memo, history, hm1, hml, hmo, hcmp, hnd, scan⟩
  simp only [tup, Std.uncurry_apply_pair]
  have hst1 := hS1.stateL
  have hw1 := hst1.wf
  have hc1 := hst1.small_le
  have hv1 := (globalsRep_mono hS1.ext hGR).2
  have hnl : needed.val.length ≤ I := by
    have := need_le_met hnd; rw [hm1.length_eq] at this; omega
  step with (with_call (needed_spec gl.edges needed hnd.1 (by rw [hv1.length_eq]; omega))) as
    ⟨needed1,needCall,needScan, hN1, hN2, hN3, hN4, hN5⟩
  have hM1 : MachRep vals heap1 ps1 M a := machRep_ps_mono hS1.pre (machRep_mono hS1.ext h)
  have hFx1 : NodesFixed w T1 a := nodesFixed_T_mono hS1.tpre hFx
  have hsite1 : SiteSpec nodes W1.ctx w := by rw [hst1.hctx]; exact hsite
  have hEs : ∀ k ∈ Es, k.1.length ≤ B ∧ k.2.2.length ≤ B := by
    intro k hk
    obtain ⟨y, -, hy1, -, hy3⟩ := forall₂_mem_right hv1 hk
    have := pathRep_le_cells hw1 hy1
    have := pathRep_le_cells hw1 hy3
    omega
  have hmsB : ∀ m ∈ ms, m.1.length ≤ B := by
    intro m hm
    obtain ⟨y, -, hy1, -⟩ := forall₂_mem_right hm1 hm
    have := pathRep_le_cells hw1 hy1
    omega
  have hUK : ∀ k, (EdgeKeys Es k ∨ ∃ m ∈ ms, k <+: Demand.zeroToOne m.1) → k ≠ [] →
      SObj.key k ∈ Λ.U.obj ∨ SObj.key k ∈ Λ.U.robj T1 := by
    rintro k (⟨e, he, hk1 | hk2⟩ | ⟨m, hm, hkm⟩) hk0
    · exact ((hUE e he).1.mono (Λ.U.robjMono _ _ hS1.tpre)) k hk1 hk0
    · exact ((hUE e he).2.mono (Λ.U.robjMono _ _ hS1.tpre)) k hk2 hk0
    · obtain ⟨x, hx, n, hπ, hinn, hR, -⟩ := hmo m hm
      rw [hR] at hkm
      exact ((hUR x hx _ hπ n hinn).2.mono (Λ.U.robjMono _ _ hS1.tpre)) k hkm hk0
  have hroomAt : ∀ heap', HeapExtends heap1 heap' → WfHeap nodes heap' → CellsSmall heap' →
      NewKeysIn heap1 heap' (fun k => EdgeKeys Es k ∨ ∃ m ∈ ms, k <+: Demand.zeroToOne m.1) →
      heap'.cells.val.length + 2 * B < Usize.max := by
    intro heap' he hw' hcs hn
    have := (mstepL_newKeys hst1 he hw' hcs hn hUK).stateL.small_le
    omega
  have hsiteE : ∀ k ∈ Es, (k.1 ≠ [] → ∃ dd, w.ctx.evidence.site (Demand.zeroToOne k.1) = some dd) ∧
      (k.2.2 ≠ [] → ∃ dd, w.ctx.evidence.site (Demand.zeroToOne k.2.2) = some dd) := by
    intro k hk
    obtain ⟨hF, dd, hoc⟩ := hEW.1 k.1 k.2.1 k.2.2 hk
    refine ⟨fun hne => ?_, fun _ => ⟨dd, isRoot_site E hoc.root2⟩⟩
    rcases hF with hF | ⟨dd', hR⟩
    · exact absurd hF hne
    · exact ⟨dd', isRoot_site E hR⟩
  refine spec_bind (globals_edges_spec (W := W1) hM1 hw1 hEB hFx1 hsite1 gl.edges hv1 needed1
    hsiteE (fun heap' he hw' hcs hn k hk => by
      have := hroomAt heap' he hw' (hcs hst1.small) (newKeysIn_mono (fun _ hx => Or.inl hx) hn)
      have := hEs k hk
      omega) (by omega) (by omega) (by omega) (by omega)) ?_
  rintro q2 ⟨M2, heap2, a1, rfl, edgeScan, hext2, hw2, hs2, hnp2, hnk2, hc2, hM2, hGE, hn2, hEB2, hFx2, hpc2,
    w2, n2, cl2, g2, k2, ei2, ed2⟩
  simp only [tup, Std.uncurry_apply_pair]
  have hG1 : GoodMet w T1 := hGM _ hst1.run
  have hfix : ∀ m ∈ ms, FixedIn w T1 m.1.length m.1 ∧ (m.1 = [] ∨ RootAt m.1 m.1.length) := by
    intro m hm
    obtain ⟨x, hx, n, hπ, hinn, hR, -⟩ := hmo m hm
    obtain ⟨π, n2, C, hπ2, hinn2, hfx, -⟩ := placesWf_fixed hPW hx
    rw [hπ] at hπ2; cases hπ2
    have hnn : n2 = n := innermost_unique hinn2 hinn
    subst hnn
    have hnl : n2 ≤ (Place.path m.2).length := by
      rcases hinn with ⟨h0, -⟩ | ⟨hr, -⟩
      · omega
      · exact hr.le_length
    have hlen : m.1.length = n2 := by rw [hR]; simp; omega
    refine ⟨by rw [hlen, hR]; exact fixedIn_T_mono hS1.tpre hfx, ?_⟩
    rcases hinn with ⟨h0, -⟩ | ⟨hr, -⟩
    · left; rw [hR, h0]; simp
    · right
      rw [hlen, hR]
      exact (ElemProvP.rootAt_pre (List.take_prefix n2 (Place.path m.2)) (by simp; omega)).1 hr
  have hsiteR : ∀ m ∈ ms, m.1 ≠ [] → ∃ dd, w.ctx.evidence.site (Demand.zeroToOne m.1) = some dd := by
    intro m hm hne
    obtain ⟨hfx, hr⟩ := hfix m hm
    have hr' : RootAt m.1 m.1.length := hr.resolve_left hne
    have hfind := hfx m.1.length hr' le_rfl
    rw [List.take_length] at hfind
    obtain ⟨⟨dd, hRt⟩, -, -⟩ := hG1 _ (List.mem_of_find?_eq_some hfind)
    exact ⟨dd, isRoot_site E hRt⟩
  have hnd1 : ps1.Nodup := hst1.rep.table.2.1
  refine spec_bind (globals_meet_spec (W := W1) hM2 hw2 hnd1 hEB2 hFx2 hsite1 met
    (metRep_mono hext2 hm1) hsiteR hfix (fun heap' he hw' hcs hn m hm => by
      have := hroomAt heap' (heapExtends_trans hext2 he) hw' (hcs (hs2 hst1.small))
        (newKeysIn_trans he (newKeysIn_mono (fun _ hx => Or.inl hx) hnk2)
          (newKeysIn_mono (fun _ hx => Or.inr hx) hn))
      have := hmsB m hm
      omega) (by omega) (by omega) (by omega)
    (by rw [w2]; omega)) ?_
  rintro q3 ⟨M3, heap3, a2, rfl, meetScan, hext3, hw3, hs3, hnp3, hnk3, hc3, hM3, hGMt, hn3, hEB3, hFx3, hWM3,
    hxl, cl3, n3, clo3, ed3, gv3, ei3⟩
  simp only [tup, Std.uncurry_apply_pair, spec_ok]
  have hext23 := heapExtends_trans hext2 hext3
  have hnk : NewKeysIn heap1 heap3
      (fun k => EdgeKeys Es k ∨ ∃ m ∈ ms, k <+: Demand.zeroToOne m.1) :=
    newKeysIn_trans hext3 (newKeysIn_mono (fun _ hx => Or.inl hx) hnk2)
      (newKeysIn_mono (fun _ hx => Or.inr hx) hnk3)
  have hCS : MStepL nodes Λ ctx w wid G W heap ps T W1 heap3 ps1 T1 := by
    exact hS1.trans (mstepL_newKeys hst1 hext23 hw3 (hs3 (hs2 hst1.small)) hnk hUK)
  have hWM : WorkMet ps1 M.work.val M3.work.val a a2 := by
    rw [w2] at hWM3
    exact workMet_trans (gEdge_workMet hGE hpc2 ps1 M.work.val) hWM3 (gMeet_aExt hGMt)
  have storage : GlobalWork M W heap gl M3 W1 heap3 := by
    obtain ⟨_,_,_,_,sw,dc,_⟩ := RoomCount.close_terms_lt hM.ok.plan
    have items : I = P.length := by rw [← hGR.1.1,List.length_map]
    have edges := hv1.length_eq
    refine ⟨heap1,met,needed,needed1,M2,heap2,scan,needCall,needScan,
      edgeScan.pay (hext3.1.length_le.trans (closeCells hCS.stateL)),meetScan.pay (closeCells hCS.stateL),
      closeCells hCS.stateL,?_,?_,hN1⟩
    all_goals
      intro i hi
      apply Lemma.Machine.graphRoom _ (by decide)
      unfold VecFits isizeMax
      omega
  refine ⟨ps1, T1, a1, a2, ms, NdOf gl.edges.val needed1.val, hCS, memo.extend hext23, storage, history, hM3, hEB3, hFx3, hGE, hGMt, hmo,
    ?_, hWM, (gEdge_aExt hGE).trans (gMeet_aExt hGMt), by rw [w2] at hxl; omega, by omega,
    by rw [n3, n2],
    by rw [clo3, cl2], by rw [gv3, g2], by omega, by rw [ei3]; exact ei2, by rw [ed3]; exact ed2⟩
  intro x hx π hπ hf n C hn hs
  exact globals_walks hM3 hw3 hEW gl.edges.val ((globalsRep_mono (heapExtends_trans hS1.ext
    hext23) hGR).2) (metRep_mono hext23 hm1) hnd hN1 hN4 hGE hGMt hmo hcmp hx hπ hf hn hs

end Lemma.Link.QueryClose
