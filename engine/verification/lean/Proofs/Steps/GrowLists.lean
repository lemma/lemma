module
public import Proofs.Steps.ListsAAppend
public import Proofs.Steps.ListsStepList
public import Proofs.Steps.ListsStepGather
public import Proofs.Steps.GrowPhase
public import Proofs.Steps.GrowCells
public import Proofs.Steps.GrowApply

/-! The cells of `list` and `append` (`StepRefinesGrow.listAppend`), relative to the
objects they intern: the pending thunk of each element of `list`, the elements of the lists of
`append` (`element` interns the value and the ready thunk of a row of a table), and the objects of
the outcome. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1 Lemma.Link.Lists Lemma.Link.Apply
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (srcsOf)

/-! ## The elements of a list -/

/-- The thunks of a value that is a list or a table, none for any other value (`listOf`). -/
def asTs (v : Value) : List Thunk :=
  match v.asList? with
  | some ts => ts
  | none => []

theorem asTs_of {v : Value} {ts : List Thunk} (h : v.asList? = some ts) : asTs v = ts := by
  simp [asTs, h]

theorem listOf_of {M : Memo} {Φ : Frame} {l : Expr} {v : Value} (h : M ⟨Φ, l⟩ = some (.val v)) :
    GrowObjs.listOf M Φ l = asTs v := by
  simp only [GrowObjs.listOf, h]
  rfl

/-- The value and the thunk of a ready element are objects of taking the elements. -/
theorem elems_mem_ready {ts : List Thunk} {k : Nat} (hk : k < ts.length) {v : Value}
    (h : ts[k] = .ready v) :
    SObj.val v ∈ GrowObjs.elems ts ∧ SObj.thunk (.ready v) ∈ GrowObjs.elems ts := by
  have hm : ts[k] ∈ ts := List.getElem_mem hk
  rw [h] at hm
  exact ⟨List.mem_flatMap.mpr ⟨_, hm, by simp⟩, List.mem_flatMap.mpr ⟨_, hm, by simp⟩⟩

/-- **`element` adds no cell besides the objects of taking the elements.** -/
theorem element_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap) (value k : Usize)
    (x : Value) (ts : List Ir.Thunk) (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 2 < Usize.max)
    (hx : ValueRep nodes heap value.val x) (hts : x.asList? = some ts)
    (hk : k.val < ts.length) {S : List SObj} (hS : ∀ y ∈ GrowObjs.elems ts, y ∈ S) :
    eval.cells.element heap value k ⦃ r =>
      Grew nodes heap r.2 2 ∧ ThunkRep nodes r.2 r.1.val ts[k.val] ∧ Grow nodes S 0 heap r.2 ⦄ := by
  have hg0 : Grew nodes heap heap 2 := (Grew.refl hwf).mono (by omega)
  cases hx
  case bool h | radical | pair => simp [Value.asList?] at hts
  case num hq hv h => simp [Value.asList?] at hts
  case amt hv hq hm h => simp [Value.asList?] at hts
  case text hp h => simp [Value.asList?] at hts
  case range hx hy h => simp [Value.asList?] at hts
  case inst hj h => simp [Value.asList?] at hts
  case list s ts' hs ht h =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    unfold eval.cells.element; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok]
    have hl := ht.length_eq
    rw [HeapSpec.spanIds_length hs] at hl
    have hlk : k < s.len := by
      show k.val < s.len.val
      omega
    simp only [massert, hlk, ↓reduceIte, Std.bind_ok]
    step with ids_of_spec heap s hs as ⟨sl, hsl⟩
    have hlt : k.val < sl.val.length := by rw [hsl, HeapSpec.spanOf_length hs]; omega
    step as ⟨i, hi⟩
    refine ⟨hg0, ?_, grow_refl _ _ _⟩
    have := (List.forall₂_iff_get.mp ht).2 k.val
      (by simpa [spanIds, hsl] using hlt) (by omega)
    have e : (spanIds heap s)[k.val]'(by simpa [spanIds, hsl] using hlt) = i.val := by
      simp [spanIds, ← hsl, hi]
    simpa [e] using this
  case keyed s v rl hs hv hr h =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    unfold eval.cells.element; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok]
    have hl := rowsRep_length _ rl hr
    rw [HeapSpec.spanOf_length hs] at hl
    have hk' : k.val < rl.length := by simpa using hk
    have hlk : k < s.len := by
      show k.val < s.len.val
      omega
    simp only [massert, hlk, ↓reduceIte, Std.bind_ok]
    step with rows_of_spec heap s hs as ⟨rows, hrows⟩
    have hlt : k.val < rows.val.length := by rw [hrows, HeapSpec.spanOf_length hs]; omega
    step as ⟨row, hrow⟩
    obtain ⟨I, ks, hrl, hI⟩ := rowsRep_get _ rl hr k.val row
      (by rw [← hrows, List.getElem?_eq_getElem hlt, hrow])
    have hget : (rl.map fun r => Thunk.ready (Value.inst r.1))[k.val] =
        Thunk.ready (Value.inst I) := by
      have := List.getElem?_eq_getElem hk'
      rw [hrl] at this
      simp only [List.getElem_map]
      have h2 := Option.some.inj this
      rw [← h2]
    obtain ⟨hmv, hmt⟩ := elems_mem_ready hk hget
    have hl1 : heap.cells.val.length + 2 ≤ Usize.max := by omega
    step with value_inst_grow heap row.instance I hwf hl1 hI (hS _ hmv) as ⟨v, h1, hg1, hv, hgr1⟩
    have hl2 : h1.cells.val.length + 2 ≤ Usize.max := by have := hg1.2.2.1; omega
    step with thunk_ready_grow h1 v (.inst I) hg1.2.1 hl2 hv (hS _ hmt) as ⟨r3, hg2, ht3, hgr2⟩
    refine ⟨hg1.trans hg2, ?_, grow_trans hgr1 hgr2⟩
    rw [hget]
    exact ht3

/-! ## `append` -/

/-- The step of the loops of `append_out`, with the objects it interns. -/
theorem append_step_grow {nodes : List ir.program.Node} (heap0 : eval.heap.Heap) (a : Usize)
    (x : Value) (ts : List Ir.Thunk) (pre : List Ir.Thunk)
    (hlen : heap0.cells.val.length + 2 * ts.length + 2 < Usize.max)
    (hcap : pre.length + ts.length < Usize.max)
    (hx : ValueRep nodes heap0 a.val x) (hts : x.asList? = some ts) {S : List SObj}
    (hS : ∀ y ∈ GrowObjs.elems ts, y ∈ S)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (j : Usize) (hj : j.val < ts.length)
    (hg : Grew nodes heap0 heap (2 * j.val)) (hgr : Grow nodes S 0 heap0 heap)
    (hth : List.Forall₂ (ThunkRep nodes heap) (ids thunks) (pre ++ ts.take j.val)) :
    (do
      let (i1, heap1) ← eval.cells.element heap a j
      let thunks1 ← alloc.vec.Vec.push thunks i1
      let j1 ← j + 1#usize
      ok (ControlFlow.cont (heap1, thunks1, j1) :
        ControlFlow (eval.heap.Heap × alloc.vec.Vec Usize × Usize)
          (eval.heap.Heap × alloc.vec.Vec Usize))) ⦃ r =>
      ∃ heap1 thunks1 j1, r = .cont (heap1, thunks1, j1) ∧ j1.val = j.val + 1 ∧
          Grew nodes heap0 heap1 (2 * j1.val) ∧ Grow nodes S 0 heap0 heap1 ∧
          List.Forall₂ (ThunkRep nodes heap1) (ids thunks1) (pre ++ ts.take j1.val) ⦄ := by
  have hxp : ValueRep nodes heap a.val x := repMono hg.1 hx
  have hl1 : heap.cells.val.length + 2 < Usize.max := by have := hg.2.2.1; omega
  step with element_grow heap a j x ts hg.2.1 hl1 hxp hts hj hS as ⟨i1, h1, hg1, ht1, hgr1⟩
  have hl3 : thunks.val.length < Usize.max := by
    have := hth.length_eq
    simp only [ids, List.length_map, List.length_append, List.length_take] at this
    omega
  step as ⟨c', hc'⟩
  step as ⟨j', hj'⟩
  refine ⟨_, _, _, rfl, hj', ?_, grow_trans hgr hgr1, ?_⟩
  · have := (hg.trans hg1).mono (k := 2 * j.val + 2) (l := 2 * j'.val) (by omega)
    exact this
  · have hs := forall₂_snoc (thunksMono (h' := h1) hg1.1 hth) ht1
    have hids : ids c' = ids thunks ++ [i1.val] := by simp [ids, hc']
    rw [hids, hj', List.take_add_one, List.getElem?_eq_getElem hj]
    simpa using hs

/-- The first loop of `append_out`, with the objects it interns. -/
theorem append_out_loop0_grow {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (vs : Slice Usize) (m a : Usize) (hva : vs.val[0]? = some a) (x : Value)
    (ts : List Ir.Thunk) (hlen : heap0.cells.val.length + 2 * ts.length + 2 < Usize.max)
    (hcap : ts.length < Usize.max)
    (hx : ValueRep nodes heap0 a.val x) (hts : x.asList? = some ts) (hm : m.val = ts.length)
    (hwf : WfHeap nodes heap0) {S : List SObj} (hS : ∀ y ∈ GrowObjs.elems ts, y ∈ S) :
    eval.lists.append_out_loop0 heap0 vs m (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      Grew nodes heap0 r.1 (2 * ts.length) ∧ Grow nodes S 0 heap0 r.1 ∧
        List.Forall₂ (ThunkRep nodes r.1) (ids r.2) ts ⦄ := by
  unfold eval.lists.append_out_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) => m.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ts.length ∧ Grew nodes heap0 q.1 (2 * q.2.2.val) ∧
      Grow nodes S 0 heap0 q.1 ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1) ([] ++ ts.take q.2.2.val))
  · rintro ⟨hp, c, j⟩ ⟨hj, hgp, hgr, hc⟩
    simp only at hj hgp hgr hc ⊢
    unfold eval.lists.append_out_loop0.body
    by_cases hlt : j < m
    · rw [ite_eq_left hlt]
      have hjm : j.val < ts.length := by scalar_tac
      rw [slice_index_ok vs 0#usize a hva, bind_ok]
      apply spec_mono (append_step_grow heap0 a x ts [] hlen (by simpa using hcap) hx hts hS hp c
        j hjm hgp hgr hc)
      rintro r ⟨hp1, c1, j1, rfl, hj1, hg1, hgr1, hc1⟩
      refine ⟨⟨?_, hg1, hgr1, hc1⟩, ?_⟩ <;> simp only <;> omega
    · rw [ite_eq_right hlt]
      simp only [spec_ok]
      have hjm : j.val = ts.length := by
        have : ¬ j.val < m.val := fun h => hlt (by scalar_tac)
        omega
      rw [hjm, List.take_length] at hc
      rw [hjm] at hgp
      exact ⟨hgp, hgr, by simpa using hc⟩
  · exact ⟨by simp, (Grew.refl hwf).mono (by simp), grow_refl _ _ _,
      by simp [ids, alloc.vec.Vec.new]⟩

/-- The second loop of `append_out`, with the objects it interns. -/
theorem append_out_loop1_grow {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (vs : Slice Usize) (n b : Usize) (hvb : vs.val[1]? = some b) (y : Value)
    (ts pre : List Ir.Thunk) (hlen : heap0.cells.val.length + 2 * ts.length + 2 < Usize.max)
    (hcap : pre.length + ts.length < Usize.max)
    (hy : ValueRep nodes heap0 b.val y) (hts : y.asList? = some ts) (hn : n.val = ts.length)
    (hwf : WfHeap nodes heap0) (thunks : alloc.vec.Vec Usize)
    (hth : List.Forall₂ (ThunkRep nodes heap0) (ids thunks) pre) {S : List SObj}
    (hS : ∀ y ∈ GrowObjs.elems ts, y ∈ S) :
    eval.lists.append_out_loop1 heap0 vs n thunks 0#usize ⦃ r =>
      Grew nodes heap0 r.1 (2 * ts.length) ∧ Grow nodes S 0 heap0 r.1 ∧
        List.Forall₂ (ThunkRep nodes r.1) (ids r.2) (pre ++ ts) ⦄ := by
  unfold eval.lists.append_out_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ts.length ∧ Grew nodes heap0 q.1 (2 * q.2.2.val) ∧
      Grow nodes S 0 heap0 q.1 ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1) (pre ++ ts.take q.2.2.val))
  · rintro ⟨hp, c, j⟩ ⟨hj, hgp, hgr, hc⟩
    simp only at hj hgp hgr hc ⊢
    unfold eval.lists.append_out_loop1.body
    by_cases hlt : j < n
    · rw [ite_eq_left hlt]
      have hjm : j.val < ts.length := by scalar_tac
      rw [slice_index_ok vs 1#usize b hvb, bind_ok]
      apply spec_mono (append_step_grow heap0 b y ts pre hlen hcap hy hts hS hp c j hjm hgp hgr hc)
      rintro r ⟨hp1, c1, j1, rfl, hj1, hg1, hgr1, hc1⟩
      refine ⟨⟨?_, hg1, hgr1, hc1⟩, ?_⟩ <;> simp only <;> omega
    · rw [ite_eq_right hlt]
      simp only [spec_ok]
      have hjm : j.val = ts.length := by
        have : ¬ j.val < n.val := fun h => hlt (by scalar_tac)
        omega
      rw [hjm, List.take_length] at hc
      rw [hjm] at hgp
      exact ⟨hgp, hgr, hc⟩
  · exact ⟨by simp, (Grew.refl hwf).mono (by simp), grow_refl _ _ _, by simpa using hth⟩

/-- The objects of taking the elements of the two lists of `append`. -/
def appendElems : List Value → List SObj
  | [x, y] => GrowObjs.elems (asTs x) ++ GrowObjs.elems (asTs y)
  | _ => []

/-- **`append_out` adds no cell besides the elements of the lists and the list it makes.** -/
theorem append_out_grow (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (Φ : Frame)
    (vs : Slice Usize) (xs : List Value) (henv : PureEnv ctx heap c)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) (S : List SObj)
    (hS : ∀ y ∈ appendElems xs ++ optObjs c Φ (Ir.appendOut xs), y ∈ S) :
    eval.lists.append_out heap vs ⦃ r => Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  obtain ⟨hP, hWP, hwf, hδ, hroom, hsm, -⟩ := henv
  have hRoom := ListRoom.of_stepRoom hroom hsm
  unfold eval.lists.append_out
  by_cases h2 : vs.val.length = 2
  · obtain ⟨a, b, x, y, hvab, rfl, hx, hy⟩ := valuesRep_two hvs h2
    have hc : (Slice.len vs = 2#usize) := (slice_len_eq vs 2#usize).mpr (by simpa using h2)
    have hb : (Slice.len vs != 2#usize) = false := by simp [hc]
    have ha0 : vs.val[0]? = some a := by simp [hvab]
    have hb1 : vs.val[1]? = some b := by simp [hvab]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [slice_index_ok vs 0#usize a ha0]
    simp only [Std.bind_ok]
    step with list_len_spec heap a x hx as ⟨o1, hm1⟩
    rw [slice_index_ok vs 1#usize b hb1]
    simp only [Std.bind_ok]
    step with list_len_spec heap b y hy as ⟨o2, hm2⟩
    cases o1 with
    | none => simp only [spec_ok]; exact grow_refl _ _ _
    | some m =>
      cases hxa : x.asList? with
      | none => rw [hxa] at hm1; exact hm1.elim
      | some tx =>
        rw [hxa] at hm1
        cases o2 with
        | none => simp only [spec_ok]; exact grow_refl _ _ _
        | some n =>
          cases hya : y.asList? with
          | none => rw [hya] at hm2; exact hm2.elim
          | some ty =>
            rw [hya] at hm2
            simp only
            have hlx : tx.length ≤ 2 ^ 30 := hRoom.asList_len hx hxa
            have hly : ty.length ≤ 2 ^ 30 := hRoom.asList_len hy hya
            have xroom := hRoom.traversal hx hxa
            have yroom := hRoom.traversal hy hya
            have hSx : ∀ z ∈ GrowObjs.elems tx, z ∈ S := fun z hz => hS z (by
              simp only [appendElems, asTs_of hxa]
              exact List.mem_append_left _ (List.mem_append_left _ hz))
            have hSy : ∀ z ∈ GrowObjs.elems ty, z ∈ S := fun z hz => hS z (by
              simp only [appendElems, asTs_of hya]
              exact List.mem_append_left _ (List.mem_append_right _ hz))
            step with append_out_loop0_grow heap vs m a ha0 x tx (by omega) (by omega) hx hxa hm1
              hwf hSx as ⟨heap1, t1, hg1, hgr1, ht1⟩
            step with append_out_loop1_grow heap1 vs n b hb1 y ty tx
              (by have := hg1.2.2.1; omega) (by omega) (repMono hg1.1 hy) hya hm2 hg1.2.1 t1 ht1
              hSy as ⟨heap2, t2, hg2, hgr2, ht2⟩
            have hlen3 : heap2.cells.val.length + 2 ≤ Usize.max := by
              have := hg1.2.2.1; have := hg2.2.2.1; omega
            obtain ⟨id, heap3, hi, hint⟩ := s1_intern hg2.2.1 (.List (alloc.vec.Vec.deref t2))
              (fun h => False.elim h)
              (fun j hj => forall₂_lt (fun _ _ h => thunk_lt h) ht2 j
                (by simpa [HeapSpec.draftParts, ids, alloc.vec.Vec.deref] using hj))
              trivial trivial trivial hlen3
            simp only [hi, bind_ok]
            obtain ⟨cc, hcc, hv⟩ := hint.2.2.1
            have hvr : ValueRep ctx.program.exprs.nodes.val heap3 id.val (.list (tx ++ ty)) := by
              refine (HeapSpec.valueRep_iff_view hcc hv).mpr ?_
              simpa [HeapSpec.ValueDraftRep, ids, alloc.vec.Vec.deref] using thunksMono hint.1 ht2
            have hmem : SObj.val (.list (tx ++ ty)) ∈ S := hS _ (List.mem_append_right _ (by
              simp [optObjs, outObjs, operandObjs, Ir.appendOut, hxa, hya]))
            exact (spec_ok _).2 (grow_trans (grow_trans hgr1 hgr2)
              (grow_of_interned hint (o := .val _) hvr hmem))
  · have hc : ¬ (Slice.len vs = 2#usize) := fun h => h2 (by simpa using (slice_len_eq vs 2#usize).mp h)
    have hb : (Slice.len vs != 2#usize) = true := by simpa using hc
    simp only [hb, ↓reduceIte, spec_ok]
    exact grow_refl _ _ _

/-! ## The phase of a rule, with the objects of its reads -/

/-- **A phase rule adds no cell besides `E` and the objects of its outcome**, when its finish adds
none besides `E` and the objects of the outcome of the operator for the values that it reads. -/
theorem f1_phase_grow_ext {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (henv : StepEnv ctx heap c L memo es)
    (reads : alloc.vec.Vec eval.outcome.Place) {ps' : List Place}
    (hps : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) reads.val ps')
    (E : List SObj) (f : List Value → Option Outcome)
    (finish : eval.heap.Heap → alloc.vec.Vec Usize →
      Result (Option eval.outcome.Outcome × eval.heap.Heap))
    (hexec : eval.steps.step ctx heap memo place 0#usize = F1Phase memo reads heap finish)
    (hfinG : ∀ (vs : alloc.vec.Vec Usize) (xs : List Value) (os' : List Outcome),
      Gets (Memo.ofEntries es) ps' os' → os'.mapM Outcome.value? = some xs →
      List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap) (ids vs) xs →
      ∀ r heap', finish heap vs = ok (r, heap') → ∀ S : List SObj,
        (∀ x ∈ E ++ optObjs c π.frame (f xs), x ∈ S) → Grow ctx.program.exprs.nodes.val S 0 heap heap')
    (hrule : ∀ M os o, Gets M ps' os → strict os f = some o → Step c M π ps' o) :
    ∀ s heap', eval.steps.step ctx heap memo place 0#usize = .ok (s, heap') →
      ∀ S : List SObj, (∀ x ∈ E ++ stepObjs c (Memo.ofEntries es) π, x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hgat := helper_gather ctx heap c L memo es (alloc.vec.Vec.deref reads) ps' henv.core
    (by simpa [s1_deref_val] using hps)
  obtain ⟨hg1, -, -, ⟨r, hr⟩, -⟩ := hgat
  intro s heap' h S hS
  rw [hexec] at h
  cases r with
  | Need q =>
    have hex : F1Phase memo reads heap finish = ok (.Need q 0#usize, heap) := by
      unfold F1Phase; rw [hr]; simp only [bind_ok]
    rw [hex] at h
    exact grow_of_same (congrArg Prod.snd (s1_ok_inj h)).symm
  | Got os =>
    obtain ⟨os', hosrep, hgets⟩ := hg1 os hr
    have penv : PureEnv ctx heap c :=
      ⟨henv.1.1, henv.2.1.1, hwf, henv.2.2.2.1, henv.2.2.2.2.2.2.2.1, f1_env_small henv,
        henv.2.1.2.2.2.2⟩
    obtain ⟨r2, heapS, hr2, -, hr2p⟩ := s1_spec_exists_pair
      (s1_strict hwf (s1_pure_room penv) (alloc.vec.Vec.deref os)
        (by rw [s1_deref_val]; exact hosrep))
    obtain ⟨r2', heapS', hr2', hgrow⟩ := s1_spec_exists_pair
      (s1_strict_grow hwf (s1_pure_room penv) (alloc.vec.Vec.deref os)
        (by rw [s1_deref_val]; exact hosrep))
    rw [hr2] at hr2'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (s1_ok_inj hr2')
    subst e1 e2
    cases r2 with
    | Values vs =>
      have hSeq := s1_strict_values_heap hr2
      obtain ⟨xs, hmap, hvs⟩ := hr2p
      rw [hSeq] at hr2 hvs
      have hall := f1_mapM_all hmap
      have hstrict : strict os' f = f xs := by
        unfold strict; simp [hall, hmap]
      have hex : F1Phase memo reads heap finish = (do
          let (out, heap1) ← finish heap vs
          match out with
          | none => fail Error.panic
          | some o => ok (.Done reads o, heap1)) := by
        unfold F1Phase; rw [hr]; simp only [bind_ok, hr2]; rfl
      rw [hex] at h
      obtain ⟨⟨out, heap1⟩, hfv, hrest⟩ := f1_bind_ok_inv h
      cases out with
      | none => exact absurd hrest (by simp)
      | some o =>
        have h' := f1_ok_inj hrest
        injection h' with h1 h2
        subst h2
        refine hfinG vs xs os' hgets hmap hvs _ _ hfv S fun x hx => ?_
        rcases List.mem_append.mp hx with hx | hx
        · exact hS x (List.mem_append_left _ hx)
        · exact hS x (List.mem_append_right _
            (optObjs_sub_stepObjs (fun o ho => hrule _ os' o hgets ho) hstrict x hx))
    | Violation o1 =>
      obtain ⟨hnall, -⟩ := hr2p
      have hex : F1Phase memo reads heap finish = ok (.Done reads o1, heapS) := by
        unfold F1Phase; rw [hr]; simp only [bind_ok, hr2]; rfl
      rw [hex] at h
      have h' := f1_ok_inj h
      injection h' with h1 h2
      subst h2
      refine hgrow S fun x hx => hS x (List.mem_append_right _ ?_)
      cases hh : Outcome.combined os' with
      | none => rw [hh] at hx; simp [srcsOf] at hx
      | some oo =>
        rw [hh] at hx
        have hstrict : strict os' f = some oo := by
          unfold strict; simp [hnall, hh]
        rw [stepObjs_of_step (hrule _ os' oo hgets hstrict)]
        exact srcsOf_sub_outObjs c π.frame oo x hx

/-- Two places that `Gets` reads with values: the values are those of the memo there. -/
theorem gets_two_vals {M : Memo} {p q : Place} {os : List Outcome} {xs : List Value}
    (hg : Gets M [p, q] os) (hm : os.mapM Outcome.value? = some xs) :
    ∃ x y, xs = [x, y] ∧ M p = some (.val x) ∧ M q = some (.val y) := by
  cases hg with
  | cons h1 hr =>
    cases hr with
    | cons h2 hr2 =>
      cases hr2
      rename_i o1 o2
      cases o1 with
      | violation _ _ => simp [Outcome.value?] at hm
      | val x =>
        cases o2 with
        | violation _ _ => simp [Outcome.value?] at hm
        | val y =>
          simp only [List.mapM_cons, List.mapM_nil, Outcome.value?] at hm
          refine ⟨x, y, ?_, h1, h2⟩
          simpa using hm.symm

/-! ## `list` -/

/-- The loop of `step_list`, with the pending thunks it interns. -/
theorem step_list_loop_grow {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (place : eval.outcome.Place) (es : Slice Usize) (xs : List Expr) (Φ : Frame)
    (hprog : WfExprs nodes) (hlen : heap0.cells.val.length + es.val.length < Usize.max)
    (hΦ : FrameRep nodes heap0 place.frame.val Φ)
    (hes : List.Forall₂ (ExprRep nodes) (es.val.map (·.val)) xs) {S : List SObj}
    (hS : ∀ e ∈ xs, SObj.thunk (.pending e Φ) ∈ S)
    (heap : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (j : Usize)
    (hj : j.val ≤ es.val.length) (hg : Grew nodes heap0 heap j.val)
    (hgr : Grow nodes S 0 heap0 heap)
    (hth : List.Forall₂ (ThunkRep nodes heap) (ids thunks)
      ((xs.take j.val).map fun e => Ir.Thunk.pending e Φ)) :
    eval.steps.step_list_loop heap place es thunks j ⦃ r =>
      Grew nodes heap0 r.1 es.val.length ∧ Grow nodes S 0 heap0 r.1 ∧
      List.Forall₂ (ThunkRep nodes r.1) (ids r.2) (xs.map fun e => Ir.Thunk.pending e Φ) ⦄ := by
  unfold eval.steps.step_list_loop
  have hlenT : xs.length = es.val.length := by simpa using hes.length_eq.symm
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) =>
      es.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ es.val.length ∧ Grew nodes heap0 q.1 q.2.2.val ∧
      Grow nodes S 0 heap0 q.1 ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1)
        ((xs.take q.2.2.val).map fun e => Ir.Thunk.pending e Φ))
  · rintro ⟨hp, c, k⟩ ⟨hk, hgp, hgrp, hc⟩
    simp only at hk hgp hgrp hc ⊢
    unfold eval.steps.step_list_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : k.val < es.val.length := by
        have := Slice.len_val es
        scalar_tac
      have hkx : k.val < xs.length := by omega
      have hes' := List.forall₂_iff_get.mp hes
      have hes1 := hes'.2 k.val (by simpa using hlt') hkx
      rw [slice_index_ok es k _ (List.getElem?_eq_getElem hlt')]
      simp only [Std.bind_ok]
      have hl1 : hp.cells.val.length + 2 ≤ Usize.max := by have := hgp.2.2.1; omega
      have hΦ' := frameMono hgp.1 hΦ
      have hbe : ExprRep nodes (es.val[k.val]).val xs[k.val] := by simpa using hes1
      have hpd := thunk_pending_grow hp es.val[k.val] place.frame xs[k.val] Φ hgp.2.1 hprog hl1
        hbe hΦ' (hS _ (List.getElem_mem hkx))
      step with hpd as ⟨i3, h2, hg2, hpt, hgr2⟩
      have hl3 : c.val.length < Usize.max := by
        have := hc.length_eq
        simp only [ids, List.length_map, List.length_take] at this
        have := c.property
        omega
      step as ⟨c', hc'⟩
      step as ⟨k', hk'⟩
      have hg3 : Grew nodes heap0 h2 k'.val := by
        have := (hgp.trans hg2).mono (k := k.val + 1) (l := k'.val) (by omega)
        exact this
      refine ⟨by omega, hg3, grow_trans hgrp hgr2, ?_, by omega⟩
      have hmono := thunksMono (h' := h2) hg2.1 hc
      have hs := forall₂_snoc hmono hpt
      have hids : ids c' = ids c ++ [i3.val] := by simp [ids, hc']
      rw [hids, hk', List.take_add_one, List.getElem?_eq_getElem hkx]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      exact hs
    · simp only [spec_ok]
      have : k.val = es.val.length := by
        have := Slice.len_val es
        scalar_tac
      refine ⟨by rw [← this]; exact hgp, hgrp, ?_⟩
      rw [this, ← hlenT, List.take_length] at hc
      exact hc
  · exact ⟨hj, hg, hgr, hth⟩

/-- **`step_list` adds no cell besides the pending thunks of the elements and the list.** -/
theorem step_list_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (place : eval.outcome.Place) (es : Slice Usize) (xs : List Expr) (Φ : Frame)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hlen : heap.cells.val.length + 2 ^ 31 < Usize.max)
    (hes_len : es.val.length ≤ 2 ^ 30)
    (hΦ : FrameRep nodes heap place.frame.val Φ)
    (hes : List.Forall₂ (ExprRep nodes) (es.val.map (·.val)) xs) (S : List SObj)
    (hS : ∀ y ∈ xs.map (fun e => SObj.thunk (.pending e Φ)) ++
      [SObj.val (.list (xs.map fun e => Ir.Thunk.pending e Φ))], y ∈ S) :
    eval.steps.step_list heap place es ⦃ r => Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.steps.step_list
  have hloop := step_list_loop_grow heap place es xs Φ hprog (by omega) hΦ hes
    (fun e he => hS _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))) heap
    (alloc.vec.Vec.new Usize) 0#usize (by simp) ((Grew.refl hwf).mono (by simp))
    (grow_refl _ _ _) (by simp [ids])
  step with hloop as ⟨heap1, thunks, hg1, hgr1, hth⟩
  have hl1 : heap1.cells.val.length + 2 ≤ Usize.max := by have := hg1.2.2.1; omega
  have hlt := hth.length_eq
  simp only [ids, List.length_map] at hlt
  have hl30 : thunks.val.length ≤ 2 ^ 30 := by
    have := hes.length_eq; simp only [List.length_map] at this; omega
  have hvl := value_list_grow heap1 thunks _ hg1.2.1 hl1 hl30 hth
    (hS _ (List.mem_append_right _ List.mem_cons_self))
  unfold eval.cells.value_list at hvl
  step with hvl as ⟨v, heap2, hg2, hvr, hgr2⟩
  exact grow_trans hgr1 hgr2

/-! ## The rule -/

/-- **`StepRefinesGrow.listAppend`**: `list` and `append` add no cell besides the pending thunks
of `list`, the elements of the lists of `append`, and the objects of their outcome. -/
theorem stepGrow_listAppend : StepRefinesGrow.listAppend := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hΦ, hop⟩ hfam - - hP s heap' hstep S hS
  obtain ⟨-, hwf, hprog⟩ := stepEnv_parts henv
  have hlenok : ∀ (rs' : List Place) (o' : Outcome), Step c (Memo.ofEntries es) ⟨Φ, e⟩ rs' o' →
      o'.listLen ≤ 2 ^ 30 := by
    intro rs' o' hst
    have h1 := (hP.cost rs' o' hst).2
    have h2 : longest ≤ 2 ^ 30 := by unfold longest; norm_num
    omega
  simp only at hΦ hop
  cases e <;> simp only [Fam.listAppend] at hfam
  case list xs ty =>
    cases hop
    rename_i es' t hn hes ht
    rw [step_eq_list hn] at hstep
    have hroomE := listRoom_of_env henv
    have hlen_es : es'.val.length ≤ 2 ^ 30 := by
      have h1 := hlenok _ _
        (Step.list (c := c) (M := Memo.ofEntries es) (Φ := Φ) (es := xs) (ty := ty))
      have h2 := hes.length_eq
      simp only [ids, List.length_map] at h2
      simp only [Outcome.listLen, List.length_map] at h1
      omega
    refine spec_at (P := fun r => Grow ctx.program.exprs.nodes.val S 0 heap r.2)
      (step_list_grow heap place (alloc.vec.Vec.deref es') xs Φ hwf hprog
        (by have := hroomE.1; omega) (by rw [deref_val]; exact hlen_es) hΦ
        (by rw [deref_val]; exact hes) S fun y hy => hS y ?_) hstep
    show y ∈ GrowObjs.listAppend (Memo.ofEntries es) ⟨Φ, .list xs ty⟩ ++
      stepObjs c (Memo.ofEntries es) ⟨Φ, .list xs ty⟩
    rw [stepObjs_of_step (Step.list (c := c) (M := Memo.ofEntries es) (Φ := Φ) (es := xs)
      (ty := ty))]
    simpa [GrowObjs.listAppend, outObjs, operandObjs] using hy
  case append xa xb =>
    cases hop
    rename_i a b hn ha hb
    obtain ⟨v, hv, hvv⟩ := s1_spec_exists (two_ids_spec a b)
    have hx : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val)
        ((alloc.vec.Vec.deref v).val.map (·.val)) [xa, xb] := by
      rw [deref_val, hvv]; exact .cons ha (.cons hb .nil)
    obtain ⟨reads, hreads, hrr⟩ := s1_spec_exists
      (places_of_rep place.frame Φ (alloc.vec.Vec.deref v) [xa, xb] hΦ hx)
    have hreads2 : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
        reads.val [(⟨Φ, xa⟩ : Place), ⟨Φ, xb⟩] := by simpa using hrr
    have hexec : eval.steps.step ctx heap memo place 0#usize = F1Phase memo reads heap
        (fun h vs => eval.lists.append_out h (alloc.vec.Vec.deref vs)) := by
      rw [step_eq_append hn]
      unfold eval.steps_lists.step_append F1Phase
      rw [hv]
      simp only [bind_ok]
      rw [hreads]
      simp only [bind_ok]
      rfl
    refine f1_phase_grow_ext henv reads hreads2
      (GrowObjs.listAppend (Memo.ofEntries es) ⟨Φ, .append xa xb⟩) appendOut
      (fun h vs => eval.lists.append_out h (alloc.vec.Vec.deref vs)) hexec ?_ ?_ s heap' hstep S hS
    · intro vs xs os' hgets hmap hvs r heap2 hr S' hS'
      obtain ⟨x, y, rfl, hmx, hmy⟩ := gets_two_vals hgets hmap
      have hvs' : ValuesRep ctx.program.exprs.nodes.val heap (alloc.vec.Vec.deref vs) [x, y] := by
        rw [ValuesRep, deref_val]; exact hvs
      have hg := append_out_grow ctx heap c Φ (alloc.vec.Vec.deref vs) [x, y] (pureEnv_self henv)
        hvs' S' (by
          intro z hz
          apply hS'
          simpa [appendElems, GrowObjs.listAppend, listOf_of hmx, listOf_of hmy] using hz)
      exact spec_at (P := fun r => Grow ctx.program.exprs.nodes.val S' 0 heap r.2) hg hr
    · intro M os o hgets ho
      exact Step.append hgets ho

end Lemma.Link
