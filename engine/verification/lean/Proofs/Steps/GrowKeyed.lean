module
public import Proofs.Steps.StepKeyedFinal
public import Proofs.Steps.GrowFind
public import Proofs.Steps.GrowLookup
public import Proofs.Query.RustWorldGlobalDet

/-! sl-run-17: the cells of `unique` and `index` (`StepRefinesGrow.keyed`), relative to the objects
they intern (`GrowObjs.keyed`, `GrowObjs.raiseAll`, `stepObjs`). `step_keyed` reads its operand and
the elements with the members of their keys: a read that needs a place makes at most the frame of
the member of a key (`key_place`), the other reads make no cell. Its end interns the value of the
instance of each row of a table (`item_outcomes`), the violation of the outcomes (`strict`) and in
`keyed_rows` the subject and the sources of the requirements it raises (`raise_all`), the table
(`intern_table`) or a boolean (`value_bool`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.Lists
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (srcsOf)
open Classical

/-! ## One new cell -/

/-- **A heap that grows by at most one cell, at the end, standing for an object of `S` or for an
object the heap before held, grows by no cell relative to `S`**: an object held before has its one
cell before, so the new cell stands for an object of `S` not held before. -/
theorem grow_of_new_cell {nodes : List ir.program.Node} {S : List SObj}
    {heap heap' : eval.heap.Heap} (hx : HeapExtends heap heap') (hw' : WfHeap nodes heap')
    (hl : heap'.cells.val.length ≤ heap.cells.val.length + 1)
    (hnew : heap'.cells.val.length = heap.cells.val.length ∨
      ∃ o, ObjRep nodes heap' heap.cells.val.length o ∧ (o ∈ S ∨ ∃ j, ObjRep nodes heap j o)) :
    Grow nodes S 0 heap heap' := by
  rcases hnew with h | ⟨o, ho, hS⟩
  · exact grow_of_len hx (by omega)
  · have hnot : ¬ ∃ j, ObjRep nodes heap j o := by
      rintro ⟨j, hj⟩
      have h1 := QueryWorld.objRep_mono hx hj
      have h2 := RoomLedger.objRep_inj hw' h1 ho
      have h3 := QueryWorld.objRep_lt hj
      omega
    exact grow_of_found1 hx hl ho (fun h => absurd h hnot) (hS.resolve_right hnot)

/-! ## `source` and `raise_all` -/

/-- **`source` adds no cell relative to its subject and its source** (the facts of
`kr_source_spec`): at most two cells, one when the heap held the subject, none when it held the
source. -/
theorem source_grow {nodes : List ir.program.Node} {S : List SObj} {h h2 : eval.heap.Heap}
    {id : Nat} {sb : Subject} {rr : Requirement} (hx : HeapExtends h h2)
    (hl : h2.cells.val.length ≤ h.cells.val.length + 2)
    (hsr : SourceRep nodes h2 id ⟨sb, rr⟩)
    (hf1 : (∃ s0, SubjectRep nodes h s0 sb) → h2.cells.val.length ≤ h.cells.val.length + 1)
    (hf2 : (∃ i, SourceRep nodes h i ⟨sb, rr⟩) → h2.cells.val.length ≤ h.cells.val.length)
    (hS1 : SObj.subj sb ∈ S) (hS2 : SObj.src ⟨sb, rr⟩ ∈ S) : Grow nodes S 0 h h2 := by
  by_cases hsrc : ∃ i, SourceRep nodes h i ⟨sb, rr⟩
  · exact grow_of_len hx (by have := hf2 hsrc; omega)
  · have hmono : ∀ y ∈ S, decide (∃ j, ObjRep nodes h j y) = true →
        decide (∃ j, ObjRep nodes h2 j y) = true := by
      intro y _ hp
      simp only [decide_eq_true_eq] at hp ⊢
      obtain ⟨j, hj⟩ := hp
      exact ⟨j, QueryWorld.objRep_mono hx hj⟩
    have hsrc2 : decide (∃ j, ObjRep nodes h2 j (SObj.src ⟨sb, rr⟩)) = true := by
      simp only [decide_eq_true_eq]; exact ⟨id, hsr⟩
    have hsrc1 : decide (∃ j, ObjRep nodes h j (SObj.src ⟨sb, rr⟩)) = false :=
      decide_eq_false fun ⟨j, hj⟩ => hsrc ⟨j, hj⟩
    by_cases hsub : ∃ s0, SubjectRep nodes h s0 sb
    · have hlt : held nodes h S + 1 ≤ held nodes h2 S :=
        countP_succ_le hmono hS2 hsrc1 hsrc2
      have := hf1 hsub
      unfold Grow; omega
    · have hsub2 : ∃ s0, SubjectRep nodes h2 s0 sb := by
        cases hsr with
        | mk _ hs _ => exact ⟨_, hs⟩
      let p' : SObj → Bool := fun y =>
        decide (∃ j, ObjRep nodes h j y) || decide (y = SObj.subj sb)
      have h1 : held nodes h S + 1 ≤ S.countP p' := by
        unfold held
        refine countP_succ_le (fun y _ hp => ?_) hS1
          (decide_eq_false fun ⟨j, hj⟩ => hsub ⟨j, hj⟩) (by simp [p'])
        simp [p', hp]
      have h2' : S.countP p' + 1 ≤ held nodes h2 S := by
        unfold held
        refine countP_succ_le (fun y hy hp => ?_) hS2 (by simp [p', hsrc1]) hsrc2
        simp only [p', Bool.or_eq_true] at hp
        rcases hp with hp | hp
        · exact hmono y hy hp
        · simp only [decide_eq_true_eq] at hp ⊢
          subst hp
          exact hsub2
      unfold Grow; omega

/-- The loop of `raise_all` (`kr_raise_all_loop`), with the growth relative to the subject and the
sources of the requirements. -/
theorem kr_raise_all_loop_grow {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap} {c : Ctx}
    {nodes : List ir.program.Node} (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hnodes : nodes = ctx.program.exprs.nodes.val) (hwf0 : WfHeap nodes heap0)
    (hwe : WfExprs nodes) (hsm0 : CellsSmall heap0) {frame : Usize} {Φ : Frame}
    (hfr : FrameRep nodes heap0 frame.val Φ) (reqs : Slice eval.heap.Requirement)
    (rs : List Requirement) (hr : List.Forall₂ (Lists.RequirementRep nodes heap0) reqs.val rs)
    (hrs : ∀ q ∈ rs, HeapSpec.ReqSmall q) (hroom : heap0.cells.val.length + 2 + KrD c Φ rs rs.length < Usize.max)
    {S : List SObj} (hsubS : ∀ r ∈ rs, SObj.subj (c.subject Φ) ∈ S)
    (hsrcS : ∀ r ∈ rs, SObj.src ⟨c.subject Φ, r⟩ ∈ S) :
    eval.outcomes.raise_all_loop ctx.program ctx.annotations ctx.tables ctx.request heap0 frame reqs (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      Grew nodes heap0 r.1 (1 + KrD c Φ rs rs.length) ∧
        S1Srcs nodes r.1 r.2.val (KrSources c Φ rs) ∧ Grow nodes S 0 heap0 r.1 ⦄ := by
  have hn : reqs.val.length = rs.length := hr.length_eq
  have hmax := Slice.length_ineq reqs
  unfold eval.outcomes.raise_all_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) =>
      reqs.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ reqs.val.length ∧
      Grew nodes heap0 q.1 (if q.2.2.val = 0 then 0 else 1 + KrD c Φ rs q.2.2.val) ∧
      q.2.1.val.length = q.2.2.val ∧
      S1Srcs nodes q.1 q.2.1.val (KrSources c Φ (rs.take q.2.2.val)) ∧
      (0 < q.2.2.val → ∃ s0, SubjectRep nodes q.1 s0 (c.subject Φ)) ∧
      Grow nodes S 0 heap0 q.1)
  · rintro ⟨h, srcs, j⟩ ⟨hj, hg, hsl, hS, hsub, hgr⟩
    simp only at hj hg hsl hS hsub hgr ⊢
    unfold eval.outcomes.raise_all_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < reqs.val.length := by
        have := Slice.len_val reqs
        simpa [this] using hlt
      obtain ⟨hext, hwf, hlen, hsm⟩ := hg
      have hsm1 : CellsSmall h := hsm hsm0
      have hDle := kr_D_le c Φ rs (j.val + 1)
      have hDsucc := kr_D_succ c Φ rs j.val (by omega)
      have hDle0 := kr_D_le c Φ rs j.val
      have hD1 : 1 ≤ KrD c Φ rs rs.length := by
        have := kr_D_le c Φ rs 1
        rw [kr_D_one c Φ rs (by omega)] at this
        exact this
      have hlen1 : h.cells.val.length + 2 ≤ Usize.max := by
        split_ifs at hlen <;> omega
      step as ⟨q, hq⟩
      have hqr : Lists.RequirementRep nodes heap0 q rs[j.val] := by
        obtain ⟨_, hh⟩ := kd_forall₂_getElem hr (j := j.val) hlt'
        simpa [hq] using hh
      have hqr' : Lists.RequirementRep nodes h q rs[j.val] := s1_requirementMono hext hqr
      rw [kr_copy_req]
      simp only [bind_ok]
      have hfr' : FrameRep nodes h frame.val Φ := Lists.frameMono hext hfr
      have hroom2 : (¬ ∃ i, ∃ rr' : Requirement,
          SourceRep nodes h i ⟨c.subject Φ, rr'⟩) → h.cells.val.length + 3 ≤ Usize.max := by
        intro hno
        by_cases hj0 : j.val = 0
        · split_ifs at hlen
          omega
        · exfalso
          apply hno
          have hpos : 0 < j.val := by omega
          have hne : (KrSources c Φ (rs.take j.val)) ≠ [] := by
            intro h0
            have : (rs.take j.val).length = 0 := by
              have := congrArg List.length h0
              simpa [KrSources] using this
            rw [List.length_take] at this; omega
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
          obtain ⟨a, -, ha⟩ := kr_srcs_mem hS hx
          obtain ⟨r0, -, rfl⟩ := List.mem_map.mp hx
          exact ⟨_, _, ha⟩
      have hsrc := kr_source_spec hp hT hnodes hwf hwe hlen1 hroom2 hsm1 hfr' hqr'
        (hrs _ (List.getElem_mem _))
      step with hsrc as ⟨id, h2, hext2, hwf2, hl2, hsm2, hsrcr, hfound, hfound2⟩
      have hgr2 : Grow nodes S 0 heap0 h2 := by
        have hmem : rs[j.val] ∈ rs := List.getElem_mem _
        simpa using grow_trans hgr
          (source_grow hext2 hl2 hsrcr (fun ⟨s0, hs⟩ => hfound s0 hs)
          (fun ⟨i, hi⟩ => hfound2 i hi) (hsubS _ hmem) (hsrcS _ hmem))
      have hsl' : srcs.val.length < Usize.max := by omega
      step as ⟨srcs', hsrcs'⟩
      have hj1 : j.val + 1 ≤ Usize.max := by omega
      step as ⟨j', hj'⟩
      have hsub2 : ∃ s0, SubjectRep nodes h2 s0 (c.subject Φ) := by
        cases hsrcr with
        | mk _ hs _ => exact ⟨_, hs⟩
      have htake : rs.take (j.val + 1) = rs.take j.val ++ [rs[j.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        rfl
      refine ⟨by omega, ⟨HeapSpec.heapExtends_trans hext hext2, hwf2, ?_, fun hs => hsm2⟩, ?_, ?_,
        fun _ => hsub2, hgr2, by omega⟩
      · rw [hj']
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte] at hlen
          have : KrD c Φ rs (j.val + 1) = 1 := by
            have h1 := kr_D_one c Φ rs (by omega)
            simpa [hj0] using h1
          omega
        · simp only [hj0, ↓reduceIte] at hlen
          obtain ⟨s0, hs0⟩ := hsub (by omega)
          by_cases hmem : (⟨c.subject Φ, rs[j.val]⟩ : Source) ∈ KrSources c Φ (rs.take j.val)
          · obtain ⟨a, -, ha⟩ := kr_srcs_mem hS hmem
            have := hfound2 _ ha
            simp only [hmem, ↓reduceIte] at hDsucc
            omega
          · have := hfound s0 hs0
            simp only [hmem, ↓reduceIte] at hDsucc
            omega
      · rw [hsrcs']
        simp [hsl, hj']
      · rw [hsrcs', hj', htake]
        unfold KrSources
        rw [List.map_append]
        refine List.rel_append (hS.imp fun _ _ hx => Lists.sourceMono hext2 hx) (.cons ?_ .nil)
        exact hsrcr
    · have hlt' : ¬ j.val < reqs.val.length := by
        intro h1; apply hlt
        have := Slice.len_val reqs
        simpa [this] using h1
      simp only [spec_ok]
      have hjn : j.val = reqs.val.length := by omega
      rw [hjn] at hg hS
      rw [List.take_of_length_le (by omega)] at hS
      refine ⟨?_, hS, hgr⟩
      refine hg.mono ?_
      rw [hn]
      split_ifs <;> omega
  · refine ⟨by simp, ?_, by simp [alloc.vec.Vec.new], ?_, by simp, grow_refl _ _ _⟩
    · simpa using Grew.refl hwf0
    · simp [KrSources]
      exact .nil

/-- **`raise_all` adds no cell relative to the subject, the sources of the requirements and the
violation `Ctx.raiseAll`** (`kdRaiseAllR_proof` with the growth). -/
theorem raise_all_grow (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize)
    (Φ : Frame) (reqs : Slice eval.heap.Requirement) (rs : List Requirement)
    (hpe : PureEnvR ctx heap c) (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hr : List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap) reqs.val rs)
    (hrs : ∀ q ∈ rs, HeapSpec.ReqSmall q)
    (hroom : heap.cells.val.length + 2 +
      (Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source))).length < Usize.max)
    {S : List SObj} (hsubS : ∀ r ∈ rs, SObj.subj (c.subject Φ) ∈ S)
    (hsrcS : ∀ r ∈ rs, SObj.src ⟨c.subject Φ, r⟩ ∈ S)
    (hviol : ∀ x ∈ srcsOf (c.raiseAll Φ rs), x ∈ S) :
    eval.outcomes.raise_all ctx heap frame reqs ⦃ r =>
      Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  obtain ⟨hP, hWP, hwf, hδ, hsm, hT⟩ := hpe
  have hKD : KrD c Φ rs rs.length = (Sources.dedup (KrSources c Φ rs)).length := by
    unfold KrD; rw [List.take_of_length_le (le_refl _)]
  obtain ⟨⟨heap1, srcs⟩, hl, hg, hS, hgr⟩ := s1_spec_exists
    (kr_raise_all_loop_grow hP hT rfl hwf hWP.1 hsm hΦ reqs rs hr hrs (by rw [hKD]; exact hroom)
      hsubS hsrcS)
  have hsrc : ∀ x ∈ (alloc.vec.Vec.deref srcs).val, x.val < heap1.cells.val.length := by
    intro x hx
    rw [s1_deref_val] at hx
    obtain ⟨s, hs⟩ := s1_forall₂_mem hS hx
    exact Lists.source_lt hs
  have hN : heap1.cells.val.length + 2 ≤ Usize.max := by
    have h2 : heap.cells.val.length + 2 + (Sources.dedup (KrSources c Φ rs)).length <
        Usize.max := hroom
    have := hg.2.2.1; rw [hKD] at this; simp only at this; omega
  obtain ⟨v, hv, hvp⟩ := s1_spec_exists
    (s1_dedup_spec (alloc.vec.Vec.deref srcs) heap1.cells.val.length hN hsrc)
  have hS' : S1Srcs ctx.program.exprs.nodes.val heap1 v.val
      (Sources.dedup (KrSources c Φ rs)) := by
    have := s1_dedup_rep (s1_wf_source_inj hg.2.1) hS (accU := []) (accS := []) .nil
    rw [s1_dedup_fold_eq]
    rw [hvp, s1_deref_val]
    exact this
  obtain ⟨o, heap2, ho, hg2⟩ := s1_spec_exists_pair
    (s1_violation_of_grow hg.2.1 hN (alloc.vec.Vec.deref v)
      (by rw [s1_deref_val]; exact hS')
      (by rw [s1_deref_val, hvp]
          exact (s1_foldl_keep (fun _ => True) _ [] List.nodup_nil (by simp) (by simp)).1))
  have hrun : eval.outcomes.raise_all ctx heap frame reqs = ok (o, heap2) := by
    unfold eval.outcomes.raise_all
    rw [hl]
    simpa [hv] using ho
  rw [hrun]
  refine (spec_ok _).mpr ?_
  simpa using grow_trans hgr (hg2 S hviol)

/-- The subject and the sources of `Ctx.raiseAll` are among the parts of its violation. -/
theorem raiseAll_parts {c : Ctx} {Φ : Frame} {rs : List Requirement} {o : Outcome}
    (h : c.raiseAll Φ rs = some o) :
    (∀ r ∈ rs, SObj.subj (c.subject Φ) ∈ GrowObjs.violParts c Φ o) ∧
      ∀ r ∈ rs, SObj.src ⟨c.subject Φ, r⟩ ∈ GrowObjs.violParts c Φ o := by
  unfold Ctx.raiseAll violationOf at h
  split_ifs at h with hne
  cases h
  have hall : ∀ s ∈ Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source)),
      s.subject = c.subject Φ := by
    intro s hs
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp (Sources.mem_dedup.mp hs)
    rfl
  simp only [GrowObjs.violParts]
  rw [ite_eq_left hall]
  refine ⟨fun _ _ => List.mem_cons_self, fun r hr => List.mem_cons_of_mem _ ?_⟩
  exact List.mem_map.mpr ⟨_, Sources.mem_dedup.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩), rfl⟩

/-- A requirement raised makes a violation. -/
theorem raiseAll_some {c : Ctx} {Φ : Frame} {rs : List Requirement} {r : Requirement}
    (hr : r ∈ rs) : ∃ o, c.raiseAll Φ rs = some o := by
  unfold Ctx.raiseAll violationOf
  have hne : Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source)) ≠ [] := by
    intro h0
    have h1 : (⟨c.subject Φ, r⟩ : Source) ∈
        Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source)) :=
      Sources.mem_dedup.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
    rw [h0] at h1
    simp at h1
  refine ⟨.violation _ hne, ?_⟩
  simp [hne]

/-- The objects of a violation `Ctx.raiseAll` given by the objects of the outcome: the subject,
the sources and the violation. -/
theorem raise_all_grow_of (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (frame : Usize) (Φ : Frame) (reqs : Slice eval.heap.Requirement) (rs : List Requirement)
    (hpe : PureEnvR ctx heap c) (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hr : List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap) reqs.val rs)
    (hrs : ∀ q ∈ rs, HeapSpec.ReqSmall q)
    (hroom : heap.cells.val.length + 2 +
      (Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source))).length < Usize.max)
    {S : List SObj}
    (hS : ∀ o, c.raiseAll Φ rs = some o → ∀ x ∈ GrowObjs.violParts c Φ o ++ outObjs c Φ o, x ∈ S) :
    eval.outcomes.raise_all ctx heap frame reqs ⦃ r =>
      Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  refine raise_all_grow ctx heap c frame Φ reqs rs hpe hΦ hr hrs hroom ?_ ?_ ?_
  · intro r hr'
    obtain ⟨o, ho⟩ := raiseAll_some (c := c) (Φ := Φ) hr'
    exact hS o ho _ (List.mem_append_left _ ((raiseAll_parts ho).1 r hr'))
  · intro r hr'
    obtain ⟨o, ho⟩ := raiseAll_some (c := c) (Φ := Φ) hr'
    exact hS o ho _ (List.mem_append_left _ ((raiseAll_parts ho).2 r hr'))
  · intro x hx
    cases ho : c.raiseAll Φ rs with
    | none => rw [ho] at hx; simp [srcsOf] at hx
    | some o =>
      rw [ho] at hx
      exact hS o ho _ (List.mem_append_right _ (srcsOf_sub_outObjs c Φ o x hx))

/-! ## `keyed_rows` and `keyed_out` -/

/-- **`keyed_rows` adds no cell relative to the objects of its outcome `KdRows`** (the cells of
`kd2_keyed_rows_spec`): the boolean, the table, or the subject, the sources and the violation of
the requirements it raises. -/
theorem keyed_rows_grow (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (index : Bool) (rows : alloc.vec.Vec eval.heap.Row)
    (vs : Slice Usize) (rl : List (Instance × List Value)) (hpe : PureEnvR ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hrows : RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val)) rows.val rl)
    (hlay : KeyedLayout heap 0 rows.val (vs.val.map (·.val)))
    (hsq : rows.val.length * rows.val.length ≤ Usize.max)
    (hl30 : rows.val.length ≤ 2 ^ 30) (hvl : vs.val.length ≤ 2 ^ 51)
    (hparts : (rl.flatMap (·.2)).length ≤ Usize.max) (hp51 : (rl.flatMap (·.2)).length ≤ 2 ^ 51)
    (hroom : heap.cells.val.length + Kd2Growth c Φ index rl + 1 < Usize.max)
    (hreqcap : (KdReqs index rl).length < Usize.max)
    (hlast : ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2) {S : List SObj}
    (hS : ∀ o, KdRows c Φ index rl = some o →
      ∀ x ∈ GrowObjs.violParts c Φ o ++ outObjs c Φ o, x ∈ S) :
    eval.keyed.keyed_rows ctx heap frame index rows vs ⦃ r =>
      Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  unfold eval.keyed.keyed_rows
  have hd1 : (alloc.vec.Vec.deref rows).val = rows.val := s1_deref_val _
  have hrows' : RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val))
      (alloc.vec.Vec.deref rows).val rl := by
    rw [hd1]; exact hrows
  step with kd_empty_parts_spec heap (alloc.vec.Vec.deref rows) vs rl hrows' (by simpa using hparts)
    as ⟨empties, hE⟩
  step with kd_conflict_rows_spec heap (alloc.vec.Vec.deref rows) vs rl hrows'
    (by simpa [hd1] using hsq) hlast as ⟨conflicting, hconf⟩
  have hkeys : conflictKeys rl = (conflicting.val.map (·.val)).map (kdKeyOf rl) := by
    rw [hconf, kd_conflictKeys_eq]
  have hclt : ∀ i ∈ conflicting.val, i.val < rows.val.length := by
    intro i hi
    have := List.mem_map_of_mem (f := (·.val)) hi
    rw [hconf, kdConflicting, List.mem_filter, List.mem_range] at this
    rw [kd_rowsRep_length hrows]; exact this.1
  step as ⟨distinct, hdist⟩
  step as ⟨b, hb⟩
  have hwf : WfHeap ctx.program.exprs.nodes.val heap := hpe.2.2.1
  have hlE : empties.val.length = (emptyParts rl).length := by simpa [ids] using hE.length_eq
  have hbt : b = true ↔ emptyParts rl = [] := by
    rw [hb]; simp [hlE]
  have hdt : distinct = true ↔ Distinct rl := by
    rw [hdist, kd_distinct_iff, hkeys]; simp
  have hlen : heap.cells.val.length + 2 ≤ Usize.max := by
    have : 1 ≤ Kd2Growth c Φ index rl := by unfold Kd2Growth; omega
    omega
  -- the leaves
  have leafBool : ∀ x : Bool, KdRows c Φ index rl = some (.val (.bool x)) →
      (do
        let (i, heap1) ← eval.cells.value_bool heap x
        ok (some (eval.outcome.Outcome.Val i), heap1) :
        Result ((Option eval.outcome.Outcome) × eval.heap.Heap)) ⦃ r =>
          Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
    intro x hx
    obtain ⟨v, heap', hv, hint, hrep⟩ := s1_value_bool hwf hlen x
    rw [hv]
    simp only [bind_ok]
    refine (spec_ok _).mpr ?_
    exact grow_of_interned hint (o := .val (.bool x)) hrep
      (hS _ hx _ (List.mem_append_right _ (by simp [outObjs])))
  have leafRaise : ∀ reqs : alloc.vec.Vec eval.heap.Requirement,
      List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap) reqs.val
        (KdReqs index rl) →
      (emptyParts rl ≠ [] ∨ (index = true ∧ ¬ Distinct rl)) →
      eval.outcomes.raise_all ctx heap frame (alloc.vec.Vec.deref reqs) ⦃ r =>
        Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
    intro reqs hreqs hcond
    have hd : (alloc.vec.Vec.deref reqs).val = reqs.val := s1_deref_val _
    have hreqs' : List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap)
        (alloc.vec.Vec.deref reqs).val (KdReqs index rl) := by rw [hd]; exact hreqs
    refine raise_all_grow_of ctx heap c frame Φ (alloc.vec.Vec.deref reqs) _ hpe hΦ hreqs'
      (kd_reqs_small hp51) (by unfold Kd2Growth Kd2Srcs at hroom; omega) ?_
    intro o ho
    exact hS o (by rw [kd_rows_raise c Φ index rl hcond]; exact ho)
  cases index with
  | false =>
    cases hbc : b with
    | true =>
      have hE0 : emptyParts rl = [] := hbt.mp hbc
      cases hdc : distinct with
      | true =>
        have hD : Distinct rl := hdt.mp hdc
        simp only [↓reduceIte, Bool.false_eq_true]
        exact leafBool true (kd_rows_true c Φ rl hE0 hD)
      | false =>
        have hD : ¬ Distinct rl := fun h => by simpa using hdt.mpr h |>.symm.trans hdc
        simp only [↓reduceIte, Bool.false_eq_true]
        exact leafBool false (kd_rows_false c Φ rl hE0 hD)
    | false =>
      have hE1 : emptyParts rl ≠ [] := fun h => by simpa [hbc] using hbt.mpr h
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [show eval.keyed.keyed_rows_loop2 = eval.keyed.keyed_rows_loop0 from rfl]
      step with kd_req_empties_spec empties (emptyParts rl) hE (alloc.vec.Vec.new eval.heap.Requirement) []
        .nil 0#usize (by simp) (by simp [alloc.vec.Vec.new]) as ⟨reqs, hreqs⟩
      exact leafRaise reqs (by simpa [KdReqs] using hreqs) (Or.inl hE1)
  | true =>
    have hKR : (KdReqs true rl).length = (emptyParts rl).length + (conflictKeys rl).length := by
      simp [KdReqs]
    have hKb : (KdReqs true rl).length < Usize.max := hreqcap
    have leafPairs : ∀ reqs : alloc.vec.Vec eval.heap.Requirement,
        List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap) reqs.val
          ((emptyParts rl).map .keyContainsValue) →
        (emptyParts rl ≠ [] ∨ (true = true ∧ ¬ Distinct rl)) →
        (do
          let reqs1 ← eval.keyed.keyed_rows_loop1 rows vs conflicting reqs 0#usize
          eval.outcomes.raise_all ctx heap frame reqs1.deref) ⦃ r =>
            Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
      intro reqs hreqs hcond
      have hlr : reqs.val.length = (emptyParts rl).length := by simpa using hreqs.length_eq
      have hlP : conflicting.val.length = (conflictKeys rl).length := by simp [hkeys]
      step with kd_req_keys_spec rows vs rl hrows conflicting hclt reqs
        ((emptyParts rl).map .keyContainsValue) hreqs 0#usize (by simp)
        (by simp; omega) as ⟨reqs1, hreqs1⟩
      have hk : (conflicting.val.drop 0).map
          (fun i => Requirement.keysDistinct (kdKeyOf rl i.val)) =
          (conflictKeys rl).map .keysDistinct := by
        simp [hkeys, Function.comp_def]
      rw [hk] at hreqs1
      exact leafRaise reqs1 (by simpa [KdReqs] using hreqs1) hcond
    cases hbc : b with
    | true =>
      have hE0 : emptyParts rl = [] := hbt.mp hbc
      cases hdc : distinct with
      | true =>
        have hD : Distinct rl := hdt.mp hdc
        simp only [↓reduceIte]
        apply spec_mono (kd_keyed_cell_spec heap rows vs rl hwf hlen hl30 hvl hlay hrows hlast)
        rintro r ⟨hg, table, -, hv, hcase⟩
        exact grow_of_one hg.2.1 hg.1 hcase (o := .val (.keyed rl)) hv
          (hS _ (kd_rows_keyed c Φ rl hE0 hD) _ (List.mem_append_right _ (by simp [outObjs])))
      | false =>
        have hD : ¬ Distinct rl := fun h => by simpa using hdt.mpr h |>.symm.trans hdc
        simp only [↓reduceIte, Bool.false_eq_true]
        step with kd_req_empties_spec empties (emptyParts rl) hE (alloc.vec.Vec.new eval.heap.Requirement) []
          .nil 0#usize (by simp) (by simp [alloc.vec.Vec.new, hlE]; omega) as ⟨reqs, hreqs⟩
        exact leafPairs reqs (by simpa using hreqs) (Or.inr ⟨rfl, hD⟩)
    | false =>
      have hE1 : emptyParts rl ≠ [] := fun h => by simpa [hbc] using hbt.mpr h
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [show eval.keyed.keyed_rows_loop2 = eval.keyed.keyed_rows_loop0 from rfl,
        show eval.keyed.keyed_rows_loop3 = eval.keyed.keyed_rows_loop1 from rfl]
      step with kd_req_empties_spec empties (emptyParts rl) hE (alloc.vec.Vec.new eval.heap.Requirement) []
        .nil 0#usize (by simp) (by simp [alloc.vec.Vec.new, hlE]; omega) as ⟨reqs, hreqs⟩
      exact leafPairs reqs (by simpa using hreqs) (Or.inl hE1)

/-- **`keyed_out` adds no cell relative to the objects of its outcome `keyedOut`.** -/
theorem keyed_out_grow (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (index : Bool) (vs : Slice Usize) (xs : List Value)
    (hpe : PureEnvR ctx heap c) (hbig : 2 ^ 60 ≤ Usize.max)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) (hx51 : xs.length ≤ 2 ^ 51)
    (hrl : ∀ rl, c.prog.parseRows xs.length xs = some rl → rl.length ≤ 2 ^ 30)
    (hcap : ∀ rl, c.prog.parseRows xs.length xs = some rl → (KdReqs index rl).length < Usize.max)
    (hroom : heap.cells.val.length + Kd2OutGrowth c Φ index xs + 1 < Usize.max)
    (hlast : ∀ rl, c.prog.parseRows xs.length xs = some rl → ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2)
    {S : List SObj}
    (hS : ∀ o, keyedOut c Φ index xs = some o →
      ∀ x ∈ GrowObjs.violParts c Φ o ++ outObjs c Φ o, x ∈ S) :
    eval.keyed.keyed_out ctx heap frame index vs ⦃ r =>
      Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  unfold eval.keyed.keyed_out
  have hlen : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  have hmax := Slice.length_ineq vs
  refine spec_bind (kd_parse_rows_spec ctx heap c.prog hpe.1 vs xs hvs) ?_
  intro o ho
  cases hpr : c.prog.parseRows xs.length xs with
  | none =>
    rw [hpr] at ho
    cases o with
    | none =>
      simp only [spec_ok]
      exact grow_refl _ _ _
    | some rows => exact ho.elim
  | some rl =>
    rw [hpr] at ho
    cases o with
    | none => exact ho.elim
    | some rows =>
      simp only
      have hpl := kd_pr_length c.prog xs.length xs rl le_rfl hpr
      have hrlen : rows.val.length = rl.length := kd_rowsRep_length ho.1
      have hrl30 : rl.length ≤ 2 ^ 30 := hrl rl hpr
      have hfl : (rl.flatMap (·.2)).length ≤ xs.length := by
        rw [← hpl]; exact kd_flat_le_sum rl
      have hroom' : heap.cells.val.length + Kd2Growth c Φ index rl + 1 < Usize.max := by
        unfold Kd2OutGrowth at hroom; rw [hpr] at hroom; exact hroom
      exact keyed_rows_grow ctx heap c frame Φ index rows vs rl hpe hΦ ho.1 ho.2
        (by
          rw [hrlen]
          have h1 : rl.length * rl.length ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul hrl30 hrl30
          have h2 : (2 : ℕ) ^ 30 * 2 ^ 30 = 2 ^ 60 := by norm_num
          omega)
        (by rw [hrlen]; exact hrl30) (by omega) (by omega) (le_trans hfl hx51) hroom' (hcap rl hpr)
        (hlast rl hpr) (fun o' h' => hS o' (by rw [kd_keyedOut_eq, hpr]; exact h'))

/-! ## `item_outcomes` -/

/-- The loop of `item_outcomes` (`item_outcomes_loop_spec`), with the growth relative to the values
of the instances of the rows of a table (`value_inst`). -/
theorem item_outcomes_loop_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (items : Slice eval.steps_lists.Item) (iss : List (List Outcome))
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + (rowIds items.val).toFinset.card + 1 < Usize.max)
    (hit : List.Forall₂ (ItemRep nodes heap) items.val iss)
    (hcap : iss.flatten.length < Usize.max) {S : List SObj}
    (hSI : ∀ ii outs, eval.steps_lists.Item.Row ii outs ∈ items.val → ∀ jj,
      InstanceRep nodes heap ii.val jj → SObj.val (.inst jj) ∈ S) :
    eval.steps_lists.item_outcomes_loop0 heap items (alloc.vec.Vec.new eval.outcome.Outcome)
        0#usize ⦃ r =>
      Grew nodes heap r.2 (rowIds items.val).toFinset.card ∧
        List.Forall₂ (OutcomeRep nodes r.2) r.1.val iss.flatten ∧ Grow nodes S 0 heap r.2 ⦄ := by
  have hl : items.val.length = iss.length := hit.length_eq
  unfold eval.steps_lists.item_outcomes_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Outcome × Usize) =>
      items.val.length - q.2.2.val)
    (inv := fun q => ∃ k, Grew nodes heap q.1 k ∧
      k ≤ (rowIds (items.val.take q.2.2.val)).toFinset.card ∧
      (∀ i ∈ rowIds (items.val.take q.2.2.val), ∃ jj : Nat,
        q.1.cells.val[jj]? = some (eval.heap.Cell.Inst i)) ∧ q.2.2.val ≤ items.val.length ∧
      List.Forall₂ (OutcomeRep nodes q.1) q.2.1.val (iss.take q.2.2.val).flatten ∧
      Grow nodes S 0 heap q.1)
  · rintro ⟨h1, os1, j⟩ ⟨k, hg, hk, hex, hj, hos1, hgr⟩
    simp only at hg hk hex hj hos1 hgr ⊢
    have hwf1 := hg.2.1
    have hlen1 : h1.cells.val.length + (rowIds items.val).toFinset.card <
        Usize.max + (rowIds items.val).toFinset.card := by
      have := hg.2.2.1
      have := rowIds_card_take_le items.val j.val
      omega
    have hlen1' : h1.cells.val.length + 2 ≤ Usize.max := by
      have := hg.2.2.1
      have := rowIds_card_take_le items.val j.val
      omega
    unfold eval.steps_lists.item_outcomes_loop0.body
    have hsl := Slice.len_val items
    by_cases hlt : j < Slice.len items
    · have hlt' : j.val < items.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [slice_index_ok items j _ (List.getElem?_eq_getElem hlt')]
      simp only [Std.bind_ok]
      obtain ⟨osj, hosj, hrep⟩ := s1_forall₂_getElem hit hlt'
      have htake : iss.take (j.val + 1) = iss.take j.val ++ [osj] := by
        rw [List.take_add_one, hosj]; rfl
      have hbound := flatten_take_succ_len iss j.val osj hosj
      have hosl := hos1.length_eq
      have hrt := rowIds_take_succ items.val j.val items.val[j.val]
        (List.getElem?_eq_getElem hlt')
      have hext := hg.1
      generalize hit' : items.val[j.val] = it at hrep hrt
      cases it with
      | Listed x outs =>
        obtain ⟨jj, oks, hx, hou, rfl⟩ := hrep
        simp only
        have hcap1 : os1.val.length < Usize.max := by
          simp only [List.length_append, List.length_cons] at hbound; omega
        step as ⟨os2, hos2⟩
        have hcap2 : os2.val.length + (outs.val.length - (0#usize).val) ≤ Usize.max := by
          have := hou.length_eq
          simp only [List.length_append, List.length_cons] at hbound
          rw [hos2]; simp only [List.length_append, List.length_singleton]; simp; omega
        obtain ⟨os3, h3, h3'⟩ := spec_imp_exists (item_copy_loop_spec outs os2 0#usize (by simp) hcap2)
        rw [h3]
        simp only [Std.bind_ok]
        step as ⟨j', hj'⟩
        refine ⟨⟨k, hg, ?_, ?_, by scalar_tac, ?_, hgr⟩, by scalar_tac⟩
        · rw [hj', hrt]; simp only [rowIds, List.filterMap_cons, List.filterMap_nil,
            List.append_nil]
          exact hk
        · rw [hj', hrt]; simp only [rowIds, List.filterMap_cons, List.filterMap_nil,
            List.append_nil]
          exact hex
        · rw [h3', hos2, hj', htake]
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
            List.append_nil]
          have : List.Forall₂ (OutcomeRep nodes h1) ([eval.outcome.Outcome.Val x] ++ outs.val)
              (Outcome.val (Value.inst jj) :: oks) :=
            .cons (.val (repMono hext hx)) (hou.imp fun _ _ ho => outcomeMono hext ho)
          have hh := List.rel_append hos1 this
          simpa [List.append_assoc] using hh
      | Row ii outs =>
        obtain ⟨jj, oks, hI, hou, rfl⟩ := hrep
        simp only
        have hI1 : InstanceRep nodes h1 ii.val jj := instanceMono hext hI
        have hcap1 : os1.val.length < Usize.max := by
          simp only [List.length_append, List.length_cons] at hbound; omega
        have hrid : rowIds [eval.steps_lists.Item.Row ii outs] = [ii] := rfl
        rw [hrid] at hrt
        by_cases hfound : ∃ jc : Nat, h1.cells.val[jc]? = some (eval.heap.Cell.Inst ii)
        · unfold eval.cells.value_inst
          obtain ⟨vi, hp, hv, hint⟩ := s1_intern hwf1 (eval.heap.Draft.Inst ii)
            (fun h => False.elim h) (by simpa [HeapSpec.draftParts] using instance_lt hI1) trivial trivial
            trivial hlen1'
          rw [hv]
          simp only [Std.bind_ok, uncurry]
          obtain ⟨jc, hjc⟩ := id hfound
          have hh2 : hp = h1 := hint.2.2.2.2.2 ⟨jc, _, hjc, by simp [eval.heap.view]⟩
          subst hh2
          obtain ⟨cv, hc, hcv⟩ := hint.2.2.1
          have hvr : ValueRep nodes hp vi.val (.inst jj) := (HeapSpec.valueRep_iff_view hc hcv).mpr hI1
          step as ⟨os2, hos2⟩
          have hcap2 : os2.val.length + (outs.val.length - (0#usize).val) ≤ Usize.max := by
            have := hou.length_eq
            simp only [List.length_append, List.length_cons] at hbound
            rw [hos2]; simp only [List.length_append, List.length_singleton]; simp; omega
          obtain ⟨os3, h3, h3'⟩ := spec_imp_exists (item_copy_loop1_spec outs os2 0#usize (by simp) hcap2)
          rw [h3]
          simp only [Std.bind_ok]
          step as ⟨j', hj'⟩
          refine ⟨⟨k, hg, ?_, ?_, by scalar_tac, ?_, hgr⟩, by scalar_tac⟩
          · rw [hj', hrt]
            have : (rowIds (items.val.take j.val)).toFinset.card ≤
                (rowIds (items.val.take j.val) ++ [ii]).toFinset.card :=
              Finset.card_le_card (fun a ha => by simp only [List.mem_toFinset, List.mem_append] at ha ⊢; exact Or.inl ha)
            omega
          · rw [hj', hrt]
            intro i hi
            rcases List.mem_append.mp hi with hi | hi
            · exact hex i hi
            · simp only [List.mem_singleton] at hi
              subst hi
              exact hfound
          · rw [h3', hos2, hj', htake]
            simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
              List.append_nil]
            have : List.Forall₂ (OutcomeRep nodes hp) ([eval.outcome.Outcome.Val vi] ++ outs.val)
                (Outcome.val (Value.inst jj) :: oks) :=
              .cons (.val hvr) (hou.imp fun _ _ ho => outcomeMono hext ho)
            have hh := List.rel_append hos1 this
            simpa [List.append_assoc] using hh
        · have hjjS : SObj.val (.inst jj) ∈ S :=
            hSI ii outs (hit' ▸ List.getElem_mem hlt') jj hI
          obtain ⟨⟨vi, hp⟩, hv, hgv, hvr, hgw⟩ := spec_imp_exists
            (Apply.value_inst_grow h1 ii jj hwf1 hlen1' hI1 hjjS)
          rw [hv]
          simp only [Std.bind_ok, uncurry]
          have hnot : ii ∉ rowIds (items.val.take j.val) := fun hm => hfound (hex ii hm)
          have hhp := hgv.1
          have hcard : (rowIds (items.val.take j.val) ++ [ii]).toFinset.card =
              (rowIds (items.val.take j.val)).toFinset.card + 1 := by
            have hins : (rowIds (items.val.take j.val) ++ [ii]).toFinset =
                insert ii (rowIds (items.val.take j.val)).toFinset := by
              ext a; simp
            rw [hins, Finset.card_insert_of_notMem (by simpa using hnot)]
          have hg' : Grew nodes heap hp (k + 1) := by
            have := hg.trans hgv
            exact this
          step as ⟨os2, hos2⟩
          have hcap2 : os2.val.length + (outs.val.length - (0#usize).val) ≤ Usize.max := by
            have := hou.length_eq
            simp only [List.length_append, List.length_cons] at hbound
            rw [hos2]; simp only [List.length_append, List.length_singleton]; simp; omega
          obtain ⟨os3, h3, h3'⟩ := spec_imp_exists (item_copy_loop1_spec outs os2 0#usize (by simp) hcap2)
          rw [h3]
          simp only [Std.bind_ok]
          step as ⟨j', hj'⟩
          refine ⟨⟨k + 1, hg', ?_, ?_, by scalar_tac, ?_, by simpa using grow_trans hgr hgw⟩,
            by scalar_tac⟩
          · rw [hj', hrt, hcard]; omega
          · rw [hj', hrt]
            intro i hi
            rcases List.mem_append.mp hi with hi | hi
            · obtain ⟨jc, hjc⟩ := hex i hi
              exact ⟨jc, getElem?_ext hhp.1 hjc⟩
            · simp only [List.mem_singleton] at hi
              rw [hi]
              cases hvr with
              | @inst _ jv _ hcv hjv =>
                have hI2 : InstanceRep nodes hp ii.val jj := instanceMono hhp hI1
                have := hg'.2.1.2.2.2.2.2.1 _ _ _ hjv hI2
                have e1 : jv = ii := UScalar.eq_of_val_eq this
                subst e1
                exact ⟨_, hcv⟩
          · rw [h3', hos2, hj', htake]
            simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
              List.append_nil]
            have hmono : HeapExtends h1 hp := hhp
            have : List.Forall₂ (OutcomeRep nodes hp) ([eval.outcome.Outcome.Val vi] ++ outs.val)
                (Outcome.val (Value.inst jj) :: oks) :=
              .cons (.val hvr) (hou.imp fun _ _ ho => outcomeMono (HeapSpec.heapExtends_trans hext hhp) ho)
            have hh := List.rel_append (hos1.imp fun _ _ ho => outcomeMono hhp ho) this
            simpa [List.append_assoc] using hh
      | NoValue o =>
        obtain ⟨o', hor, rfl⟩ := hrep
        simp only
        have hcap1 : os1.val.length < Usize.max := by
          simp only [List.length_append, List.length_singleton] at hbound; omega
        step as ⟨os2, hos2⟩
        step as ⟨j', hj'⟩
        refine ⟨⟨k, hg, ?_, ?_, by scalar_tac, ?_, hgr⟩, by scalar_tac⟩
        · rw [hj', hrt]; simp only [rowIds, List.filterMap_cons, List.filterMap_nil,
            List.append_nil]
          exact hk
        · rw [hj', hrt]; simp only [rowIds, List.filterMap_cons, List.filterMap_nil,
            List.append_nil]
          exact hex
        · rw [hos2, hj', htake]
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          have hh := List.rel_append hos1 (List.Forall₂.cons (outcomeMono hext hor) List.Forall₂.nil)
          simpa using hh
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hj2 : j.val = items.val.length := by scalar_tac
      refine ⟨(Grew.mono hg ?_), ?_, hgr⟩
      · have := hk
        rw [hj2, List.take_length] at this
        exact this
      · rw [hj2, hl, List.take_length] at hos1
        exact hos1
  · refine ⟨0, Grew.refl hwf, ?_, ?_, by simp, ?_, grow_refl _ _ _⟩
    · simp
    · simp [rowIds]
    · simp [alloc.vec.Vec.new]

theorem item_outcomes_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (items : Slice eval.steps_lists.Item) (iss : List (List Outcome))
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + (rowIds items.val).toFinset.card + 1 < Usize.max)
    (hit : List.Forall₂ (ItemRep nodes heap) items.val iss)
    (hcap : iss.flatten.length < Usize.max) {S : List SObj}
    (hSI : ∀ ii outs, eval.steps_lists.Item.Row ii outs ∈ items.val → ∀ jj,
      InstanceRep nodes heap ii.val jj → SObj.val (.inst jj) ∈ S) :
    eval.steps_lists.item_outcomes heap items ⦃ r =>
      Grew nodes heap r.2 (rowIds items.val).toFinset.card ∧
        List.Forall₂ (OutcomeRep nodes r.2) r.1.val iss.flatten ∧ Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.steps_lists.item_outcomes
  exact item_outcomes_loop_grow heap items iss hwf hlen hit hcap hSI

/-! ## The end of `step_keyed` -/

open Classical in
/-- **The end of the loop of `step_keyed`** (`keyed_tail_core`) adds no cell relative to the values
of the instances of the rows of a table and the objects of its outcome. -/
theorem keyed_tail_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {L : Limits} {memo : eval.outcome.Memo} {es : List Entry}
    (hE : StepEnv ctx heap c L memo es) (frame v n i1 : Usize) (Φ : Frame) (index : Bool)
    (p : eval.outcome.Place)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (reads0 reads : alloc.vec.Vec eval.outcome.Place) (items : alloc.vec.Vec eval.steps_lists.Item)
    (iss : List (List Outcome)) (hge : ¬ i1 < n)
    (hone : eval.steps_lists.one_read p = ok reads0)
    (hinner : eval.steps_lists.step_keyed_loop0_loop0 ctx.program ctx.annotations ctx.tables ctx.request heap memo v n reads0
      (alloc.vec.Vec.new eval.steps_lists.Item) 0#usize = ok (heap, reads, items))
    (hitems : List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap) items.val iss)
    (hil : iss.length ≤ 2 ^ 30)
    (hcapI : iss.flatten.length < Usize.max) (hOk : TailOk c Φ index iss.flatten)
    {S : List SObj}
    (hSI : ∀ ii outs, eval.steps_lists.Item.Row ii outs ∈ items.val → ∀ jj,
      InstanceRep ctx.program.exprs.nodes.val heap ii.val jj → SObj.val (.inst jj) ∈ S)
    (hO : ∀ o, strict iss.flatten (keyedOut c Φ index) = some o →
      ∀ y ∈ GrowObjs.violParts c Φ o ++ outObjs c Φ o, y ∈ S) :
    ∀ rr, eval.steps_lists.step_keyed_loop0.body ctx.program ctx.annotations ctx.tables ctx.request memo frame index p v n heap i1 = ok rr →
      match rr with
      | .done z => Grow ctx.program.exprs.nodes.val S 0 heap z.2
      | .cont _ => False := by
  intro rr hz
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hpe := kk_pureEnv hE
  have hroomH : HeapRoom heap := hE.2.2.2.2.2.2.2.1
  have hbig := usize_max_big' (heap := heap) hroomH
  unfold HeapRoom at hroomH
  have hcl : (rowIds items.val).toFinset.card ≤ 2 ^ 30 := by
    have := rowIds_card_le_length items.val
    have := hitems.length_eq
    omega
  unfold eval.steps_lists.step_keyed_loop0.body at hz
  simp only [hge, ↓reduceIte, hone, hinner, Std.bind_ok, uncurry] at hz
  have hit' : List.Forall₂ (ItemRep ctx.program.exprs.nodes.val heap)
      (alloc.vec.Vec.deref items).val iss := by rw [s1_deref_val]; exact hitems
  have hitl : (alloc.vec.Vec.deref items).val = items.val := s1_deref_val _
  have hlen'' : heap.cells.val.length + (rowIds (alloc.vec.Vec.deref items).val).toFinset.card + 1 <
      Usize.max := by rw [hitl]; omega
  obtain ⟨⟨os, heap1⟩, hio, hg1, hosrep, hgr1⟩ := spec_imp_exists
    (item_outcomes_grow heap (alloc.vec.Vec.deref items) iss hwf hlen'' hit' hcapI (S := S)
      (by rw [hitl]; exact hSI))
  rw [hitl] at hg1
  dsimp only at hg1 hosrep hgr1
  have hhl : heap1.cells.val.length ≤ heap.cells.val.length + 2 ^ 30 := by
    have := hg1.2.2.1; omega
  rw [hio] at hz
  simp only [Std.bind_ok, uncurry] at hz
  have hpe1 : PureEnvR ctx heap1 c := (PureEnv.noRoom hpe).grew hg1
  have hΦ1 : FrameRep ctx.program.exprs.nodes.val heap1 frame.val Φ :=
    frameMono hg1.1 hΦ
  have hosrep' : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap1)
      (alloc.vec.Vec.deref os).val iss.flatten := by rw [s1_deref_val]; exact hosrep
  have hroomS : heap1.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨sr, heapS, hsr, hgS, hspec⟩ := pure_strict_r ctx heap1 c (alloc.vec.Vec.deref os)
    iss.flatten hpe1 hroomS hosrep'
  obtain ⟨sr', heapS', hsr', hgw⟩ := s1_spec_exists_pair
    (s1_strict_grow hpe1.2.2.1 hroomS (alloc.vec.Vec.deref os) hosrep')
  rw [hsr] at hsr'
  obtain ⟨e1, e2⟩ := Prod.mk.inj (s1_ok_inj hsr')
  subst e1 e2
  rw [hsr] at hz
  simp only [Std.bind_ok, uncurry] at hz
  cases sr with
  | Values vs =>
    have hS : heap1 = heapS := (s1_strict_values_heap hsr).symm
    subst hS
    obtain ⟨xs, hxs, hvs⟩ := hspec
    have hval : strict iss.flatten (keyedOut c Φ index) = keyedOut c Φ index xs :=
      kk_strict_values hxs _
    have hvr : ValuesRep ctx.program.exprs.nodes.val heap1 (alloc.vec.Vec.deref vs) xs := by
      rw [ValuesRep, s1_deref_val]; exact hvs
    obtain ⟨hx51, hrl, hcap, hgr, hlast⟩ := hOk xs hxs
    dsimp only at hz
    obtain ⟨⟨out, heap2⟩, hr, hgo⟩ := spec_imp_exists
      (keyed_out_grow ctx heap1 c frame Φ index (alloc.vec.Vec.deref vs) xs hpe1
        (by omega) hΦ1 hvr hx51 hrl hcap (by omega) hlast (S := S)
        (fun o ho => hO o (by rw [hval]; exact ho)))
    rw [hr] at hz
    cases out with
    | none => simp at hz
    | some o =>
      have hz' : rr = .done (.Done reads o, heap2) := by simpa using hz.symm
      subst hz'
      simpa using grow_trans hgr1 hgo
  | Violation o =>
    obtain ⟨hnall, hor⟩ := hspec
    have hval : strict iss.flatten (keyedOut c Φ index) = Outcome.combined iss.flatten :=
      kk_strict_needed hnall _
    have hz' : rr = .done (.Done reads o, heapS) := by simpa using hz.symm
    subst hz'
    have hcov : ∀ y ∈ srcsOf (Outcome.combined iss.flatten), y ∈ S := by
      intro y hy
      cases hnd : Outcome.combined iss.flatten with
      | none => rw [hnd] at hy; simp [srcsOf] at hy
      | some o'' =>
        rw [hnd] at hy
        exact hO o'' (by rw [hval, hnd]) y
          (List.mem_append_right _ (srcsOf_sub_outObjs c Φ o'' y hy))
    simpa using grow_trans hgr1 (hgw S hcov)

/-! ## The scan of the elements -/

theorem keyScan_need {M : Memo} {kp : Nat → Option Place} {q : Place} :
    ∀ {ls : List Nat}, keyScan M kp ls = .need q → ∃ l ∈ ls, kp l = some q := by
  intro ls
  induction ls with
  | nil => intro h; simp [keyScan] at h
  | cons l ls ih =>
    intro h
    cases hk : kp l with
    | none => simp [keyScan, hk] at h
    | some q0 =>
      cases hm : M q0 with
      | none =>
        simp only [keyScan, hk, hm, KScan.need.injEq] at h
        exact ⟨l, List.mem_cons_self, by rw [hk, h]⟩
      | some o =>
        cases hs : keyScan M kp ls with
        | need q1 =>
          simp only [keyScan, hk, hm, hs, KScan.prepend, KScan.need.injEq] at h
          subst h
          obtain ⟨l', hl', hk'⟩ := ih hs
          exact ⟨l', List.mem_cons_of_mem _ hl', hk'⟩
        | stuck => simp [keyScan, hk, hm, hs, KScan.prepend] at h
        | done a b => simp [keyScan, hk, hm, hs, KScan.prepend] at h

/-- A forced element that needs a place needs the member of the key of its instance. -/
theorem afterForce_need {c : Ctx} {M : Memo} {rt : List Place} {o : Outcome} {q : Place}
    (h : afterForce c M rt o = .need q) :
    ∃ j, o = .val (.inst j) ∧ q.frame ∈ GrowObjs.keyFrames c j := by
  cases o with
  | violation S hS => simp [afterForce] at h
  | val v =>
    cases v
    case inst j =>
      refine ⟨j, rfl, ?_⟩
      cases hD : c.prog.definitions[j.definition]? with
      | none => simp [afterForce, hD] at h
      | some D =>
        cases hk : keyScan M (Lemma.Proofs.KdKeyPlace D j) D.key with
        | need q1 =>
          simp only [afterForce, hD, hk, KScan.need.injEq] at h
          subst h
          obtain ⟨l, hl, hq⟩ := keyScan_need hk
          simp only [Lemma.Proofs.KdKeyPlace, Option.map_eq_some_iff] at hq
          obtain ⟨m, -, rfl⟩ := hq
          simp only [GrowObjs.keyFrames, hD]
          exact List.mem_map.mpr ⟨l, hl, rfl⟩
        | stuck => simp [afterForce, hD, hk] at h
        | done a b => simp [afterForce, hD, hk] at h
    all_goals simp [afterForce] at h

/-- **An element that needs a place** needs its pending thunk, or the member of the key of its
instance (`key_place`). -/
theorem elemScan_need {c : Ctx} {M : Memo} {T : Thunk} {q : Place}
    (h : elemScan c M T = .need q) :
    (∃ e Φ', T = .pending e Φ' ∧ q = ⟨Φ', e⟩) ∨
      ∃ j, GrowObjs.forcedInst M T = some j ∧ q.frame ∈ GrowObjs.keyFrames c j := by
  cases T with
  | ready v =>
    simp only [elemScan] at h
    obtain ⟨j, hj, hq⟩ := afterForce_need h
    cases hj
    exact Or.inr ⟨j, rfl, hq⟩
  | pending e Φ' =>
    cases hm : M ⟨Φ', e⟩ with
    | none =>
      simp only [elemScan, hm, KScan.need.injEq] at h
      exact Or.inl ⟨e, Φ', rfl, h.symm⟩
    | some o =>
      simp only [elemScan, hm] at h
      obtain ⟨j, rfl, hq⟩ := afterForce_need h
      exact Or.inr ⟨j, by simp [GrowObjs.forcedInst, hm], hq⟩

/-- The frame of a pending element of a list is a frame of the heap. -/
theorem pending_frame_held {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v k : Usize}
    {x : Value} {ts : List Thunk} (hx : ValueRep nodes heap v.val x) (hts : x.asList? = some ts)
    (hk : k.val < ts.length) {e : Expr} {Φ' : Frame} (hT : ts[k.val] = .pending e Φ') :
    ∃ j, ObjRep nodes heap j (.frame Φ') := by
  obtain ⟨r, -, hpost⟩ := spec_imp_exists (element_source_char heap v k x ts hx hts hk)
  rcases hpost with ⟨t, -, ht⟩ | ⟨i, I, -, -, hI, -⟩
  · rw [hT] at ht
    cases ht with
    | pending _ _ hf => exact ⟨_, hf⟩
  · rw [hT] at hI; cases hI

open Classical in
/-- The end of the first pass of `step_keyed` (`keyed_tail_char`): the last pass and the tail. -/
theorem keyed_tail_grow_at {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {L : Limits} {memo : eval.outcome.Memo} {es : List Entry}
    (hE : StepEnv ctx heap c L memo es) (frame v n i1 : Usize) (Φ : Frame) (index : Bool)
    (x : Value) (ts : List Ir.Thunk) (p : eval.outcome.Place) (p0 : Place)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x)
    (hts : x.asList? = some ts) (hn : n.val = ts.length) (hn30 : n.val ≤ 2 ^ 30)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p p0)
    (hOk : ∀ rs os, listScan c (Memo.ofEntries es) ts = .done rs os → TailOk c Φ index os)
    (hge : ¬ i1 < n) (PP : List Place) (OS : List Outcome)
    (hscan : listScan c (Memo.ofEntries es) ts = .done PP OS) {S : List SObj}
    (hSr : ∀ rl, x = .keyed rl → ∀ r ∈ rl, SObj.val (.inst r.1) ∈ S)
    (hO : ∀ o, strict OS (keyedOut c Φ index) = some o →
      ∀ y ∈ GrowObjs.violParts c Φ o ++ outObjs c Φ o, y ∈ S) :
    ∀ rr, eval.steps_lists.step_keyed_loop0.body ctx.program ctx.annotations ctx.tables ctx.request memo frame index p v n heap i1 = ok rr →
      match rr with
      | .done z => Grow ctx.program.exprs.nodes.val S 0 heap z.2
      | .cont _ => False := by
  have hmax := usize_max_big' (heap := heap) (hE.2.2.2.2.2.2.2.1)
  obtain ⟨-, hwf, -⟩ := stepEnv_parts hE
  obtain ⟨reads0, hone, hreads0⟩ := spec_imp_exists (one_read_spec p)
  have hrd0 : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) reads0.val [p0] := by
    rw [show reads0.val = [p] from hreads0]; exact .cons hp .nil
  have hinner := keyed_read_loop hE v n x ts hx hts hn hn30 n.val 0#usize reads0
    (alloc.vec.Vec.new eval.steps_lists.Item) [p0] [] PP OS (by simp) (by simp) hrd0
    (by simp [alloc.vec.Vec.new]) (by simp) (by simp [hreads0]) (by simp)
    (by simp [alloc.vec.Vec.new]) (by simpa using hscan)
  obtain ⟨⟨heap1, reads, items⟩, hrl, hh1, iss, hreads, hitems, hil, hflat, hci, hfrom⟩ :=
    spec_imp_exists hinner
  dsimp only at hh1 hreads hitems hfrom
  subst heap1
  simp only [List.flatten_nil, List.nil_append] at hflat
  have hil30 : iss.length ≤ 2 ^ 30 := by omega
  have hcapI : iss.flatten.length < Usize.max := by
    have : n.val * (2 ^ 32 + 1) ≤ 2 ^ 30 * (2 ^ 32 + 1) := Nat.mul_le_mul (by omega) le_rfl
    omega
  have hok : TailOk c Φ index iss.flatten := by rw [hflat]; exact hOk PP OS hscan
  refine keyed_tail_grow hE frame v n i1 Φ index p hΦ reads0 reads items iss hge hone hrl hitems
    hil30 hcapI hok ?_ ?_
  · intro ii outs hmem jj hI
    obtain ⟨rs, w, hc, r, hr, hri⟩ := hfrom _ hmem
    obtain ⟨rl, rfl, hrows⟩ := valueRep_keyed_cell hx hc
    obtain ⟨pr, hpr, hIp⟩ := rowsRep_mem _ rl hrows r hr
    rw [hri] at hIp
    have := QueryWorld.instanceRep_functional _ _ _ _ hI _ hIp
    subst this
    exact hSr rl rfl pr hpr
  · intro o ho
    exact hO o (by rw [← hflat]; exact ho)

open Classical in
/-- **The loop of `step_keyed`** (`keyed_loop_char`), from the element `i1`: a pass that needs a
place makes at most the frame of the member of a key; the end is `keyed_tail_grow_at`. -/
theorem keyed_loop_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {L : Limits} {memo : eval.outcome.Memo} {es : List Entry}
    (hE : StepEnv ctx heap c L memo es) (frame v n : Usize) (Φ : Frame) (index : Bool)
    (x : Value) (ts : List Ir.Thunk) (p : eval.outcome.Place) (p0 : Place)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hx : ValueRep ctx.program.exprs.nodes.val heap v.val x)
    (hts : x.asList? = some ts) (hn : n.val = ts.length) (hn30 : n.val ≤ 2 ^ 30)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p p0)
    (hOk : ∀ rs os, listScan c (Memo.ofEntries es) ts = .done rs os → TailOk c Φ index os)
    {S : List SObj}
    (hSf : ∀ t ∈ ts, ∀ j, GrowObjs.forcedInst (Memo.ofEntries es) t = some j →
      ∀ f ∈ GrowObjs.keyFrames c j, SObj.frame f ∈ S)
    (hSr : ∀ rl, x = .keyed rl → ∀ r ∈ rl, SObj.val (.inst r.1) ∈ S)
    (hO : ∀ rs os o, listScan c (Memo.ofEntries es) ts = .done rs os →
      strict os (keyedOut c Φ index) = some o →
      ∀ y ∈ GrowObjs.violParts c Φ o ++ outObjs c Φ o, y ∈ S) :
    ∀ (k : Nat) (i1 : Usize), n.val - i1.val = k → i1.val ≤ n.val →
      (∃ pp os, listScan c (Memo.ofEntries es) (ts.take i1.val) = .done pp os) →
      ∀ r, eval.steps_lists.step_keyed_loop0 ctx.program ctx.annotations ctx.tables ctx.request
        heap memo frame index p v n i1 = ok r →
      Grow ctx.program.exprs.nodes.val S 0 heap r.2 := by
  intro k
  induction k with
  | zero =>
    intro i1 hk hle hpre r hrun
    have hge : ¬ i1 < n := by scalar_tac
    have htake : ts.take i1.val = ts := List.take_of_length_le (by omega)
    rw [htake] at hpre
    obtain ⟨PP, OS, hscan⟩ := hpre
    have htail := keyed_tail_grow_at hE frame v n i1 Φ index x ts p p0 hΦ hx hts hn hn30 hp hOk
      hge PP OS hscan hSr (fun o ho => hO PP OS o hscan ho)
    unfold eval.steps_lists.step_keyed_loop0 at hrun
    rcases loop_ok_inv hrun with hb | ⟨y, hb, -⟩
    · exact htail _ hb
    · exact (htail _ hb).elim
  | succ k ih =>
    intro i1 hk hle hpre r hrun
    obtain ⟨pp, os, hpre⟩ := hpre
    have hlt : i1.val < n.val := by omega
    have hk' : i1.val < ts.length := by omega
    have hT : ts[i1.val]? = some ts[i1.val] := List.getElem?_eq_getElem hk'
    unfold eval.steps_lists.step_keyed_loop0 at hrun
    rcases keyed_scan_body hE frame v n i1 index p x ts hx hts hn hlt _ hT with
      ⟨-, e, he⟩ | hb
    · rcases loop_ok_inv hrun with hb' | ⟨y, hb', -⟩
      · exact absurd (he.symm.trans hb') (by simp)
      · exact absurd (he.symm.trans hb') (by simp)
    · rcases loop_ok_inv hrun with hb' | ⟨y, hb', hrest⟩
      · have hpost := spec_at hb hb'
        obtain ⟨s, heap1⟩ := r
        obtain ⟨q, q', -, hS, hg, hpp, hnew⟩ := hpost
        refine grow_of_new_cell hg.1 hg.2.1 hg.2.2.1 ?_
        rcases hnew with hl | hq
        · exact Or.inl hl
        · refine Or.inr ⟨.frame q'.frame, by rw [← hq]; exact hpp.1, ?_⟩
          rcases elemScan_need hS with ⟨e, Φ', hTe, rfl⟩ | ⟨j, hj, hf⟩
          · exact Or.inr (pending_frame_held hx hts hk' hTe)
          · exact Or.inl (hSf _ (List.getElem_mem hk') j hj _ hf)
      · have hpost := spec_at hb hb'
        obtain ⟨heap1, i2⟩ := y
        obtain ⟨hh, hi2, rs1, os1, hS⟩ := hpost
        subst heap1
        have hpre' : ∃ pp os, listScan c (Memo.ofEntries es) (ts.take i2.val) = .done pp os := by
          refine ⟨pp ++ rs1, os ++ os1, ?_⟩
          rw [hi2]
          apply (listScan_done_iff c (Memo.ofEntries es) _ _ _).mpr
          exact keys_take_succ hk' ((listScan_done_iff c _ _ _ _).mp hpre)
            ((elemScan_done_iff c _ _ _ _).mp hS)
        exact ih i2 (by omega) (by omega) hpre' r
          (by unfold eval.steps_lists.step_keyed_loop0; exact hrest)

/-! ## `unique` and `index` -/

/-- **`StepRefinesGrow.keyed`**: `unique` and `index` add no cell besides the frames of the members
of the keys they read, the values of the instances of the rows of a table, and the objects of their
outcome. -/
theorem stepGrow_keyed : StepRefinesGrow.keyed := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ hE hpl hfam - - hEx s heap' hstep S hS
  have hΦ := hpl.1
  have hop := hpl.2
  simp only at hΦ hop
  obtain ⟨index, le, hex⟩ : ∃ index le, e = keyedExpr index le := by
    cases e <;> simp only [Fam.keyed] at hfam <;>
      first | exact ⟨false, _, rfl⟩ | exact ⟨true, _, rfl⟩
  subst hex
  obtain ⟨a, hle, hRe⟩ : ∃ a, ExprRep ctx.program.exprs.nodes.val a.val le ∧
      eval.steps.step ctx heap memo place 0#usize =
        eval.steps_lists.step_keyed ctx heap memo place a index 0#usize := by
    cases index
    · simp only [keyedExpr, Bool.false_eq_true, ↓reduceIte] at hop
      cases hop
      rename_i a hn hx
      exact ⟨a, hx, kk_step_eq_unique hn⟩
    · simp only [keyedExpr, ↓reduceIte] at hop
      cases hop
      rename_i a hn hx
      exact ⟨a, hx, kk_step_eq_index hn⟩
  rw [hRe] at hstep
  have hK : ∀ y ∈ GrowObjs.keyed c (Memo.ofEntries es) ⟨Φ, keyedExpr index le⟩, y ∈ S :=
    fun y hy => hS y (List.mem_append_left _ (List.mem_append_left _ hy))
  have hRA : ∀ y ∈ GrowObjs.raiseAll c (Memo.ofEntries es) ⟨Φ, keyedExpr index le⟩, y ∈ S :=
    fun y hy => hS y (List.mem_append_left _ (List.mem_append_right _ hy))
  have hSO : ∀ y ∈ stepObjs c (Memo.ofEntries es) ⟨Φ, keyedExpr index le⟩, y ∈ S :=
    fun y hy => hS y (List.mem_append_right _ hy)
  have hkeyed : GrowObjs.keyed c (Memo.ofEntries es) ⟨Φ, keyedExpr index le⟩ =
      ((match Memo.ofEntries es ⟨Φ, le⟩ with
        | some (.val (.keyed rows)) => rows.map fun r => SObj.val (.inst r.1)
        | _ => []) ++
      (GrowObjs.listOf (Memo.ofEntries es) Φ le).flatMap fun t =>
        match GrowObjs.forcedInst (Memo.ofEntries es) t with
        | some j => (GrowObjs.keyFrames c j).map SObj.frame
        | none => []) := by
    cases index <;> rfl
  rw [hkeyed] at hK
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hroom := listRoom_of_env hE
  unfold eval.steps_lists.step_keyed at hstep
  rcases list_operand_spec heap memo es place.frame a Φ le hmemo hwf hprog hΦ hle hroom with
    ⟨v, hv, hn, e', he⟩ | hlo
  · rw [he] at hstep
    exact absurd hstep (by simp)
  obtain ⟨⟨lr, heap1⟩, hr, hr2, hmatch⟩ := spec_imp_exists hlo
  simp only at hr2
  subst heap1
  obtain ⟨⟨lr', heap1'⟩, hlr, hk⟩ := f1_bind_ok_inv hstep
  rw [hr] at hlr
  obtain ⟨e1, e2⟩ := Prod.mk.inj (s1_ok_inj hlr)
  subst e1 e2
  cases lr with
  | Need p =>
    exact grow_of_same (congrArg Prod.snd (s1_ok_inj hk)).symm
  | Pass p o =>
    obtain ⟨rv, -, hk2⟩ := f1_bind_ok_inv hk
    exact grow_of_same (congrArg Prod.snd (s1_ok_inj hk2)).symm
  | Elements p v n =>
    cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
    | none => rw [hm] at hmatch; exact hmatch.elim
    | some om =>
      cases om with
      | violation ss hs => rw [hm] at hmatch; exact hmatch.elim
      | val x =>
        rw [hm] at hmatch
        obtain ⟨hpp, hvx, ts, hts, hn, hn30⟩ := hmatch
        have hlist : GrowObjs.listOf (Memo.ofEntries es) Φ le = ts := by
          rw [listOf_of hm, asTs_of hts]
        rw [hm, hlist] at hK
        have hR : ruleScan c (Memo.ofEntries es) Φ le index =
            finish c Φ index [⟨Φ, le⟩] [] (listScan c (Memo.ofEntries es) ts) := by
          unfold ruleScan; rw [hm]; simp [hts]
        have hOk : ∀ rs os, listScan c (Memo.ofEntries es) ts = .done rs os →
            TailOk c Φ index os := by
          intro rs os hscan
          exact tailOk_of hE (by omega) ((listScan_done_iff c _ ts rs os).mp hscan)
            (fun xs hxs => keyedRoom_proof ctx heap c L memo es place Φ le index x ts rs os xs hE
              hpl hEx hm hts hscan hxs)
            (fun xs hxs => hEx.keyedRangeLast le (by cases index <;> simp [keyedExpr]) x ts rs os
              xs hm hts ((listScan_done_iff c _ ts rs os).mp hscan) hxs)
        have hSf : ∀ t ∈ ts, ∀ j, GrowObjs.forcedInst (Memo.ofEntries es) t = some j →
            ∀ f ∈ GrowObjs.keyFrames c j, SObj.frame f ∈ S := by
          intro t ht j hj f hf
          apply hK
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          rw [hj]
          exact List.mem_map.mpr ⟨f, hf, rfl⟩
        have hSr : ∀ rl, x = .keyed rl → ∀ r ∈ rl, SObj.val (.inst r.1) ∈ S := by
          intro rl hxr r hr
          subst hxr
          exact hK _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
        have hO : ∀ rs os o, listScan c (Memo.ofEntries es) ts = .done rs os →
            strict os (keyedOut c Φ index) = some o →
            ∀ y ∈ GrowObjs.violParts c Φ o ++ outObjs c Φ o, y ∈ S := by
          intro rs os o hscan ho y hy
          have hRd : ruleScan c (Memo.ofEntries es) Φ le index = .done (⟨Φ, le⟩ :: rs) os o := by
            rw [hR, hscan]; simp [finish, ho]
          have hst := ruleScan_done index hRd
          rcases List.mem_append.mp hy with hy | hy
          · apply hRA
            unfold GrowObjs.raiseAll
            rw [stepOut_of_step hst]
            exact hy
          · apply hSO
            rw [stepObjs_of_step hst]
            exact hy
        exact keyed_loop_grow hE place.frame v n Φ index x ts p ⟨Φ, le⟩ hΦ hvx hts hn (by omega)
          hpp hOk hSf hSr hO n.val 0#usize (by simp) (by simp) ⟨[], [], by simp [listScan]⟩
          (s, heap') hk

end Lemma.Link
