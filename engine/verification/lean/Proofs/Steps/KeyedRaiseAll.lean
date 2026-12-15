module
public import Proofs.Steps.KeyedRaise
public import Proofs.Steps.ListsIntern
public import Proofs.PassedList

/-! Package K1: `raise_all` of `engine/src/core/eval/outcomes.rs` against `Ctx.raiseAll`, and `raise`
against `Ctx.raise`, each with the cells that it adds: the subject once, and one source for each
requirement. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir
open Classical

/-- The sources of the requirements raised in a frame. -/
def KrSources (c : Ctx) (Φ : Frame) (rs : List Requirement) : List Source :=
  rs.map fun r => ⟨c.subject Φ, r⟩

/-- The number of distinct sources of the first `j` requirements. -/
noncomputable def KrD (c : Ctx) (Φ : Frame) (rs : List Requirement) (j : Nat) : Nat :=
  (Sources.dedup (KrSources c Φ (rs.take j))).length

theorem kr_foldl_ge (acc L : List Source) : acc.length ≤ (L.foldl Sources.step acc).length := by
  induction L generalizing acc with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldl_cons]
    refine le_trans ?_ (ih _)
    unfold Sources.step
    split_ifs <;> simp

theorem kr_foldl_le (acc L : List Source) :
    (L.foldl Sources.step acc).length ≤ acc.length + L.length := by
  induction L generalizing acc with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine le_trans (ih _) ?_
    unfold Sources.step
    split_ifs
    · simp
    · simp
      omega

theorem kr_dedup_snoc (L : List Source) (x : Source) :
    (Sources.dedup (L ++ [x])).length =
      (Sources.dedup L).length + if x ∈ L then 0 else 1 := by
  rw [Sources.dedup_eq, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [← Sources.dedup_eq]
  unfold Sources.step
  have hm : x ∈ Sources.dedup L ↔ x ∈ L := Sources.mem_dedup
  by_cases h : x ∈ L
  · simp [hm.mpr h, h]
  · have : x ∉ Sources.dedup L := fun h' => h (hm.mp h')
    simp [this, h]

theorem kr_dedup_prefix (L M : List Source) :
    (Sources.dedup L).length ≤ (Sources.dedup (L ++ M)).length := by
  rw [Sources.dedup_eq (L ++ M), List.foldl_append, ← Sources.dedup_eq L]
  exact kr_foldl_ge _ _

theorem kr_D_le (c : Ctx) (Φ : Frame) (rs : List Requirement) (j : Nat) :
    KrD c Φ rs j ≤ KrD c Φ rs rs.length := by
  unfold KrD
  by_cases hj : j ≤ rs.length
  · have : KrSources c Φ rs = KrSources c Φ (rs.take j) ++ KrSources c Φ (rs.drop j) := by
      unfold KrSources; rw [← List.map_append, List.take_append_drop]
    rw [List.take_of_length_le (le_refl _), this]
    exact kr_dedup_prefix _ _
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (le_refl _)]

theorem kr_D_succ (c : Ctx) (Φ : Frame) (rs : List Requirement) (j : Nat) (hj : j < rs.length) :
    KrD c Φ rs (j + 1) = KrD c Φ rs j +
      if (⟨c.subject Φ, rs[j]⟩ : Source) ∈ KrSources c Φ (rs.take j) then 0 else 1 := by
  unfold KrD
  have htake : rs.take (j + 1) = rs.take j ++ [rs[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    rfl
  rw [htake]
  unfold KrSources
  rw [List.map_append]
  exact kr_dedup_snoc _ _

theorem kr_D_one (c : Ctx) (Φ : Frame) (rs : List Requirement) (h : 0 < rs.length) :
    KrD c Φ rs 1 = 1 := by
  have h0 : KrD c Φ rs 0 = 0 := by simp [KrD, KrSources, Sources.dedup]
  have := kr_D_succ c Φ rs 0 h
  simpa [h0, KrSources] using this

theorem kr_srcs_mem {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : List Usize} {ss : List Source} (h : S1Srcs nodes heap vs ss) {x : Source}
    (hx : x ∈ ss) : ∃ a ∈ vs, SourceRep nodes heap a.val x := by
  induction h with
  | nil => simp at hx
  | @cons a b _ _ hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, List.mem_cons_self, hr⟩
    · obtain ⟨a', ha', hr'⟩ := ih hx
      exact ⟨a', List.mem_cons_of_mem _ ha', hr'⟩

/-- The loop of `raise_all`: the heap grows by at most one cell for the subject and one for each
distinct source, and the ids are the sources of the requirements, in order. -/
theorem kr_raise_all_loop {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap} {c : Ctx}
    {nodes : List ir.program.Node} (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hnodes : nodes = ctx.program.exprs.nodes.val) (hwf0 : WfHeap nodes heap0)
    (hwe : WfExprs nodes) (hsm0 : CellsSmall heap0) {frame : Usize} {Φ : Frame}
    (hfr : FrameRep nodes heap0 frame.val Φ) (reqs : Slice eval.heap.Requirement)
    (rs : List Requirement) (hr : List.Forall₂ (Lists.RequirementRep nodes heap0) reqs.val rs)
    (hrs : ∀ q ∈ rs, HeapSpec.ReqSmall q) (hroom : heap0.cells.val.length + 2 + KrD c Φ rs rs.length < Usize.max) :
    eval.outcomes.raise_all_loop ctx.program ctx.annotations ctx.tables ctx.request heap0 frame reqs (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      Grew nodes heap0 r.1 (1 + KrD c Φ rs rs.length) ∧
        S1Srcs nodes r.1 r.2.val (KrSources c Φ rs) ⦄ := by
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
      (0 < q.2.2.val → ∃ s0, SubjectRep nodes q.1 s0 (c.subject Φ)))
  · rintro ⟨h, srcs, j⟩ ⟨hj, hg, hsl, hS, hsub⟩
    simp only at hj hg hsl hS hsub ⊢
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
      refine ⟨by omega, ⟨HeapSpec.heapExtends_trans hext hext2, hwf2, ?_, fun hs => hsm2⟩, ?_, ?_, fun _ => hsub2, by omega⟩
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
      refine ⟨?_, hS⟩
      refine hg.mono ?_
      rw [hn]
      split_ifs <;> omega
  · refine ⟨by simp, ?_, by simp [alloc.vec.Vec.new], ?_, by simp⟩
    · simpa using Grew.refl hwf0
    · simp [KrSources]
      exact .nil

/-- `raise_all`: the violation `Ctx.raiseAll`, with one new cell for the subject, one for each
distinct source (a source that the heap has is found) and one for the violation. -/
def KdRaiseAllD : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (reqs : Slice eval.heap.Requirement) (rs : List Requirement), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap) reqs.val rs →
    (∀ q ∈ rs, HeapSpec.ReqSmall q) →
    heap.cells.val.length + 2 +
      (Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source))).length < Usize.max →
    ∃ o heap', eval.outcomes.raise_all ctx heap frame reqs = .ok (o, heap') ∧
      Grew ctx.program.exprs.nodes.val heap heap'
        (2 + (Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source))).length) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap' o (c.raiseAll Φ rs)

theorem kdRaiseAllD_proof : KdRaiseAllD := by
  intro ctx heap c frame Φ reqs rs hpe hΦ hr hrs hroom
  obtain ⟨hP, hWP, hwf, hδ, hroomH, hsm, hT⟩ := hpe
  have hKD : KrD c Φ rs rs.length = (Sources.dedup (KrSources c Φ rs)).length := by
    unfold KrD; rw [List.take_of_length_le (le_refl _)]
  obtain ⟨⟨heap1, srcs⟩, hl, hg, hS⟩ := s1_spec_exists
    (kr_raise_all_loop hP hT rfl hwf hWP.1 hsm hΦ reqs rs hr hrs (by rw [hKD]; exact hroom))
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
  rw [hKD] at hg
  have hroom' : heap.cells.val.length + 2 + (Sources.dedup (KrSources c Φ rs)).length <
      Usize.max := hroom
  have hg1 : Grew ctx.program.exprs.nodes.val heap heap1
      (1 + (Sources.dedup (KrSources c Φ rs)).length) := hg
  obtain ⟨o, heap2, ho, hg2, hop⟩ := s1_spec_exists_pair
    (s1_violation_of hg1.2.1 (by have := hg1.2.2.1; omega) (alloc.vec.Vec.deref v)
      (by rw [s1_deref_val]; exact hS')
      (by rw [s1_deref_val, hvp]
          exact (s1_foldl_keep (fun _ => True) _ [] List.nodup_nil (by simp) (by simp)).1))
  refine ⟨o, heap2, ?_, (hg1.trans hg2).mono
    (by show _ ≤ 2 + (Sources.dedup (KrSources c Φ rs)).length; omega), hop⟩
  unfold eval.outcomes.raise_all
  rw [hl]
  simpa [hv] using ho

theorem kr_dedup_le_length (L : List Source) : (Sources.dedup L).length ≤ L.length := by
  have := kr_foldl_le [] L
  simpa [Sources.dedup_eq] using this

/-- `raise_all`: the violation `Ctx.raiseAll`, with at most one new cell for the subject, one for
each requirement and one for the violation. -/
def KdRaiseAll : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (reqs : Slice eval.heap.Requirement) (rs : List Requirement), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    List.Forall₂ (Lists.RequirementRep ctx.program.exprs.nodes.val heap) reqs.val rs →
    (∀ q ∈ rs, HeapSpec.ReqSmall q) →
    heap.cells.val.length + reqs.val.length + 2 < Usize.max →
    ∃ o heap', eval.outcomes.raise_all ctx heap frame reqs = .ok (o, heap') ∧
      Grew ctx.program.exprs.nodes.val heap heap' (reqs.val.length + 2) ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap' o (c.raiseAll Φ rs)

theorem kdRaiseAll_proof : KdRaiseAll := by
  intro ctx heap c frame Φ reqs rs hpe hΦ hr hrs hroom
  have hn : reqs.val.length = rs.length := hr.length_eq
  have hle := kr_dedup_le_length (KrSources c Φ rs)
  have hlen : (KrSources c Φ rs).length = rs.length := by simp [KrSources]
  obtain ⟨o, heap', h1, hg, h3⟩ := kdRaiseAllD_proof ctx heap c frame Φ reqs rs hpe hΦ hr hrs
    (by unfold KrSources at hle hlen; omega)
  exact ⟨o, heap', h1, hg.mono (by unfold KrSources at hle hlen; omega), h3⟩

/-- `raise` of one requirement: `GvRaise` with the growth of `Grew`. -/
def KdRaise1 : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (r : eval.heap.Requirement) (q : Requirement),
    PureEnv ctx heap c → FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    Lists.RequirementRep ctx.program.exprs.nodes.val heap r q → HeapSpec.ReqSmall q →
    ∃ o heap', eval.outcomes.raise ctx heap frame r = .ok (o, heap') ∧
      Grew ctx.program.exprs.nodes.val heap heap' 3 ∧
      OutcomeRep ctx.program.exprs.nodes.val heap' o (c.raise Φ q)

theorem kdRaise1_proof : KdRaise1 := by
  intro ctx heap c frame Φ r q hpe hΦ hreq hrs
  obtain ⟨hP, hWP, hwf, hδ, hroom, hsm, hT⟩ := hpe
  have h := s1_raise hP hT rfl hwf hWP.1 (by unfold HeapRoom at hroom; omega) hsm hΦ hreq hrs
  obtain ⟨o, heap', hr, hx⟩ := s1_spec_exists_pair h
  exact ⟨o, heap', hr, ⟨hx.1, hx.2.1, hx.2.2.1, fun _ => hx.2.2.2.1⟩, hx.2.2.2.2⟩

end Lemma.Proofs
