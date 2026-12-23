module

public import Proofs.Query.RustLists1FindRead
public import Proofs.Query.RustLists1FindScan

/-! Item 1: **the whole `find`** of `astep/lists.rs`
(lines 400 to 471) over one list of its list place.

- `foundAt_findForced`, `mem_fReadsL`: what the read loop meets.
- `frust_join`: what the Rust joins (`FFound`, `FViol` below `findReads`, and that nothing matches)
  is `FRust`.
- `none_matches_spec`: the Rust's `none_matches` is `noneMatches`.
- `find_tail_spec`: from the read of the list place to the end, when a run exists.
- `find_spec`: an error is a place the scan or the forcing needs and is not given (`FindErr`);
  otherwise the rep is exact for the closure of what it had joined with the outcomes of the abstract
  step at `find` (`frust_iff`), and the reads are those it had and the reads of the abstract step
  (`find_read_scan`), each once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-! ## What the read loop meets -/

/-- An element that may be found over the flags of `findForced` has a condition that may be `true`
and an element that may be forced. -/
theorem foundAt_findForced : ∀ (P : List ARep) (G : List Bool) (j : Nat),
    foundAt P (findForced P G) j = true →
    ∃ a f, P[j]? = some a ∧ G[j]? = some f ∧ a.mayBool true = true ∧ f = true
  | [], G, j, h => by simp [findForced, Decide.foundAt_nil] at h
  | r :: rs, [], j, h => by simp [findForced, foundAt] at h
  | r :: rs, f :: fs, 0, h => by
    rw [findForced, Decide.foundAt_zero] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨r, f, rfl, rfl, h.1, h.2.2⟩
  | r :: rs, f :: fs, j + 1, h => by
    rw [findForced, Decide.foundAt_succ, Bool.and_eq_true] at h
    obtain ⟨a, f', ha, hf, hb, hf'⟩ := foundAt_findForced rs fs j h.2
    exact ⟨a, f', by simpa using ha, by simpa using hf, hb, hf'⟩

theorem mem_fReadsL (πs : List Place) (ts : List Thunk) (FA : Nat → Bool) (ρ : Place) :
    ∀ m, ρ ∈ FReadsL πs ts FA m ↔ (∃ i, i < m ∧ πs[i]? = some ρ) ∨
      ∃ i t, i < m ∧ FA i = true ∧ ts[i]? = some t ∧ ρ ∈ t.reads
  | 0 => by simp [FReadsL]
  | k + 1 => by
    simp only [FReadsL, List.mem_append, mem_fReadsL πs ts FA ρ k]
    constructor
    · rintro ((⟨i, hi, h⟩ | ⟨i, t, hi, hf, ht, h⟩) | h | h)
      · exact Or.inl ⟨i, by omega, h⟩
      · exact Or.inr ⟨i, t, by omega, hf, ht, h⟩
      · refine Or.inl ⟨k, by omega, ?_⟩
        cases hk : πs[k]? with
        | none => rw [hk] at h; simp at h
        | some x => rw [hk] at h; simp at h; rw [h]
      · split at h
        · rename_i hf
          cases ht : ts[k]? with
          | none => rw [ht] at h; simp at h
          | some t =>
            rw [ht] at h
            exact Or.inr ⟨k, t, by omega, hf, ht, by simpa using h⟩
        · simp at h
    · rintro (⟨i, hi, h⟩ | ⟨i, t, hi, hf, ht, h⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact Or.inl (Or.inl ⟨i, hi, h⟩)
        · exact Or.inr (Or.inl (by simp [h]))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact Or.inl (Or.inr ⟨i, t, hi, hf, ht, h⟩)
        · exact Or.inr (Or.inr (by simp [hf, ht, h]))

/-- **What the Rust joins for `find`** is `FRust`: what forcing an element that may be found gives,
the violations of the conditions below `findReads`, and that nothing matches. -/
theorem frust_join {w : Late.World} {R : Place → ARec} {Φ : Ir.Frame} {ts : List Thunk} {ps : List Place}
    (hl : ps.length = ts.length) (hA : ∀ ρ ∈ fScan R ps, Late.ARec.Rep w ρ (R ρ)) (o : Outcome) :
    FRust w R Φ ts ps o ↔
      FFound w ts (foundAt (findPrefix (ps.map fun ρ => (R ρ).rep))
          (findForced (findPrefix (ps.map fun ρ => (R ρ).rep)) (ts.map (forcesB R))))
        (findReads (ps.map fun ρ => (R ρ).rep) (ts.map (forcesB R))) o ∨
      FViol w R ps (findReads (ps.map fun ρ => (R ρ).rep) (ts.map (forcesB R))) o ∨
      (o = w.ctx.raise Φ (.match_ []) ∧
        noneMatches (ps.map fun ρ => (R ρ).rep) (ts.map (forcesB R)) = true) := by
  have hlen : (ps.map fun ρ => (R ρ).rep).length = (ts.map (forcesB R)).length := by simp [hl]
  have hFA := foundAt_prefix _ _ hlen
  unfold FRust FFound FViol
  refine or_congr ?_ (or_congr ?_ Iff.rfl)
  · constructor
    · rintro ⟨j, t, hf, ht, ho⟩
      exact ⟨j, t, Decide.foundAt_lt _ _ j hlen hf, by rw [hFA]; exact hf, ht, ho⟩
    · rintro ⟨j, t, -, hf, ht, ho⟩
      exact ⟨j, t, by rw [← hFA]; exact hf, ht, ho⟩
  · constructor
    · rintro ⟨j, ρ, hj, hρ, ho⟩
      have hfr : findReads (ps.map fun ρ => (R ρ).rep) (ts.map (forcesB R)) ≤
          (fScan R ps).length := by
        rw [← findReads_prefix _ _ hlen, ← fScan_map]
        exact (findReads_le _ _).trans (by simp)
      have hjs : j < (fScan R ps).length := by omega
      have hρs : ρ ∈ fScan R ps := List.mem_of_getElem? (by rw [fScan_get hjs]; exact hρ)
      exact ⟨j, ρ, hj, hρ, (Decide.rep_mayViolation (hA ρ hρs)).mpr ⟨o, ho.1, ho.2⟩, ho⟩
    · rintro ⟨j, ρ, hj, hρ, -, ho⟩
      exact ⟨j, ρ, hj, hρ, ho⟩

/-- **`none_matches`** of `find` is `noneMatches`. -/
theorem none_matches_spec {heap2 : eval.heap.Heap} {reps : alloc.vec.Vec eval.query.table.Rep}
    {A : List ARep} {F : List Bool} (hlen : A.length = F.length)
    (hr : List.Forall₂ (RepRep nodes heap2) reps.val (findPrefix A)) {m n : Usize}
    (hm : m.val = findReads A F) (hn : n.val = A.length) :
    (if m = n then
      (if n = 0#usize then ok true else do
        let i ← n - 1#usize
        let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.query.table.Rep)
          reps i
        eval.query.decide.may_bool heap2 false r)
    else ok false) ⦃ b => b = noneMatches A F ⦄ := by
  unfold noneMatches
  rw [findReads_prefix A F hlen]
  by_cases hmn : m = n
  · have hmv : findReads A F = A.length := by rw [← hm, ← hn, hmn]
    simp only [hmn, ↓reduceIte, hmv, beq_self_eq_true, Bool.true_and]
    by_cases hn0 : n = 0#usize
    · have h0 : A.length = 0 := by rw [← hn, hn0]; rfl
      simp [hn0, h0]
    · have h0 : A.length ≠ 0 := by
        intro h; apply hn0; apply UScalar.eq_of_val_eq; rw [hn, h]; rfl
      simp only [hn0, ↓reduceIte]
      obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := n) (y := 1#usize) (by simp; omega)
      rw [hi, bind_ok]
      have hPl : (findPrefix A).length = A.length := by
        have h1 := findReads_le (findPrefix A) (findForced (findPrefix A) F)
        rw [findReads_prefix A F hlen, hmv] at h1
        have h2 := findPrefix_length_le A
        omega
      have hlt : i.val < (findPrefix A).length := by
        simp at hiv; omega
      obtain ⟨a, ha⟩ : ∃ a, (findPrefix A)[i.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨r, hrk, hra⟩ := Lemma.Link.forall₂_getElem?' hr ha
      rw [Lemma.Machine.scan_vec_index_ok _ _ _ hrk, bind_ok]
      refine spec_mono (may_bool_spec hra false) ?_
      intro b hb
      have hi' : i.val = A.length - 1 := by simp at hiv; omega
      rw [hb, ← hi', ha]
      have h0' : (A.length == 0) = false := by simpa using h0
      rw [h0', Bool.false_or]
  · simp only [hmn, ↓reduceIte, spec_ok]
    have : (findReads A F == A.length) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      apply hmn
      apply UScalar.eq_of_val_eq
      rw [hm, hn, h]
    rw [this, Bool.false_and]

/-! ## The whole `find` -/

/-- An error of `find`: a place that the scan looks at, or the place of an element looked at whose
condition may be `true`, that is not given, the first such. -/
def FindErr (nodes : List ir.program.Node) (heap : eval.heap.Heap) (gv : List Place)
    (R : Place → ARec) (πs : List Place) (ts : List Thunk) (q : eval.outcome.Place) : Prop :=
  ∃ π, PlaceRep nodes heap q π ∧ π ∉ gv ∧
    ((∃ k, (fScan R πs)[k]? = some π ∧ ∀ ρ ∈ (fScan R πs).take k, ρ ∈ gv) ∨
     ((∀ ρ ∈ fScan R πs, ρ ∈ gv) ∧ ∃ k, PendAt (findPrefix (πs.map fun ρ => (R ρ).rep)) ts k π ∧
        ∀ j ρ', j < k → PendAt (findPrefix (πs.map fun ρ => (R ρ).rep)) ts j ρ' → ρ' ∈ gv))

/-- **`find` ends `Ok`**: every place the scan looks at is given, and every place of an element
looked at whose condition may be `true` is given. -/
def FindDone (gv : List Place) (R : Place → ARec) (πs : List Place) (ts : List Thunk) : Prop :=
  (∀ ρ ∈ fScan R πs, ρ ∈ gv) ∧
  ∀ j ρ, PendAt (findPrefix (πs.map fun ρ => (R ρ).rep)) ts j ρ → ρ ∈ gv

/-- What `find` gives when every place it needs is given: the rep is exact for the closure of what
it had joined with the outcomes of the abstract step, the size, and the reads. -/
abbrev FindOk (nodes : List ir.program.Node) (w : Late.World) (R : Place → ARec) (Φ : Ir.Frame)
    (l cond : Expr) (ts : List Thunk) (A : ARep) (rs : List Place) (T : Outcome → Prop)
    (heap' : eval.heap.Heap) (g' : eval.query.astep.Gathered) : Prop :=
  ∃ C rs', GatheredRep nodes heap' g' C rs' g'.any ∧
    Exact (Clo (Union T (StepOut w ⟨Φ, .find l cond⟩))) C ∧
    C.size ≤ A.size + FSz R ts (foundAt
        ((elementPlaces (.find l cond) Φ ts cond).map fun ρ => (R ρ).rep) (ts.map (forcesB R)))
        ts.length + (ARep.ofOutcome (w.ctx.raise Φ (.match_ []))).size ∧
    (rs.Nodup → rs'.Nodup) ∧
    ∀ ρ, ρ ∈ rs' ↔ ρ ∈ rs ∨ ∃ M rs o, Late.AStep w M ⟨Φ, .find l cond⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs

theorem gatheredRep_any {heap : eval.heap.Heap} {g : eval.query.astep.Gathered} {a : ARep}
    {rs : List Place} {any : Bool} (h : GatheredRep nodes heap g a rs any) :
    GatheredRep nodes heap g a rs g.any := ⟨h.1, h.2.1, rfl⟩

open Lemma.eval.query.astep Lemma.plan.occurrences.Direct.Insts

theorem foundAt_thunk {A : List ARep} {ts : List Thunk} {R : Place → ARec}
    {flags : List Bool} (hfv : flags = findForced (findPrefix A) (ts.map (forcesB R))) : ∀ (j : Nat), foundAt (findPrefix A) flags j = true → ∃ a t,
      (findPrefix A)[j]? = some a ∧ ts[j]? = some t ∧ a.mayBool true = true ∧
      forcesB R t = true := by
    intro j hj
    rw [hfv] at hj
    obtain ⟨a, f, ha, hf, hb, hf'⟩ := foundAt_findForced _ _ j hj
    rw [List.getElem?_map] at hf
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hf
    exact ⟨a, t, ha, ht, hb, hf'⟩

theorem after_candidates {M : Type} (g2 : Gathered) (state : M)
    {ps : alloc.vec.Vec eval.outcome.Place} {reps : alloc.vec.Vec eval.query.table.Rep}
    {heap : eval.heap.Heap} {A : List ARep} {F : List Bool} {m : Usize}
    (hlen : A.length = F.length) (hr : List.Forall₂ (RepRep nodes heap) reps.val (findPrefix A))
    (hm : m.val = findReads A F) (hnl : (alloc.vec.Vec.len ps).val = A.length) :
     (if m = alloc.vec.Vec.len ps then (do
          let b ← if alloc.vec.Vec.len ps = 0#usize then ok true else do
            let i ← alloc.vec.Vec.len ps - 1#usize
            let rep ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.query.table.Rep) reps i
            eval.query.decide.may_bool heap false rep
          ok (g2,state,b) : Result (Gathered × M × Bool))
        else ok (g2,state,false)) = ok (g2,state,noneMatches A F) := by
    obtain ⟨b, hb, rfl⟩ := spec_imp_exists (none_matches_spec (heap2 := heap) hlen hr hm hnl)
    by_cases same : m = alloc.vec.Vec.len ps
    · simp only [same,↓reduceIte] at hb ⊢
      rw [hb,bind_ok]
    · simp only [same,↓reduceIte] at hb ⊢
      rw [ok_injective hb]

/-- The suffix that constructs the final match violation and merges its outcomes. -/
def findFailure {M : Type} (buffer : eval.steps_lists.FindBuffer M)
    (ids : eval.table.IndexBuffer M) (heap2 : eval.heap.Heap) («at» : lists.At)
    (g3 : Gathered) (h3 : M) :
    Result (core.result.Result Unit eval.query.table.Halt × eval.heap.Heap × Gathered × M) := do
  let (raised,h4,dst) ← buffer.no_match h3 «at».ctx heap2 «at».place.frame
  let rr ← lists.allocated raised
  let branch ← core.result.Result.Insts.CoreOpsTry.branch rr
  match branch with
  | .Continue o =>
    let (rep,h5) ← eval.query.table.Rep.try_of_outcome ids dst o h4
    let rr ← lists.allocated rep
    let branch ← core.result.Result.Insts.CoreOpsTry.branch rr
    match branch with
    | .Continue rep =>
      let (joined,g4,h6) ← g3.try_join_rep ids rep h5
      let rr ← lists.allocated joined
      let branch ← core.result.Result.Insts.CoreOpsTry.branch rr
      match branch with
      | .Continue _ => ok (.Ok (),dst,g4,h6)
      | .Break e =>
        let out ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame eval.query.table.Halt) e
        ok (out,dst,g4,h6)
    | .Break e =>
      let out ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.query.table.Halt) e
      ok (out,dst,g3,h5)
  | .Break e =>
    let out ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame eval.query.table.Halt) e
    ok (out,dst,g3,h4)

/-- After a completed prefix, merge the reads and raise the no-match
    requirement only when every condition may be false. -/
def findTailWith {M : Type} (buffer : eval.steps_lists.FindBuffer M)
    (ids : eval.table.IndexBuffer M) (places : plan.typing.Slot M eval.outcome.Place)
    (heap2 : eval.heap.Heap) («at» : eval.query.astep.lists.At)
    (ps : alloc.vec.Vec eval.outcome.Place) (reps : alloc.vec.Vec eval.query.table.Rep)
    (forced : alloc.vec.Vec Bool)
    (found : alloc.vec.Vec (Option (eval.query.table.Rep × Option eval.outcome.Place)))
    (m : Usize) (g : eval.query.astep.Gathered) (host : M) :
    Result ((core.result.Result Unit eval.query.table.Halt) × eval.heap.Heap ×
      eval.query.astep.Gathered × M) := do
  let (r,g1,h1) ← g.try_read ids places «at».rho host
  let r1 ← lists.allocated r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | .Continue _ =>
    let (r2,g2,h2) ← lists.find_results ids places
      heap2 ps.deref reps.deref (forced.deref,found.deref) m g1 h1
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | .Continue _ =>
      let (g3,h3,noneMatches) ←
        if m = alloc.vec.Vec.len ps then do
          let b ← if alloc.vec.Vec.len ps = 0#usize then ok true else do
            let i ← alloc.vec.Vec.len ps - 1#usize
            let rep ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.query.table.Rep) reps i
            eval.query.decide.may_bool heap2 false rep
          ok (g2,h2,b)
        else ok (g2,h2,false)
      if noneMatches then
        findFailure buffer ids heap2 «at» g3 h3
      else ok (.Ok (),heap2,g3,h3)
    | .Break e =>
      let out ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.query.table.Halt) e
      ok (out,heap2,g2,h2)
  | .Break e =>
    let out ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame eval.query.table.Halt) e
    ok (out,heap2,g1,h1)

abbrev findTail (heap2 : eval.heap.Heap) («at» : eval.query.astep.lists.At)
    (ps : alloc.vec.Vec eval.outcome.Place) (reps : alloc.vec.Vec eval.query.table.Rep)
    (forced : alloc.vec.Vec Bool)
    (found : alloc.vec.Vec (Option (eval.query.table.Rep × Option eval.outcome.Place)))
    (m : Usize) (g : eval.query.astep.Gathered) :
    Result ((core.result.Result Unit eval.query.table.Halt) × eval.heap.Heap ×
      eval.query.astep.Gathered × Unit) :=
  findTailWith Lemma_irEvalSteps_listsFindBuffer directIds (Lemma_irPlanTypingSlot eval.outcome.Place)
    heap2 «at» ps reps forced found m g ()

/-- **The tail of `find`**, when a run exists (not some condition and none read): the list place
read, the read loop, and that nothing matches; `FindOk`. -/
theorem find_tail_spec {w : Late.World} {«at» : eval.query.astep.lists.At}
    (hN : nodes = «at».ctx.program.exprs.nodes.val)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (hsm : CellsSmall heap)
    (hroomH : heap.cells.val.length + 3 < Usize.max) (hE : RaiseEnv «at».ctx w.ctx)
    {R : Place → ARec} {Φ : Ir.Frame} {l cond : Expr} {v : Value} {ts : List Thunk}
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hΦ : FrameRep nodes heap «at».place.frame.val Φ)
    (hrho : PlaceRep nodes heap «at».rho ⟨Φ, l⟩)
    (hAx : ∀ ρ ∈ fScan R (elementPlaces (.find l cond) Φ ts cond), Late.ARec.Rep w ρ (R ρ))
    (hF : ∀ j t e Ψ, j < (fScan R (elementPlaces (.find l cond) Φ ts cond)).length →
      ts[j]? = some t → t = .pending e Ψ →
      (R ⟨Φ.extend (.find l cond) t (j + 1), cond⟩).rep.mayBool true = true →
      Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩))
    {ps : alloc.vec.Vec eval.outcome.Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val (elementPlaces (.find l cond) Φ ts cond))
    {reps : alloc.vec.Vec eval.query.table.Rep}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val
      (findPrefix ((elementPlaces (.find l cond) Φ ts cond).map fun ρ => (R ρ).rep)))
    {forced : alloc.vec.Vec Bool}
    (hfv : forced.val = findForced
      (findPrefix ((elementPlaces (.find l cond) Φ ts cond).map fun ρ => (R ρ).rep))
      (ts.map (forcesB R)))
    {found : alloc.vec.Vec (Option (eval.query.table.Rep × Option eval.outcome.Place))}
    (hdr : ∀ (j : Nat) a t o,
      (findPrefix ((elementPlaces (.find l cond) Φ ts cond).map fun ρ => (R ρ).rep))[j]? = some a →
      ts[j]? = some t → found.val[j]? = some o → FoundRel nodes heap R a t o)
    (hdl : found.val.length =
      (findPrefix ((elementPlaces (.find l cond) Φ ts cond).map fun ρ => (R ρ).rep)).length)
    {m : Usize}
    (hm : m.val = findReads ((elementPlaces (.find l cond) Φ ts cond).map fun ρ => (R ρ).rep)
      (ts.map (forcesB R)))
    (hrun : ¬ (0 < ts.length ∧ m.val = 0))
    {g : eval.query.astep.Gathered} {Ag : ARep} {rs : List Place} {any : Bool}
    {T : Outcome → Prop} (hg : GatheredRep nodes heap g Ag rs any) (hAg : Exact (Clo T) Ag)
    (hroomR : rs.length + 2 * ts.length + 3 ≤ Usize.max)
    {K : Nat} (hfK : ∀ j t, foundAt (findPrefix ((elementPlaces (.find l cond) Φ ts cond).map
      fun ρ => (R ρ).rep)) forced.val j = true → ts[j]? = some t → fSize R t ≤ K)
    (hroomC : 3 * (heap.cells.val.length + 3) + K + 3 ≤ Usize.max) :
    findTail heap «at» ps reps forced found m g ⦃ r => r.1 = .Ok () ∧ Grew nodes heap r.2.1 3 ∧
      FindOk nodes w R Φ l cond ts Ag rs T r.2.1 r.2.2.1 ⦄ := by
  subst hN
  classical
  set πs := elementPlaces (.find l cond) Φ ts cond with hπs
  set A := πs.map fun ρ => (R ρ).rep with hAdef
  set F := ts.map (forcesB R) with hFdef
  have hπl : πs.length = ts.length := by rw [hπs, elementPlaces_length]
  have hlen : A.length = F.length := by simp [hAdef, hFdef, hπl]
  have hAsc : findPrefix A = (fScan R πs).map fun ρ => (R ρ).rep := (fScan_map R πs).symm
  have hAp : (findPrefix A).length ≤ πs.length := by
    have := findPrefix_length_le A; simp [hAdef] at this; omega
  have hfl : forced.val.length = (findPrefix A).length := by
    rw [hfv, findForced_length_min]; have := findPrefix_length_le A; omega
  have hFA : foundAt (findPrefix A) forced.val = foundAt A F := by
    funext j; rw [hfv, foundAt_prefix A F hlen]
  have count : m.val = findReads (findPrefix A) forced.val := by
    rw [hfv, findReads_prefix A F hlen, hm]
  have hmA : m.val ≤ (findPrefix A).length := count.trans_le (findReads_le _ _)
  have hmn : m.val ≤ ts.length := by omega
  have hAs : ∀ (j : Nat) ρ, j < (findPrefix A).length → πs[j]? = some ρ →
      (findPrefix A)[j]? = some (R ρ).rep := by
    intro j ρ hj hρ
    have hj' : j < (fScan R πs).length := by rw [hAsc] at hj; simpa using hj
    rw [hAsc, List.getElem?_map, fScan_get hj', hρ]; rfl
  have hscan : ∀ (j : Nat) ρ, j < (findPrefix A).length → πs[j]? = some ρ → ρ ∈ fScan R πs := by
    intro j ρ hj hρ
    have hj' : j < (fScan R πs).length := by rw [hAsc] at hj; simpa using hj
    exact List.mem_of_getElem? (by rw [fScan_get hj']; exact hρ)
  have hEc : ∀ (j : Nat) ρ, j < (findPrefix A).length → πs[j]? = some ρ → Late.ARec.Rep w ρ (R ρ) :=
    fun j ρ hj hρ => hAx ρ (hscan j ρ hj hρ)
  have hfz := foundAt_thunk hfv
  have hEf : ∀ (j : Nat) e Ψ, foundAt (findPrefix A) forced.val j = true →
      ts[j]? = some (.pending e Ψ) → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) := by
    intro j e Ψ hj ht
    obtain ⟨a, t, ha, ht', hb, -⟩ := hfz j hj
    rw [ht] at ht'
    cases ht'
    have hjl : j < (findPrefix A).length := (List.getElem?_eq_some_iff.mp ha).1
    have hρ : πs[j]? = some ⟨Φ.extend (.find l cond) (.pending e Ψ) (j + 1), cond⟩ := by
      rw [hπs, elementPlaces_get, ht]; rfl
    have ha' := hAs j _ hjl hρ
    rw [ha] at ha'
    cases ha'
    exact hF j _ e Ψ (by rw [hAsc] at hjl; simpa using hjl) ht rfl hb
  -- what the abstract step gives and reads
  have hSO : ∀ o, StepOut w ⟨Φ, .find l cond⟩ o ↔
      FFound w ts (foundAt (findPrefix A) forced.val) m.val o ∨ FViol w R πs m.val o ∨
        (o = w.ctx.raise Φ (.match_ []) ∧ noneMatches A F = true) := by
    intro o
    unfold StepOut
    rw [frust_iff hpin hv hch hAx hF o, frust_join hπl hAx o, hfv, hm]
  have hRd : ∀ ρ, (∃ M rs o, Late.AStep w M ⟨Φ, .find l cond⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      ρ = ⟨Φ, l⟩ ∨ (∃ i, i < m.val ∧ πs[i]? = some ρ) ∨
        ∃ i t, i < m.val ∧ foundAt (findPrefix A) forced.val i = true ∧ ts[i]? = some t ∧
          ρ ∈ t.reads := by
    intro ρ
    rw [find_read_scan hpin hv hch hAx hF ρ, ← hm, hFA]
    simp only [hrun, not_false_eq_true, true_and]
    refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    constructor
    · rintro ⟨i, t, hf, ht, h⟩
      exact ⟨i, t, by rw [hm]; exact Decide.foundAt_lt _ _ i hlen hf, hf, ht, h⟩
    · rintro ⟨i, t, -, hf, ht, h⟩
      exact ⟨i, t, hf, ht, h⟩
  have hFSz : FSz R ts (foundAt (findPrefix A) forced.val) m.val ≤
      FSz R ts (foundAt A F) ts.length := by
    rw [hFA]; exact fSz_mono R ts _ hmn
  unfold findTail findTailWith findFailure
  -- the list place
  obtain ⟨g1, hg1, hg1r, -⟩ := spec_imp_exists (gathered_read_spec hn hw hg hrho (by omega))
  simp only [direct_read,hg1,bind_ok,uncurry,lists.allocated,QueryWorld.branch_ok']
  set rs1 := (if (⟨Φ, l⟩ : Place) ∈ rs then rs else rs ++ [⟨Φ, l⟩]) with hrs1
  have hrs1m : ∀ ρ, ρ ∈ rs1 ↔ ρ ∈ rs ∨ ρ = ⟨Φ, l⟩ := by
    intro ρ; rw [hrs1]; split <;> simp_all
  have hrs1n : rs.Nodup → rs1.Nodup := by
    intro h; rw [hrs1]; split
    · exact h
    · rename_i hm'; exact List.nodup_append.mpr ⟨h, List.nodup_singleton _, by simp; intro a ha h; exact hm' (h ▸ ha)⟩
  have hrs1l : rs1.length ≤ rs.length + 1 := by rw [hrs1]; split <;> simp
  -- the read loop
  obtain ⟨⟨res2,g2,⟨⟩⟩, hg2, heq, C, any2, hg2r, hC, hCs⟩ := spec_imp_exists (find_loop2_spec (w := w) (T := T)
    hn hw hp hr hfl hdr hdl hAs hAp hfz hEc hEf (A := Ag) (rs := rs1) (any := any) (m := m) hmA count
    hfK (by omega) (by omega) hg1r hAg)
  dsimp only at heq hg2r
  subst res2
  simp only [hg2,bind_ok,uncurry,QueryWorld.branch_ok']
  -- `none_matches`
  have hnl : (alloc.vec.Vec.len ps).val = A.length := by
    show ps.val.length = A.length
    rw [hp.length_eq]; simp [hAdef]
  have answer := after_candidates g2 () hlen hr hm hnl
  rw [answer,bind_ok]
  simp only [uncurry]
  -- the reads
  have hreads : ∀ ρ, ρ ∈ readsAdd rs1 (FReadsL πs ts (foundAt (findPrefix A) forced.val) m.val) ↔
      ρ ∈ rs ∨ ∃ M rs o, Late.AStep w M ⟨Φ, .find l cond⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
    intro ρ
    rw [mem_readsAdd, hrs1m, mem_fReadsL, hRd]
    simp only [or_assoc]
  have hnodup : rs.Nodup →
      (readsAdd rs1 (FReadsL πs ts (foundAt (findPrefix A) forced.val) m.val)).Nodup :=
    fun h => nodup_readsAdd (hrs1n h) _
  cases hnm : noneMatches A F with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (spec_ok _).mpr ⟨rfl, (Grew.refl hw).mono (by omega), C, _, gatheredRep_any hg2r, ?_, ?_,
      hnodup, hreads⟩
    · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC
      simp only [RecordJoin.Union, hSO, hnm, Bool.false_eq_true, and_false, or_false]
    · refine le_trans hCs ?_
      have := hFSz
      have e : FSz R ts (foundAt (List.map (fun ρ => (R ρ).rep)
          (elementPlaces (l.find cond) Φ ts cond)) (List.map (forcesB R) ts)) ts.length =
          FSz R ts (foundAt A F) ts.length := rfl
      rw [e]
      omega
  | true =>
    simp only [↓reduceIte]
    have hreq : Lists.RequirementRep «at».ctx.program.exprs.nodes.val heap
        (eval.heap.Requirement.Match (alloc.vec.Vec.new Usize)) (.match_ []) := by
      simp [Lists.RequirementRep, ids, alloc.vec.Vec.new]
    obtain ⟨o, heap3, hr3, hx3, hl3, hsm3, hw3, ho3⟩ := raise_one hE hw hsm hroomH hΦ hreq
      (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens])
    simp only [Lemma_irEvalSteps_listsFindBuffer.no_match,hr3,bind_ok,uncurry,
      QueryWorld.branch_ok']
    obtain ⟨r, hr4, hr4v⟩ := spec_imp_exists (rep_of_outcome_spec hw3 ho3)
    unfold eval.query.table.Rep.of_outcome at hr4
    obtain ⟨⟨rep,⟨⟩⟩,run,copy⟩ := (bind_eq_ok ..).mp hr4
    cases rep with
    | Err => simp [uncurry,plan.types.copied] at copy
    | Ok rep =>
      cases ok_injective copy
      simp only [run,bind_ok,uncurry,QueryWorld.branch_ok']
      obtain ⟨g3, hg3, C3, hg3r, hC3, hC3s⟩ := spec_imp_exists (gathered_join_rep_spec hw3
        (gatheredRep_mono hx3 hg2r) hr4v (by
          have := Lemma.Link.WorldEnsure.repRep_size (gatheredRep_mono hx3 hg2r).1
          have := ofOutcome_size (w.ctx.raise Φ (.match_ []))
          omega) hC
        (exact_clo (aRep_ofOutcome_exact (w.ctx.raise Φ (.match_ [])))))
      simp only [direct_join,hg3,bind_ok,uncurry,QueryWorld.branch_ok',spec_ok]
      refine ⟨trivial, ⟨hx3, hw3, hl3, fun _ => hsm3⟩, C3, _, gatheredRep_any hg3r, ?_, ?_, hnodup,
        hreads⟩
      · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC3
        simp only [RecordJoin.Union, hSO, hnm, and_true, or_assoc]
      · have := hFSz
        have e : FSz R ts (foundAt (List.map (fun ρ => (R ρ).rep)
            (elementPlaces (l.find cond) Φ ts cond)) (List.map (forcesB R) ts)) ts.length =
            FSz R ts (foundAt A F) ts.length := rfl
        rw [e]
        omega

end Lemma.Link.QueryLists
