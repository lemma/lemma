module

public import Proofs.Query.RustLists1FindLoops
public import Proofs.Query.RustSearchLoopAcc
public import Proofs.CommonRust
public import Proofs.Query.DirectEnd
public import Proofs.Query.DecisionSet
public import Proofs.Query.ViolationWrites

/-! The result scan of `find`.

Over the conditions below `m` it reads each condition; an element that may be found (`FA`) gives
what forcing it may give (`FFound`), read on its own; a condition that may be a violation gives its
violations (`FViol`). The heap does not change. the room of every join comes from the
cells of the heap (`repRep_size`: both reps are reps of the heap), not from the sizes of
the reps joined (`FSz`), which have no bound of their own; the size of the result is still within
`A.size + FSz`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- What forcing an element below `m` that may be found may give. -/
def FFound (w : Late.World) (ts : List Thunk) (FA : Nat → Bool) (m : Nat) (o : Outcome) : Prop :=
  ∃ j t, j < m ∧ FA j = true ∧ ts[j]? = some t ∧ Late.ForceOut w t o

/-- The violations of the conditions below `m` that may be one. -/
def FViol (w : Late.World) (R : Place → ARec) (πs : List Place) (m : Nat) (o : Outcome) : Prop :=
  ∃ j ρ, j < m ∧ πs[j]? = some ρ ∧ (R ρ).rep.mayViolation = true ∧ ViolOut w ρ o

/-- The places the loop reads below `k`, in order: each condition, then what forcing its element
reads when it may be found. -/
def FReadsL (πs : List Place) (ts : List Thunk) (FA : Nat → Bool) : Nat → List Place
  | 0 => []
  | k + 1 => FReadsL πs ts FA k ++
      (πs[k]?.toList ++ (if FA k then (ts[k]?.map Thunk.reads).getD [] else []))

/-- The size of the rep that forcing an element gives. -/
noncomputable def fSize (R : Place → ARec) : Thunk → Nat
  | .ready u => (ARep.ofOutcome (.val u)).size
  | .pending e Ψ => (R ⟨Ψ, e⟩).rep.size

/-- The sizes of the reps the loop joins below `k`. -/
noncomputable def FSz (R : Place → ARec) (ts : List Thunk) (FA : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => FSz R ts FA k + (if FA k then ((ts[k]?).map (fSize R)).getD 0 else 0)

theorem fReadsL_length (πs : List Place) (ts : List Thunk) (FA : Nat → Bool) :
    ∀ k, (FReadsL πs ts FA k).length ≤ 2 * k
  | 0 => by simp [FReadsL]
  | k + 1 => by
    have ih := fReadsL_length πs ts FA k
    have h1 : (πs[k]?.toList).length ≤ 1 := by cases πs[k]? <;> simp
    have h2 : (if FA k then (ts[k]?.map Thunk.reads).getD [] else []).length ≤ 1 := by
      split
      · cases ts[k]? with
        | none => simp
        | some t => cases t <;> simp [Thunk.reads]
      · simp
    simp only [FReadsL, List.length_append]
    omega

theorem fSz_mono (R : Place → ARec) (ts : List Thunk) (FA : Nat → Bool) :
    ∀ {k l}, k ≤ l → FSz R ts FA k ≤ FSz R ts FA l
  | k, 0, h => by rw [Nat.le_zero.mp h]
  | k, l + 1, h => by
    rcases Nat.lt_or_ge k (l + 1) with hk | hk
    · have := fSz_mono R ts FA (k := k) (l := l) (by omega)
      simp only [FSz]
      omega
    · rw [show k = l + 1 by omega]

theorem fFound_succ {w : Late.World} {ts : List Thunk} {FA : Nat → Bool} {k : Nat} (o : Outcome) :
    FFound w ts FA (k + 1) o ↔ FFound w ts FA k o ∨
      (FA k = true ∧ ∃ t, ts[k]? = some t ∧ Late.ForceOut w t o) := by
  constructor
  · rintro ⟨j, t, hj, hf, ht, ho⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inl ⟨j, t, hj, hf, ht, ho⟩
    · exact Or.inr ⟨hf, t, ht, ho⟩
  · rintro (⟨j, t, hj, hf, ht, ho⟩ | ⟨hf, t, ht, ho⟩)
    · exact ⟨j, t, by omega, hf, ht, ho⟩
    · exact ⟨k, t, by omega, hf, ht, ho⟩

theorem fViol_succ {w : Late.World} {R : Place → ARec} {πs : List Place} {k : Nat} (o : Outcome) :
    FViol w R πs (k + 1) o ↔ FViol w R πs k o ∨
      (∃ ρ, πs[k]? = some ρ ∧ (R ρ).rep.mayViolation = true ∧ ViolOut w ρ o) := by
  constructor
  · rintro ⟨j, ρ, hj, hρ, hv, ho⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inl ⟨j, ρ, hj, hρ, hv, ho⟩
    · exact Or.inr ⟨ρ, hρ, hv, ho⟩
  · rintro (⟨j, ρ, hj, hρ, hv, ho⟩ | ⟨ρ, hρ, hv, ho⟩)
    · exact ⟨j, ρ, by omega, hρ, hv, ho⟩
    · exact ⟨k, ρ, by omega, hρ, hv, ho⟩

/-- The invariant of the read loop at `k`. -/
abbrev FReadInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : Late.World)
    (R : Place → ARec) (πs : List Place) (ts : List Thunk) (FA : Nat → Bool) (A : ARep)
    (rs : List Place) (T : Outcome → Prop) (k : Nat) (g : eval.query.astep.Gathered) : Prop :=
  ∃ C any', GatheredRep nodes heap g C (readsAdd rs (FReadsL πs ts FA k)) any' ∧
    Exact (Clo (Union T (Union (FFound w ts FA k) (FViol w R πs k)))) C ∧
    C.size ≤ A.size + FSz R ts FA k

open Lemma.eval.query.astep

/-- At one completed position, a hit adds the selected outcomes and any
    pending read. The predicate contributes its own violations afterwards. -/
theorem direct_find_position (heap : eval.heap.Heap) (ps : Slice eval.outcome.Place)
    (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    (found : Slice Candidate) (m : Usize) (g : Gathered) (k : Usize) (lt : k < m) :
    lists.find_results_loop.body directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      heap ps reps m forced found g () k = (do
    let p ← Slice.index_usize ps k
    let g1 ← Lemma.Link.QueryLists.directRead g p
    let b ← eval.query.decide.found_at heap reps forced m k
    let g2 ←
      if b then do
        let o ← Slice.index_usize found k
        match o with
        | none => fail Error.panic
        | some (r,e) =>
          let g3 ← Lemma.Link.QueryLists.directJoinRep g1 r
          match e with
          | none => ok g3
          | some e1 => Lemma.Link.QueryLists.directRead g3 e1
      else ok g1
    let r ← Slice.index_usize reps k
    let b1 ← eval.query.decide.may_violation r
    let g3 ←
      if b1 then do
        let r1 ← directViolation r
        Lemma.Link.QueryLists.directJoinRep g2 r1
      else ok g2
    let k1 ← k + 1#usize
    ok (cont (g3,(),k1))) := by
  unfold lists.find_results_loop.body
  simp only [not_le.mpr lt,↓reduceIte,direct_read,direct_join,direct_violation,directViolation,blankViolation,Std.bind_assoc,uncurry,
    bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  repeat' first | (congr 1; funext x) | (split <;>
    simp_all only [Std.bind_assoc,bind_ok,Std.bind_fail])

/-- **One round of the read loop**: from the invariant at `k < m`, the invariant at `k + 1`. -/
theorem find_read_round {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {ps : alloc.vec.Vec eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs)
    {reps : alloc.vec.Vec eval.query.table.Rep} {As : List ARep}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val As)
    {forced : alloc.vec.Vec Bool} (hfl : forced.val.length = As.length)
    {R : Place → ARec} {ts : List Thunk}
    {found : alloc.vec.Vec (Option (eval.query.table.Rep × Option eval.outcome.Place))}
    (hdr : ∀ (j : Nat) a t o, As[j]? = some a → ts[j]? = some t → found.val[j]? = some o →
      FoundRel nodes heap R a t o)
    (hdl : found.val.length = As.length)
    (hAs : ∀ (j : Nat) ρ, j < As.length → πs[j]? = some ρ → As[j]? = some (R ρ).rep)
    (hAp : As.length ≤ πs.length)
    (hfz : ∀ (j : Nat), foundAt As forced.val j = true → ∃ a t, As[j]? = some a ∧
      ts[j]? = some t ∧ a.mayBool true = true ∧ forcesB R t = true)
    (hEc : ∀ (j : Nat) ρ, j < As.length → πs[j]? = some ρ → Late.ARec.Rep w ρ (R ρ))
    (hEf : ∀ (j : Nat) e Ψ, foundAt As forced.val j = true → ts[j]? = some (.pending e Ψ) →
      Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩))
    {A : ARep} {rs : List Place} {T : Outcome → Prop} {m k : Usize} (hkm : k.val < m.val)
    (hm : m.val ≤ As.length) (count : m.val = findReads As forced.val)
    {K : Nat} (hfK : ∀ (j : Nat) t, foundAt As forced.val j = true → ts[j]? = some t → fSize R t ≤ K)
    (hroomC : 3 * heap.cells.val.length + K + 2 ≤ Usize.max)
    (hroomR : rs.length + 2 * m.val + 2 ≤ Usize.max)
    {g : eval.query.astep.Gathered}
    (hI : FReadInv nodes heap w R πs ts (foundAt As forced.val) A rs T k.val g) :
    lists.find_results_loop.body directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      heap ps.deref reps.deref m forced.deref found.deref g () k ⦃ r =>
      ∃ g' k', r = cont (g', (), k') ∧ k'.val = k.val + 1 ∧
        FReadInv nodes heap w R πs ts (foundAt As forced.val) A rs T k'.val g' ⦄ := by
  obtain ⟨C, any0, hgC, hC, hCs⟩ := hI
  set FA := foundAt As forced.val with hFA
  have hkA : k.val < As.length := by omega
  obtain ⟨π, hπ⟩ : ∃ π, πs[k.val]? = some π := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨p, hpp, hpr⟩ := Lemma.Link.forall₂_getElem?' hp hπ
  have hAk : As[k.val]? = some (R π).rep := hAs k.val π hkA hπ
  obtain ⟨r, hrk, hra⟩ := Lemma.Link.forall₂_getElem?' hr hAk
  have hEπ := hEc k.val π hkA hπ
  have hlR := length_readsAdd rs (FReadsL πs ts FA k.val)
  have hlF := fReadsL_length πs ts FA k.val
  have hCc := Lemma.Link.WorldEnsure.repRep_size hgC.1
  rw [direct_find_position _ _ _ _ _ _ _ _ (by scalar_tac),
    typ_slice_index ps.deref k p (by rw [deref_val]; exact hpp),bind_ok]
  obtain ⟨g1, hg1, hg1r, hg1e⟩ := spec_imp_exists (gathered_read_spec hn hw hgC hpr (by omega))
  rw [hg1, bind_ok]
  obtain ⟨b, hb, hbv⟩ := spec_imp_exists (found_at_spec (nodes := nodes) (heap := heap) (ar := As)
    (alloc.vec.Vec.deref reps) (alloc.vec.Vec.deref forced)
    (by rw [Lemma.Proofs.deref_val]; exact hr) (by rw [Lemma.Proofs.deref_val]; exact hfl) m k
    (by rw [Lemma.Proofs.deref_val]; exact count))
  rw [hb, bind_ok]
  have hbv' : b = FA k.val := by rw [hbv, Lemma.Proofs.deref_val]
  -- the reads after the condition
  classical
  set rs1 := (if π ∈ readsAdd rs (FReadsL πs ts FA k.val) then readsAdd rs (FReadsL πs ts FA k.val)
    else readsAdd rs (FReadsL πs ts FA k.val) ++ [π]) with hrs1
  have hrs1' : rs1 = readsAdd rs (FReadsL πs ts FA k.val ++ [π]) := by
    rw [hrs1, readsAdd_append]
  have hlrs1 : rs1.length ≤ rs.length + 2 * k.val + 1 := by
    rw [hrs1']
    have := length_readsAdd rs (FReadsL πs ts FA k.val ++ [π])
    simp only [List.length_append, List.length_singleton] at this
    omega
  -- the found part
  refine spec_bind (Pₘ := fun g2 => ∃ C2 any2, GatheredRep nodes heap g2 C2
      (readsAdd rs (FReadsL πs ts FA k.val ++ (πs[k.val]?.toList ++
        (if FA k.val then (ts[k.val]?.map Thunk.reads).getD [] else [])))) any2 ∧
      Exact (Clo (Union T (Union (FFound w ts FA (k.val + 1)) (FViol w R πs k.val)))) C2 ∧
      C2.size ≤ A.size + FSz R ts FA (k.val + 1)) ?_ ?_
  · cases hbt : b with
    | false =>
      have hFk0 : FA k.val = false := by rw [← hbv', hbt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (spec_ok _).mpr ⟨C, any0, ?_, ?_, ?_⟩
      · rw [hFk0, hπ]
        simpa [← hrs1'] using hg1r
      · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC
        simp only [RecordJoin.Union, fFound_succ, hFk0, Bool.false_eq_true, false_and, or_false]
      · simp only [FSz, hFk0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hCs
    | true =>
      have hFk1 : FA k.val = true := by rw [← hbv', hbt]
      obtain ⟨a, t, ha, ht, hab, hft⟩ := hfz k.val hFk1
      obtain ⟨o, ho⟩ : ∃ o, found.val[k.val]? = some o :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hfr := hdr k.val a t o ha ht ho
      simp only [↓reduceIte]
      rw [typ_slice_index found.deref k o (by rw [deref_val]; exact ho), bind_ok]
      have hfS : ((ts[k.val]?).map (fSize R)).getD 0 = fSize R t := by rw [ht]; rfl
      have hFS : FSz R ts FA (k.val + 1) = FSz R ts FA k.val + fSize R t := by
        simp only [FSz, hFk1, ↓reduceIte, hfS]
      cases t with
      | ready u =>
        obtain ⟨r2, rfl, hr2⟩ := (hfr.2 hab).1 u rfl
        obtain ⟨g3, hg3, C3, hg3r, hC3, hC3s⟩ := spec_imp_exists (gathered_join_rep_spec hw hg1r
          hr2 (by have := hfK k.val _ hFk1 ht; simp only [fSize] at this; omega) hC
          (exact_clo (aRep_ofOutcome_exact (.val u))))
        simp only [hg3, bind_ok]
        refine (spec_ok _).mpr ⟨C3, true, ?_, ?_, ?_⟩
        · rw [hFk1, hπ, ht]
          simpa [Thunk.reads, ← hrs1'] using hg3r
        · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC3
          simp only [RecordJoin.Union, fFound_succ, hFk1, true_and, ht, Option.some.injEq,
            exists_eq_left', forceOut_ready_iff]
          tauto
        · simp only [fSize] at hFS
          omega
      | pending e Ψ =>
        have hEe := hEf k.val e Ψ hFk1 ht
        have hne : o ≠ none := by
          intro h
          have := ((hfr.2 hab).2 e Ψ rfl).1.mp h
          simp only [forcesB_pending, Bool.not_eq_true'] at hft
          rw [hft] at this
          cases this
        obtain ⟨⟨r2, q⟩, rfl⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨hr2, p2, rfl, hp2⟩ := ((hfr.2 hab).2 e Ψ rfl).2 r2 q rfl
        obtain ⟨g3, hg3, C3, hg3r, hC3, hC3s⟩ := spec_imp_exists (gathered_join_rep_spec hw hg1r
          hr2 (by have := hfK k.val _ hFk1 ht; simp only [fSize] at this; omega) hC
          (exact_clo (rep_exact hEe)))
        simp only [hg3, bind_ok]
        obtain ⟨g4, hg4, hg4r, -⟩ := spec_imp_exists (gathered_read_spec hn hw hg3r hp2
          (by omega))
        rw [hg4]
        refine (spec_ok _).mpr ⟨C3, true, ?_, ?_, ?_⟩
        · rw [hFk1, hπ, ht]
          have e1 : FReadsL πs ts FA k.val ++ ([π] ++ (Thunk.pending e Ψ).reads) =
              (FReadsL πs ts FA k.val ++ [π]) ++ [⟨Ψ, e⟩] := by simp [Thunk.reads]
          simp only [Option.toList_some, Option.map_some, Option.getD_some, ↓reduceIte]
          rw [e1, readsAdd_append, ← hrs1']
          exact hg4r
        · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC3
          simp only [RecordJoin.Union, fFound_succ, hFk1, true_and, ht, Option.some.injEq,
            exists_eq_left', forceOut_pending_iff]
          tauto
        · simp only [fSize] at hFS
          omega
  · -- the violation part
    rintro g2 ⟨C2, any2, hg2r, hC2, hC2s⟩
    rw [typ_slice_index reps.deref k r (by rw [deref_val]; exact hrk), bind_ok]
    obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists (may_violation_spec hra)
    rw [hb1, bind_ok]
    obtain ⟨k1, hk1, hk1v⟩ := Cursor.usize_succ (k := k) (by scalar_tac)
    have hreads : readsAdd rs (FReadsL πs ts FA k.val ++ (πs[k.val]?.toList ++
        (if FA k.val then (ts[k.val]?.map Thunk.reads).getD [] else []))) =
        readsAdd rs (FReadsL πs ts FA k1.val) := by
      rw [hk1v]; rfl
    cases hb1t : b1 with
    | false =>
      have hmv : (R π).rep.mayViolation = false := by rw [← hb1v, hb1t]
      simp only [Bool.false_eq_true, ↓reduceIte, hk1, bind_ok]
      refine (spec_ok _).mpr ⟨g2, k1, rfl, hk1v, C2, any2, by rw [← hreads]; exact hg2r, ?_,
        by rw [hk1v]; exact hC2s⟩
      rw [hk1v]
      refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC2
      simp only [RecordJoin.Union, fViol_succ, hπ, Option.some.injEq, exists_eq_left', hmv,
        Bool.false_eq_true, false_and, or_false]
    | true =>
      have hmv : (R π).rep.mayViolation = true := by rw [← hb1v, hb1t]
      simp only [↓reduceIte]
      obtain ⟨r1, hr1, hr1v⟩ := spec_imp_exists (violation_rep_spec hra)
      rw [hr1, bind_ok]
      obtain ⟨g3, hg3, C3, hg3r, hC3, hC3s⟩ := spec_imp_exists (gathered_join_rep_spec hw hg2r
        hr1v (by have := Lemma.Link.WorldEnsure.repRep_size hg2r.1; rw [violationRep_size]; omega) hC2
        (violationRep_exact hEπ hmv))
      rw [hg3, bind_ok, hk1, bind_ok]
      refine (spec_ok _).mpr ⟨g3, k1, rfl, hk1v, C3, true, by rw [← hreads]; exact hg3r, ?_, ?_⟩
      · rw [hk1v]
        refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC3
        simp only [RecordJoin.Union, fViol_succ, hπ, Option.some.injEq, exists_eq_left', hmv, true_and]
        tauto
      · rw [violationRep_size] at hC3s
        rw [hk1v]
        omega

/-- **The read loop of `find`** (lines 447 to 464), from `0` to `m`. -/
theorem find_loop2_spec {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {ps : alloc.vec.Vec eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs)
    {reps : alloc.vec.Vec eval.query.table.Rep} {As : List ARep}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val As)
    {forced : alloc.vec.Vec Bool} (hfl : forced.val.length = As.length)
    {R : Place → ARec} {ts : List Thunk}
    {found : alloc.vec.Vec (Option (eval.query.table.Rep × Option eval.outcome.Place))}
    (hdr : ∀ (j : Nat) a t o, As[j]? = some a → ts[j]? = some t → found.val[j]? = some o →
      FoundRel nodes heap R a t o)
    (hdl : found.val.length = As.length)
    (hAs : ∀ (j : Nat) ρ, j < As.length → πs[j]? = some ρ → As[j]? = some (R ρ).rep)
    (hAp : As.length ≤ πs.length)
    (hfz : ∀ (j : Nat), foundAt As forced.val j = true → ∃ a t, As[j]? = some a ∧
      ts[j]? = some t ∧ a.mayBool true = true ∧ forcesB R t = true)
    (hEc : ∀ (j : Nat) ρ, j < As.length → πs[j]? = some ρ → Late.ARec.Rep w ρ (R ρ))
    (hEf : ∀ (j : Nat) e Ψ, foundAt As forced.val j = true → ts[j]? = some (.pending e Ψ) →
      Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩))
    {A : ARep} {rs : List Place} {any : Bool} {T : Outcome → Prop} {m : Usize}
    (hm : m.val ≤ As.length) (count : m.val = findReads As forced.val)
    {K : Nat} (hfK : ∀ (j : Nat) t, foundAt As forced.val j = true → ts[j]? = some t → fSize R t ≤ K)
    (hroomC : 3 * heap.cells.val.length + K + 2 ≤ Usize.max)
    (hroomR : rs.length + 2 * m.val + 2 ≤ Usize.max)
    {g : eval.query.astep.Gathered} (hg : GatheredRep nodes heap g A rs any)
    (hA : Exact (Clo T) A) :
    lists.find_results directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      heap ps.deref reps.deref (forced.deref,found.deref) m g () ⦃ result =>
      result.1 = .Ok () ∧
      FReadInv nodes heap w R πs ts (foundAt As forced.val) A rs T m.val result.2.1 ⦄ := by
  unfold lists.find_results lists.find_results_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.astep.Gathered × Unit × Usize => m.val - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ m.val ∧
      FReadInv nodes heap w R πs ts (foundAt As forced.val) A rs T x.2.2.val x.1)
  · rintro ⟨g1, ⟨⟩, k⟩ ⟨hk, hI⟩
    dsimp only at hk hI ⊢
    by_cases hkm : k.val < m.val
    · apply spec_mono (find_read_round hn hw hp hr hfl hdr hdl hAs hAp hfz hEc hEf hkm hm count
        hfK hroomC hroomR hI)
      rintro r ⟨g', k', rfl, hk', hI'⟩
      refine ⟨⟨?_, hI'⟩, ?_⟩ <;> simp only <;> omega
    · unfold lists.find_results_loop.body
      have hlt : k ≥ m := by scalar_tac
      simp only [hlt, ↓reduceIte]
      refine (spec_ok _).mpr ?_
      have hke : k.val = m.val := by omega
      rw [hke] at hI
      exact ⟨rfl,hI⟩
  · refine ⟨by simp, A, any, by simpa [FReadsL, readsAdd] using hg, ?_, by simp [FSz]⟩
    refine exact_congr (fun o => clo_congr (fun o => ?_) o) hA
    simp [RecordJoin.Union, FFound, FViol]

end Lemma.Link.QueryLists
