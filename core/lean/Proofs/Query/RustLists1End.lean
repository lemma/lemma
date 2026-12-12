module

public import Proofs.Query.RustLists1FindAll

/-! Part C7b of goal 5 (proof plan 2.5), run 3, item 2: the loop of `end` of `astep/lists.rs`
(lines 512 to 529): over each list of the list place, its first or last element (`endT`) forced on
its own (`AStep.head`, `AStep.tail`).

- `lists_of_spec`: the lists of a rep that is `Plain`, none otherwise.
- `endForce_spec`: one element forced (`forced_of`), joined, the list place and the element's place
  read.
- `end_loop_spec`: the loop: the first element whose place is not given is the error; otherwise the
  rep is exact for the closure of what it had joined with `EHead` (what forcing an end element may
  give), the reads are `EReadsL` added. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- The lists of a rep: those of its parts when it is `Plain`, none otherwise (`lists_of`). -/
def repLists : ARep → List Value
  | .plain _ p => p.lists
  | _ => []

/-- **`lists_of`**: the lists of a `Plain` rep, none otherwise. -/
theorem lists_of_spec {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    eval.query.astep.lists.lists_of r ⦃ v =>
      List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap i.val x) v.val (repLists A) ⦄ := by
  unfold eval.query.astep.lists.lists_of
  cases r with
  | Top p =>
    cases A with
    | top q => simp [repLists]
    | single _ => exact h.elim
    | plain _ _ => exact h.elim
  | Single v =>
    cases A with
    | top q => exact h.elim
    | single _ => simp [repLists]
    | plain _ _ => exact h.elim
  | Plain f p =>
    cases A with
    | top q => exact h.elim
    | single _ => exact h.elim
    | plain g q =>
      obtain ⟨-, ⟨ls, ⟨hls, -⟩, hl⟩, -⟩ := h
      refine spec_mono (alloc.slice.Slice.to_vec_spec _ _ (fun x _ => rfl)) ?_
      intro v hv
      simp only [repLists]
      have hv' : v.val = p.lists.items.val := by
        have h2 := congrArg Slice.val hv
        simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using h2.symm
      rw [hv']
      subst hls
      exact List.forall₂_map_left_iff.mp hl

/-! ## The end elements -/

/-- The first (`first`) or last element of a list value. -/
def endT (first : Bool) (v : Value) : Option Thunk :=
  v.asList?.bind fun ts => if first then ts.head? else ts.getLast?

/-- What forcing the end element of a list below `i` may give. -/
def EHead (w : World) (first : Bool) (vs : List Value) (i : Nat) (o : Outcome) : Prop :=
  ∃ j v t, j < i ∧ vs[j]? = some v ∧ endT first v = some t ∧ ForceOut w t o

/-- The place of the end element of the list `j` when that element is pending. -/
def EPend (first : Bool) (vs : List Value) (j : Nat) (ρ : Place) : Prop :=
  ∃ v e Ψ, vs[j]? = some v ∧ endT first v = some (.pending e Ψ) ∧ ρ = ⟨Ψ, e⟩

/-- The places read below `i`: the list place and the element's place, for each list whose end
element may be forced. -/
def EReadsL (ρl : Place) (R : Place → ARec) (first : Bool) (vs : List Value) : Nat → List Place
  | 0 => []
  | i + 1 => EReadsL ρl R first vs i ++
      (match (vs[i]?).bind (endT first) with
        | some t => if forcesB R t then ρl :: t.reads else []
        | none => [])

/-- The sizes of the reps joined below `i`. -/
noncomputable def ESz (R : Place → ARec) (first : Bool) (vs : List Value) : Nat → Nat
  | 0 => 0
  | i + 1 => ESz R first vs i + ((((vs[i]?).bind (endT first)).map (fSize R)).getD 0)

theorem eReadsL_length (ρl : Place) (R : Place → ARec) (first : Bool) (vs : List Value) :
    ∀ i, (EReadsL ρl R first vs i).length ≤ 2 * i
  | 0 => by simp [EReadsL]
  | i + 1 => by
    have ih := eReadsL_length ρl R first vs i
    have h : (match (vs[i]?).bind (endT first) with
        | some t => if forcesB R t then ρl :: t.reads else []
        | none => ([] : List Place)).length ≤ 2 := by
      split
      · rename_i t _
        split
        · cases t <;> simp [Thunk.reads]
        · simp
      · simp
    simp only [EReadsL, List.length_append]
    omega

theorem eSz_mono (R : Place → ARec) (first : Bool) (vs : List Value) :
    ∀ {k l}, k ≤ l → ESz R first vs k ≤ ESz R first vs l
  | k, 0, h => by rw [Nat.le_zero.mp h]
  | k, l + 1, h => by
    rcases Nat.lt_or_ge k (l + 1) with hk | hk
    · have := eSz_mono R first vs (k := k) (l := l) (by omega)
      simp only [ESz]
      omega
    · rw [show k = l + 1 by omega]

theorem eHead_succ {w : World} {first : Bool} {vs : List Value} {i : Nat} (o : Outcome) :
    EHead w first vs (i + 1) o ↔ EHead w first vs i o ∨
      ∃ t, (vs[i]?).bind (endT first) = some t ∧ ForceOut w t o := by
  unfold EHead
  constructor
  · rintro ⟨j, v, t, hj, hv, ht, ho⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · left; exact ⟨j, v, t, hj, hv, ht, ho⟩
    · right; exact ⟨t, by rw [hv]; exact ht, ho⟩
  · rintro (⟨j, v, t, hj, hv, ht, ho⟩ | ⟨t, ht, ho⟩)
    · exact ⟨j, v, t, by omega, hv, ht, ho⟩
    · obtain ⟨v, hv, ht'⟩ := Option.bind_eq_some_iff.mp ht
      exact ⟨i, v, t, by omega, hv, ht', ho⟩

/-! ## One element forced -/

theorem len_ifAdd (a : Place) (l : List Place) [Decidable (a ∈ l)] :
    (if a ∈ l then l else l ++ [a]).length ≤ l.length + 1 := by
  split <;> simp

/-- One end element forced and joined (the body of the loop after `element`). -/
def endForce (heap2 : eval.heap.Heap) (look : eval.query.astep.Look) (t1 : Usize)
    (g : eval.query.astep.Gathered) (need : Option eval.outcome.Place)
    (rho : eval.outcome.Place) :
    Result (eval.heap.Heap × eval.query.astep.Gathered × Option eval.outcome.Place) := do
  let (r1, heap3) ← eval.query.astep.lists.forced_of heap2 look t1
  match r1 with
  | core.result.Result.Ok o =>
    let (h, g2) ←
      match o with
      | none => ok (heap3, g)
      | some p1 =>
        do
        let (r2, e) := p1
        let g3 ← eval.query.astep.Gathered.join_rep g r2
        let g4 ← eval.query.astep.Gathered.read g3 rho
        let g5 ←
          match e with
          | none => ok g4
          | some e1 => eval.query.astep.Gathered.read g4 e1
        ok (heap3, g5)
    ok (h, g2, need)
  | core.result.Result.Err q => ok (heap3, g, some q)

/-- **One end element forced**: the heap unchanged; `Err` only at a pending element whose place is
not given, with nothing joined; otherwise what forcing it may give joined (exact by the record of
its place), and the list place and its place read when it may be forced. -/
theorem endForce_spec {w : World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {t1 : Usize} {t : Thunk} (ht : ThunkRep nodes heap t1.val t)
    {rho : eval.outcome.Place} {ρl : Place} (hrho : PlaceRep nodes heap rho ρl)
    {g : eval.query.astep.Gathered} {C : ARep} {rs : List Place} {any : Bool}
    {S : Outcome → Prop} (hg : GatheredRep nodes heap g C rs any) (hC : Exact (Clo S) C)
    (hroomA : 6 * heap.cells.val.length + 2 ≤ Usize.max) (hroomR : rs.length + 4 ≤ Usize.max) :
    endForce heap look t1 g none rho ⦃ r => r.1 = heap ∧
      (∀ q, r.2.2 = some q → r.2.1 = g ∧ ∃ e Ψ, t = .pending e Ψ ∧ (⟨Ψ, e⟩ : Place) ∉ gv ∧
        PlaceRep nodes heap q ⟨Ψ, e⟩) ∧
      (r.2.2 = none → (∀ e Ψ, t = .pending e Ψ → (⟨Ψ, e⟩ : Place) ∈ gv) ∧
        ∃ C' any', GatheredRep nodes heap r.2.1 C'
            (readsAdd rs (if forcesB R t then ρl :: t.reads else [])) any' ∧
          Exact (Clo (Union S (ForceOut w t))) C' ∧ C'.size ≤ C.size + fSize R t) ⦄ := by
  classical
  unfold endForce
  cases t with
  | ready u =>
    obtain ⟨⟨r1, h1⟩, hf, rfl, a, rfl, ha⟩ := spec_imp_exists (forced_of_ready hw (look := look) ht)
    rw [hf, bind_ok]
    simp only [Std.uncurry_apply_pair]
    obtain ⟨g3, hg3, C3, hg3r, hC3, hC3s⟩ := spec_imp_exists (gathered_join_rep_spec hw hg ha
      (by have := repRep_size_le_cells hg.1; have := repRep_size_le_cells ha; omega) hC
      (exact_clo (aRep_ofOutcome_exact (.val u))))
    simp only [hg3, bind_ok]
    obtain ⟨g4, hg4, hg4r, -⟩ := spec_imp_exists (gathered_read_spec hn hw hg3r hrho (by omega))
    simp only [hg4, bind_ok]
    refine (spec_ok _).mpr ⟨rfl, fun q hq => (by cases hq), fun _ => ⟨fun e Ψ h => (by cases h),
      C3, true, ?_, ?_, by simpa [fSize] using hC3s⟩⟩
    · simpa [forcesB, Thunk.reads, readsAdd] using hg4r
    · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC3
      simp only [RecordJoin.Union, forceOut_ready_iff]
  | pending e Ψ =>
    obtain ⟨⟨r1, h1⟩, hf, hpost⟩ :=
      spec_imp_exists (forced_of_pending hn hw (look := look) hrr hsz ht)
    obtain ⟨rfl, herr, hok⟩ := hpost
    rw [hf, bind_ok]
    simp only [Std.uncurry_apply_pair]
    cases r1 with
    | Err q =>
      obtain ⟨hq, hqg⟩ := herr q rfl
      refine (spec_ok _).mpr ⟨rfl, fun q' hq' => ?_, fun h => (by cases h)⟩
      cases hq'
      exact ⟨rfl, e, Ψ, rfl, hqg, hq⟩
    | Ok y =>
      obtain ⟨hg', hnone, hsome⟩ := hok y rfl
      have hEe := hEx _ hg'
      cases y with
      | none =>
        have hemp : (R ⟨Ψ, e⟩).rep.isEmptyB = true := hnone.mp rfl
        have hno : ¬ ∃ o, MayOut w ⟨Ψ, e⟩ o := (Decide.rep_isEmpty hEe).mp hemp
        simp only [bind_ok, Std.uncurry_apply_pair]
        refine (spec_ok _).mpr ⟨rfl, fun q hq => (by cases hq), fun _ => ⟨fun _ _ h => ?_, C, any,
          ?_, ?_, by omega⟩⟩
        · cases h; exact hg'
        · simp only [forcesB_pending, hemp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simpa [readsAdd] using hg
        · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC
          simp only [RecordJoin.Union, forceOut_pending_iff]
          exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => absurd ⟨o, h'⟩ hno)⟩
      | some p1 =>
        obtain ⟨r2, q'⟩ := p1
        obtain ⟨hr2, p, rfl, hp⟩ := hsome r2 q' rfl
        have hne : (R ⟨Ψ, e⟩).rep.isEmptyB = false := by
          cases h : (R ⟨Ψ, e⟩).rep.isEmptyB
          · rfl
          · have := hnone.mpr h; cases this
        simp only [Std.uncurry_apply_pair]
        obtain ⟨g3, hg3, C3, hg3r, hC3, hC3s⟩ := spec_imp_exists (gathered_join_rep_spec hw hg hr2
          (by have := repRep_size_le_cells hg.1; have := repRep_size_le_cells hr2; omega) hC
          (exact_clo (rep_exact hEe)))
        simp only [hg3, bind_ok]
        obtain ⟨g4, hg4, hg4r, -⟩ := spec_imp_exists (gathered_read_spec hn hw hg3r hrho
          (by omega))
        simp only [hg4, bind_ok]
        obtain ⟨g5, hg5, hg5r, -⟩ := spec_imp_exists (gathered_read_spec hn hw hg4r hp
          (by have := len_ifAdd ρl rs; omega))
        simp only [hg5, bind_ok, Std.uncurry_apply_pair]
        refine (spec_ok _).mpr ⟨rfl, fun q hq => (by cases hq), fun _ => ⟨fun _ _ h => ?_, C3, true,
          ?_, ?_, by simpa [fSize] using hC3s⟩⟩
        · cases h; exact hg'
        · simp only [forcesB_pending, hne, Bool.not_false, ↓reduceIte, Thunk.reads]
          exact hg5r
        · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC3
          simp only [RecordJoin.Union, forceOut_pending_iff]

/-! ## The loop -/

theorem endT_of_pos {first : Bool} {v : Value} {ts : List Thunk} (hv : v.asList? = some ts)
    (h : 0 < ts.length) :
    endT first v = some (if first then ts[0] else ts[ts.length - 1]) := by
  simp only [endT, hv, Option.bind_some]
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte, List.getLast?_eq_getElem?]
    exact List.getElem?_eq_getElem (by omega)
  · simp only [↓reduceIte, List.head?_eq_getElem?]
    exact List.getElem?_eq_getElem h

theorem endT_of_empty {first : Bool} {v : Value} (hv : v.asList? = some []) :
    endT first v = none := by
  cases first <;> simp [endT, hv]

/-- The invariant of the loop of `end` at the list `k`. -/
abbrev EndInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : World)
    (gv : List Place) (R : Place → ARec) (ρl : Place) (first : Bool) (vs : List Value) (C : ARep)
    (rs : List Place) (S : Outcome → Prop) (k : Nat) (heap' : eval.heap.Heap)
    (g' : eval.query.astep.Gathered) (need : Option eval.outcome.Place) : Prop :=
  Grew nodes heap heap' (2 * k) ∧
  (∀ q, need = some q → ∃ j ρ, j < k ∧ EPend first vs j ρ ∧ ρ ∉ gv ∧ PlaceRep nodes heap' q ρ ∧
    ∀ j' ρ', j' < j → EPend first vs j' ρ' → ρ' ∈ gv) ∧
  (need = none → (∀ j ρ, j < k → EPend first vs j ρ → ρ ∈ gv) ∧
    ∃ C' any', GatheredRep nodes heap' g' C' (readsAdd rs (EReadsL ρl R first vs k)) any' ∧
      Exact (Clo (Union S (EHead w first vs k))) C' ∧ C'.size ≤ C.size + ESz R first vs k)

theorem ePend_lt {first : Bool} {vs : List Value} {j : Nat} {ρ : Place}
    (h : EPend first vs j ρ) : j < vs.length := by
  obtain ⟨v, e, Ψ, hv, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hv).1

/-- The step of the invariant over a list with no end element. -/
theorem endInv_skip {w : World} {gv : List Place} {R : Place → ARec} {ρl : Place} {first : Bool}
    {vs : List Value} {C : ARep} {rs : List Place} {S : Outcome → Prop} {k : Nat}
    {heap' : eval.heap.Heap} {g' : eval.query.astep.Gathered}
    (hI : EndInv nodes heap w gv R ρl first vs C rs S k heap' g' none)
    (hk : (vs[k]?).bind (endT first) = none) :
    EndInv nodes heap w gv R ρl first vs C rs S (k + 1) heap' g' none := by
  obtain ⟨hG, -, hI⟩ := hI
  obtain ⟨hgv, C', any', hg, hC, hCs⟩ := hI rfl
  refine ⟨hG.mono (by omega), fun q hq => (by cases hq), fun _ => ⟨?_, C', any', ?_, ?_, ?_⟩⟩
  · intro j ρ hj hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hgv j ρ hj hp
    · obtain ⟨v, e, Ψ, hv, ht, -⟩ := hp
      rw [hv] at hk
      simp only [Option.bind_some] at hk
      rw [hk] at ht
      cases ht
  · simpa only [EReadsL, hk, List.append_nil] using hg
  · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC
    simp only [RecordJoin.Union, eHead_succ, hk, reduceCtorEq, false_and, exists_false, or_false]
  · simpa only [ESz, hk, Option.map_none, Option.getD_none, Nat.add_zero] using hCs

/-- **One end element of the loop**: from the invariant at `k`, with the thunk of the end element
of the list `k`, `endForce` gives the invariant at `k + 1`. -/
theorem end_round {w : World} (hn : WfExprs nodes)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {rho : eval.outcome.Place} {ρl : Place} (hrho : PlaceRep nodes heap rho ρl)
    {first : Bool} {vs : List Value} {C : ARep} {rs : List Place} {S : Outcome → Prop} {k : Nat}
    (hkl : k < vs.length)
    (hroomA : 6 * (heap.cells.val.length + 2 * vs.length) + 2 ≤ Usize.max)
    (hroomR : rs.length + 2 * vs.length + 4 ≤ Usize.max)
    {heap1 heap2 : eval.heap.Heap} {g1 : eval.query.astep.Gathered}
    (hI : EndInv nodes heap w gv R ρl first vs C rs S k heap1 g1 none)
    (hG2 : Grew nodes heap1 heap2 2) {t1 : Usize} {t : Thunk}
    (ht : ThunkRep nodes heap2 t1.val t) (hk : (vs[k]?).bind (endT first) = some t) :
    endForce heap2 look t1 g1 none rho ⦃ r =>
      EndInv nodes heap w gv R ρl first vs C rs S (k + 1) r.1 r.2.1 r.2.2 ⦄ := by
  obtain ⟨hG, -, hI⟩ := hI
  obtain ⟨hgv, C', any', hg, hC, hCs⟩ := hI rfl
  have hG02 : Grew nodes heap heap2 (2 * (k + 1)) := (hG.trans hG2).mono (by omega)
  have hx2 := hG02.1
  have hSz : ESz R first vs (k + 1) = ESz R first vs k + fSize R t := by
    simp only [ESz, hk, Option.map_some, Option.getD_some]
  have hSzm := eSz_mono R first vs (k := k + 1) (l := vs.length) (by omega)
  have hRl := eReadsL_length ρl R first vs k
  have hRa := length_readsAdd rs (EReadsL ρl R first vs k)
  refine spec_mono (endForce_spec (w := w) hn hG02.2.1 (readRepsRep_mono hx2 hrr) hEx hsz ht
    (placeRep_mono (nodesMono_refl _) hx2 hrho) (gatheredRep_mono hG2.1 hg) hC
    (by have := hG02.2.2.1; omega) (by omega)) ?_
  rintro ⟨h', g', need'⟩ ⟨rfl, herr, hok⟩
  dsimp only at herr hok ⊢
  refine ⟨hG02, fun q hq => ?_, fun hnone => ?_⟩
  · obtain ⟨-, e, Ψ, rfl, hng, hq'⟩ := herr q hq
    obtain ⟨v, hv, hte⟩ := Option.bind_eq_some_iff.mp hk
    exact ⟨k, ⟨Ψ, e⟩, by omega, ⟨v, e, Ψ, hv, hte, rfl⟩, hng, hq', fun j' ρ' hj' hp => hgv j' ρ' hj' hp⟩
  · obtain ⟨hpg, C2, any2, hg2, hC2, hC2s⟩ := hok hnone
    refine ⟨?_, C2, any2, ?_, ?_, by omega⟩
    · intro j ρ hj hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hgv j ρ hj hp
      · obtain ⟨v, e, Ψ, hv, hte, rfl⟩ := hp
        rw [hv] at hk
        simp only [Option.bind_some] at hk
        rw [hk] at hte
        cases hte
        exact hpg e Ψ rfl
    · simp only [EReadsL, hk]
      rw [readsAdd_append_list]
      exact hg2
    · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC2
      simp only [RecordJoin.Union, eHead_succ, hk, Option.some.injEq, exists_eq_left']
      tauto

/-- What the loop of `end` gives: the heap grew by at most two cells per list; an error is the
place of a pending end element that is not given, the first such; otherwise every such place is
given, the rep is exact for the closure of what it had joined with what forcing the end elements
may give, and the reads are `EReadsL` added. -/
abbrev EndLoopPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : World)
    (gv : List Place) (R : Place → ARec) (ρl : Place) (first : Bool) (vs : List Value) (C : ARep)
    (rs : List Place) (S : Outcome → Prop)
    (r : eval.heap.Heap × eval.query.astep.Gathered × Option eval.outcome.Place) : Prop :=
  Grew nodes heap r.1 (2 * vs.length) ∧
  (∀ q, r.2.2 = some q → ∃ j ρ, EPend first vs j ρ ∧ ρ ∉ gv ∧ PlaceRep nodes r.1 q ρ ∧
    ∀ j' ρ', j' < j → EPend first vs j' ρ' → ρ' ∈ gv) ∧
  (r.2.2 = none → (∀ j ρ, EPend first vs j ρ → ρ ∈ gv) ∧
    ∃ C' any', GatheredRep nodes r.1 r.2.1 C' (readsAdd rs (EReadsL ρl R first vs vs.length)) any' ∧
      Exact (Clo (Union S (EHead w first vs vs.length))) C' ∧
      C'.size ≤ C.size + ESz R first vs vs.length)

/-- **The loop of `end`** (lines 512 to 529). -/
theorem end_loop_spec {w : World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {p : ir.program.Program} {a : ir.annotations.Annotations} {tb : eval.context.Tables}
    {rq : eval.request.Request} {rr : eval.query.astep.ReadReps} {lim i1 l : Usize}
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap rr gv R) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {ρl : Place} (hrho : PlaceRep nodes heap { frame := i1, expr := l } ρl)
    (first : Bool) {lists : alloc.vec.Vec Usize} {vs : List Value}
    (hl : List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap i.val x) lists.val vs)
    (hlk : ∀ v ∈ vs, v.IsListLike)
    {g : eval.query.astep.Gathered} {C : ARep} {rs : List Place} {any : Bool}
    {S : Outcome → Prop} (hg : GatheredRep nodes heap g C rs any) (hC : Exact (Clo S) C)
    (hroomH : heap.cells.val.length + 2 * vs.length + 2 < Usize.max)
    (hroomA : 6 * (heap.cells.val.length + 2 * vs.length) + 2 ≤ Usize.max)
    (hroomR : rs.length + 2 * vs.length + 4 ≤ Usize.max) :
    eval.query.astep.lists.end_loop heap p a tb rq rr lim i1 l first lists g none 0#usize ⦃ r =>
      EndLoopPost nodes heap w gv R ρl first vs C rs S r ⦄ := by
  have hlen : lists.val.length = vs.length := hl.length_eq
  unfold eval.query.astep.lists.end_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.astep.Gathered ×
      Option eval.outcome.Place × Usize => vs.length - x.2.2.2.val)
    (inv := fun x => x.2.2.2.val ≤ vs.length ∧
      EndInv nodes heap w gv R ρl first vs C rs S x.2.2.2.val x.1 x.2.1 x.2.2.1)
  · rintro ⟨heap1, g1, need1, k⟩ ⟨hk, hI⟩
    dsimp only at hk hI ⊢
    unfold eval.query.astep.lists.end_loop.body
    cases need1 with
    | some q =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      refine (spec_ok _).mpr ⟨hI.1.mono (by omega), fun q' hq' => ?_, fun h => (by cases h)⟩
      obtain ⟨j, ρ, -, hp, hng, hq, hearlier⟩ := hI.2.1 q' hq'
      exact ⟨j, ρ, hp, hng, hq, hearlier⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hkl : k.val < vs.length
      · have hlt : k < alloc.vec.Vec.len lists := by
          have := alloc.vec.Vec.len_val lists
          scalar_tac
        simp only [hlt, ↓reduceIte]
        obtain ⟨v, hv⟩ : ∃ v, vs[k.val]? = some v := ⟨_, List.getElem?_eq_getElem hkl⟩
        obtain ⟨i4, hi4, hi4v⟩ := Lists.forall₂_getElem?_right hl hv
        rw [vec_index_ok _ _ _ hi4, bind_ok]
        obtain ⟨ts, hts⟩ := hlk v (List.mem_of_getElem? hv)
        have hG := hI.1
        have hv1 := heapExtends_value hG.1 hi4v
        obtain ⟨n, hnl, hnv⟩ := spec_imp_exists
          (length_spec (nodes := nodes) (heap := heap1) i4 hv1 hts)
        rw [hnl, bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := Cursor.usize_succ (k := k) (by scalar_tac)
        have hc1 := hG.2.2.1
        by_cases hpos : 0 < ts.length
        · have hgt : n > 0#usize := by
            show (0#usize).val < n.val
            rw [hnv]; exact hpos
          have hkt := endT_of_pos (first := first) hts hpos
          have hkb : (vs[k.val]?).bind (endT first) =
              some (if first then ts[0] else ts[ts.length - 1]) := by
            rw [hv]; exact hkt
          simp only [hgt, ↓reduceIte]
          cases first with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨⟨t1, heap2⟩, hel, hG2, ht1⟩ := spec_imp_exists
              (element_spec heap1 i4 0#usize v ts hG.2.1 (by omega) hv1 hts (by simpa using hpos))
            rw [hel, bind_ok]
            simp only [Std.uncurry_apply_pair]
            refine spec_bind (m := endForce heap2 ⟨⟨p, a, tb, rq⟩, rr, lim⟩ t1 g1 none
                { frame := i1, expr := l })
              (end_round (w := w) hn
                (look := ⟨⟨p, a, tb, rq⟩, rr, lim⟩) hrr hEx hsz hrho hkl hroomA hroomR hI hG2
                (t := ts[0]) (by simpa using ht1) (by simpa using hkb)) ?_
            rintro ⟨h', g', need'⟩ hI'
            simp only [hk1, bind_ok]
            refine (spec_ok _).mpr ⟨⟨by rw [hk1v]; omega, by rw [hk1v]; exact hI'⟩, by
              rw [hk1v]; omega⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨i5, hi5, hi5v⟩ := usize_sub_ok (x := n) (y := 1#usize) (by simp; omega)
            rw [hi5, bind_ok]
            have hi5' : i5.val = ts.length - 1 := by simp at hi5v; omega
            obtain ⟨⟨t1, heap2⟩, hel, hG2, ht1⟩ := spec_imp_exists
              (element_spec heap1 i4 i5 v ts hG.2.1 (by omega) hv1 hts (by omega))
            rw [hel, bind_ok]
            simp only [Std.uncurry_apply_pair]
            refine spec_bind (m := endForce heap2 ⟨⟨p, a, tb, rq⟩, rr, lim⟩ t1 g1 none
                { frame := i1, expr := l })
              (end_round (w := w) hn
                (look := ⟨⟨p, a, tb, rq⟩, rr, lim⟩) hrr hEx hsz hrho hkl hroomA hroomR hI hG2
                (t := ts[ts.length - 1]) (by simpa [hi5'] using ht1) (by simpa using hkb)) ?_
            rintro ⟨h', g', need'⟩ hI'
            simp only [hk1, bind_ok]
            refine (spec_ok _).mpr ⟨⟨by rw [hk1v]; omega, by rw [hk1v]; exact hI'⟩, by
              rw [hk1v]; omega⟩
        · have hts0 : ts = [] := List.length_eq_zero_iff.mp (by omega)
          subst hts0
          have hgt : ¬ n > 0#usize := by
            intro h
            have : (0#usize).val < n.val := h
            rw [hnv] at this
            simp at this
          have hkb : (vs[k.val]?).bind (endT first) = none := by
            rw [hv]; exact endT_of_empty hts
          simp only [hgt, ↓reduceIte, bind_ok, hk1]
          refine (spec_ok _).mpr ⟨⟨by rw [hk1v]; omega, by rw [hk1v]; exact endInv_skip hI hkb⟩,
            by rw [hk1v]; omega⟩
      · have hlt : ¬ k < alloc.vec.Vec.len lists := by
          have := alloc.vec.Vec.len_val lists
          scalar_tac
        simp only [hlt, ↓reduceIte]
        have hke : k.val = vs.length := by omega
        rw [hke] at hI
        refine (spec_ok _).mpr ⟨hI.1, fun q hq => (by cases hq), fun _ => ?_⟩
        obtain ⟨hgv, hrest⟩ := hI.2.2 rfl
        exact ⟨fun j ρ hp => hgv j ρ (ePend_lt hp) hp, hrest⟩
  · refine ⟨by simp, by simpa using Grew.refl hw, fun q hq => (by cases hq), fun _ => ⟨?_, C, any,
      by simpa [EReadsL, readsAdd] using hg, ?_, by simp [ESz]⟩⟩
    · intro j ρ hj
      simp at hj
    · refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC
      simp [RecordJoin.Union, EHead]

end Lemma.Link.QueryLists
