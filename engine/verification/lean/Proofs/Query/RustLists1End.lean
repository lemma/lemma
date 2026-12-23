module
public import Proofs.Query.DirectEnd
public import Proofs.Query.RepLists

public import Proofs.Query.RustLists1FindAll
public import Proofs.Query.RustLists1Ew

/-! The loop of `end` of `astep/lists.rs` (`ends_of`): over each list of the list place, its first
or last element (`endT`) forced on its own (`AStep.head`, `AStep.tail`).

- `lists_of_spec`: the lists of a rep that is `Plain`, none otherwise.
- `endForce_spec`: one element forced (`forced_of`), joined, the list place and the element's place
  read.
- `ends_of_spec`: the loop: the first element whose place is not given is the error; otherwise the
  rep is exact for the closure of what it had joined with `EHead` (what forcing an end element may
  give), the reads are `EReadsL` added. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

abbrev repLists := Lemma.Ir.Record.listsOf

/-! ## The end elements -/

/-- The first (`first`) or last element of a list value. -/
def endT (first : Bool) (v : Value) : Option Thunk :=
  v.asList?.bind fun ts => if first then ts.head? else ts.getLast?

/-- What forcing the end element of a list below `i` may give. -/
def EHead (w : Late.World) (first : Bool) (vs : List Value) (i : Nat) (o : Outcome) : Prop :=
  ∃ j v t, j < i ∧ vs[j]? = some v ∧ endT first v = some t ∧ Late.ForceOut w t o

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

theorem eHead_succ {w : Late.World} {first : Bool} {vs : List Value} {i : Nat} (o : Outcome) :
    EHead w first vs (i + 1) o ↔ EHead w first vs i o ∨
      ∃ t, (vs[i]?).bind (endT first) = some t ∧ Late.ForceOut w t o := by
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

/-- **One end element forced**: the heap unchanged; `Err` only at a pending element whose place is
not given; otherwise what forcing it may give joined (exact by the record of its place), and the
list place and its place read when it may be forced. -/
theorem endForce_spec {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R) (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    {t1 : Usize} {t : Thunk} (ht : ThunkRep nodes heap t1.val t)
    {rho : eval.outcome.Place} {ρl : Place} (hrho : PlaceRep nodes heap rho ρl)
    {g : eval.query.astep.Gathered} {C : ARep} {rs : List Place} {any : Bool}
    {S : Outcome → Prop} (hg : GatheredRep nodes heap g C rs any) (hC : Exact (Clo S) C)
    (hroomA : 6 * heap.cells.val.length + 2 ≤ Usize.max) (hroomR : rs.length + 4 ≤ Usize.max) :
    endForce heap look t1 g rho ⦃ r => r.2.1 = heap ∧
      (∀ h, r.1 = .Err h → ∃ q e Ψ, h = .Need q ∧ t = .pending e Ψ ∧ (⟨Ψ, e⟩ : Place) ∉ gv ∧
        PlaceRep nodes heap q ⟨Ψ, e⟩) ∧
      (∀ u, r.1 = .Ok u → (∀ e Ψ, t = .pending e Ψ → (⟨Ψ, e⟩ : Place) ∈ gv) ∧
        ∃ C' any', GatheredRep nodes heap r.2.2 C'
            (readsAdd rs (if forcesB R t then ρl :: t.reads else [])) any' ∧
          Exact (Clo (Union S (Late.ForceOut w t))) C') ⦄ := by
  classical
  have hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max := fun ρ h => by
    have := given_size hrr ρ h
    omega
  unfold endForce
  cases t with
  | ready u =>
    obtain ⟨⟨r1, h1⟩, hf, rfl, a, rfl, ha⟩ := spec_imp_exists (forced_of_ready hw (look := look) ht)
    rw [hf, bind_ok]
    simp only [Std.uncurry_apply_pair, QueryWorld.branch_ok', bind_ok]
    obtain ⟨g3, hg3, C3, hg3r, hC3, -⟩ := spec_imp_exists (gathered_join_rep_spec hw hg ha
      (by have := Lemma.Link.WorldEnsure.repRep_size hg.1; have := Lemma.Link.WorldEnsure.repRep_size ha; omega) hC
      (exact_clo (aRep_ofOutcome_exact (.val u))))
    simp only [hg3, bind_ok]
    obtain ⟨g4, hg4, hg4r, -⟩ := spec_imp_exists (gathered_read_spec hn hw hg3r hrho (by omega))
    simp only [hg4, bind_ok]
    refine (spec_ok _).mpr ⟨rfl, fun q hq => (by cases hq), fun _ _ => ⟨fun e Ψ h => (by cases h),
      C3, true, ?_, ?_⟩⟩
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
    | Err h =>
      obtain ⟨q, rfl, hq, hqg⟩ := herr h rfl
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err']
      refine (spec_ok _).mpr ⟨rfl, fun q' hq' => ?_, fun _ h => (by cases h)⟩
      cases hq'
      exact ⟨q, e, Ψ, rfl, rfl, hqg, hq⟩
    | Ok y =>
      obtain ⟨hg', hnone, hsome⟩ := hok y rfl
      have hEe := hEx _ hg'
      simp only [QueryWorld.branch_ok', bind_ok]
      cases y with
      | none =>
        have hemp : (R ⟨Ψ, e⟩).rep.isEmptyB = true := hnone.mp rfl
        have hno : ¬ ∃ o, Late.MayOut w ⟨Ψ, e⟩ o := (Decide.rep_isEmpty hEe).mp hemp
        refine (spec_ok _).mpr ⟨rfl, fun q hq => (by cases hq), fun _ _ => ⟨fun _ _ h => ?_, C, any,
          ?_, ?_⟩⟩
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
        obtain ⟨g3, hg3, C3, hg3r, hC3, -⟩ := spec_imp_exists (gathered_join_rep_spec hw hg hr2
          (by have := Lemma.Link.WorldEnsure.repRep_size hg.1; have := Lemma.Link.WorldEnsure.repRep_size hr2; omega) hC
          (exact_clo (rep_exact hEe)))
        simp only [hg3, bind_ok]
        obtain ⟨g4, hg4, hg4r, -⟩ := spec_imp_exists (gathered_read_spec hn hw hg3r hrho
          (by omega))
        simp only [hg4, bind_ok]
        obtain ⟨g5, hg5, hg5r, -⟩ := spec_imp_exists (gathered_read_spec hn hw hg4r hp
          (by have := len_ifAdd ρl rs; omega))
        simp only [hg5, bind_ok]
        refine (spec_ok _).mpr ⟨rfl, fun q hq => (by cases hq), fun _ _ => ⟨fun _ _ h => ?_, C3, true,
          ?_, ?_⟩⟩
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

/-- **The end element of one list**: `end_of` is the element, when there is one, forced. -/
theorem end_of_spec {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {«at» : eval.query.astep.lists.At} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap «at».look.reps gv R) (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    {ρl : Place} (hrho : PlaceRep nodes heap «at».rho ρl) (first : Bool) {i : Usize} {v : Value}
    (hi : ValueRep nodes heap i.val v) (hl : v.IsListLike)
    {g : eval.query.astep.Gathered} {C : ARep} {rs : List Place} {any : Bool}
    {S : Outcome → Prop} (hg : GatheredRep nodes heap g C rs any) (hC : Exact (Clo S) C)
    (hroomH : heap.cells.val.length ≤ heapRoom) (hroomR : rs.length ≤ heapRoom) :
    endRow heap «at» i first g ⦃ r => r.2.1.cells.val.length ≤ heap.cells.val.length + 2 ∧ Kept nodes heap r.2.1 ∧
      (∀ h, r.1 = .Err h → ∃ q e Ψ, h = .Need q ∧ endT first v = some (.pending e Ψ) ∧
        (⟨Ψ, e⟩ : Place) ∉ gv ∧ PlaceRep nodes r.2.1 q ⟨Ψ, e⟩) ∧
      (∀ u, r.1 = .Ok u → (∀ e Ψ, endT first v = some (.pending e Ψ) → (⟨Ψ, e⟩ : Place) ∈ gv) ∧
        ∃ C' any', GatheredRep nodes r.2.1 r.2.2 C'
            (readsAdd rs (match endT first v with
              | some t => if forcesB R t then ρl :: t.reads else []
              | none => [])) any' ∧
          Exact (Clo (Union S fun o => ∃ t, endT first v = some t ∧ Late.ForceOut w t o)) C') ⦄ := by
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  obtain ⟨ts, hts⟩ := hl
  unfold endRow
  obtain ⟨n, hnl, hnv⟩ := spec_imp_exists (length_spec (nodes := nodes) i hi hts)
  rw [hnl, bind_ok]
  by_cases h0 : n = 0#usize
  · have hts0 : ts = [] := List.length_eq_zero_iff.mp (by rw [← hnv, h0]; rfl)
    subst hts0
    have hnone := endT_of_empty (first := first) hts
    simp only [h0, ↓reduceIte, spec_ok]
    refine ⟨Nat.le_add_right _ _, Kept.refl hw hcs, fun h hh => (by cases hh), fun _ _ => ⟨fun e Ψ h => ?_, C, any, ?_, ?_⟩⟩
    · rw [hnone] at h; cases h
    · rw [hnone]; simpa [readsAdd] using hg
    · refine exact_congr (clo_congr fun o => ?_) hC
      simp [RecordJoin.Union, hnone]
  · have hpos : 0 < ts.length := by
      rw [← hnv]
      exact Nat.pos_of_ne_zero fun h => h0 (UScalar.eq_of_val_eq h)
    have hkt := endT_of_pos (first := first) hts hpos
    simp only [h0, ↓reduceIte]
    have fin : ∀ (t1 : Usize) (heap1 : eval.heap.Heap) (t : Thunk), Grew nodes heap heap1 2 →
        ThunkRep nodes heap1 t1.val t → endT first v = some t →
        endForce heap1 «at».look t1 g «at».rho ⦃ r => r.2.1.cells.val.length ≤ heap.cells.val.length + 2 ∧ Kept nodes heap r.2.1 ∧
          (∀ h, r.1 = .Err h → ∃ q e Ψ, h = .Need q ∧ endT first v = some (.pending e Ψ) ∧
            (⟨Ψ, e⟩ : Place) ∉ gv ∧ PlaceRep nodes r.2.1 q ⟨Ψ, e⟩) ∧
          (∀ u, r.1 = .Ok u → (∀ e Ψ, endT first v = some (.pending e Ψ) → (⟨Ψ, e⟩ : Place) ∈ gv) ∧
            ∃ C' any', GatheredRep nodes r.2.1 r.2.2 C'
                (readsAdd rs (match endT first v with
                  | some t => if forcesB R t then ρl :: t.reads else []
                  | none => [])) any' ∧
              Exact (Clo (Union S fun o => ∃ t, endT first v = some t ∧ Late.ForceOut w t o)) C') ⦄ := by
      intro t1 heap1 t hG ht1 hte
      have hlen := hG.2.2.1
      refine spec_mono (endForce_spec (w := w) hn hG.2.1 (readRepsRep_mono hG.1 hrr) hEx ht1
        (placeRep_mono (nodesMono_refl _) hG.1 hrho) (gatheredRep_mono hG.1 hg) hC
        (by omega) (by omega)) ?_
      rintro ⟨r, h', g'⟩ ⟨rfl, herr, hok⟩
      dsimp only at herr hok ⊢
      refine ⟨hlen, ⟨hG.1, hG.2.1, hG.2.2.2 hcs⟩, fun h hh => ?_, fun u hu => ?_⟩
      · obtain ⟨q, e, Ψ, rfl, rfl, h1, h2⟩ := herr h hh
        exact ⟨q, e, Ψ, rfl, hte, h1, h2⟩
      · obtain ⟨h1, C', any', h2, h3⟩ := hok u hu
        refine ⟨fun e Ψ h => h1 e Ψ (Option.some.inj (hte.symm.trans h)), C', any', ?_, ?_⟩
        · rw [hte]; exact h2
        · refine exact_congr (clo_congr fun o => ?_) h3
          simp [RecordJoin.Union, hte]
    cases first with
    | true =>
      simp only [↓reduceIte] at hkt ⊢
      obtain ⟨⟨t1, heap1⟩, hel, hG, ht1⟩ := spec_imp_exists
        (element_spec heap i 0#usize v ts hw (by omega) hi hts (by simpa using hpos))
      rw [hel, bind_ok]
      exact fin t1 heap1 ts[0] hG (by simpa using ht1) hkt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hkt ⊢
      obtain ⟨i5, hi5, hi5v⟩ := usize_sub_ok (x := n) (y := 1#usize) (by simp; omega)
      rw [hi5, bind_ok]
      have hi5' : i5.val = ts.length - 1 := by simp at hi5v; omega
      obtain ⟨⟨t1, heap1⟩, hel, hG, ht1⟩ := spec_imp_exists
        (element_spec heap i i5 v ts hw (by omega) hi hts (by omega))
      rw [hel, bind_ok]
      exact fin t1 heap1 (ts[ts.length - 1]) hG (by simpa [hi5'] using ht1) hkt

/-- The invariant of `ends_of` at the list `k`. -/
def EndInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : Late.World)
    (gv : List Place) (R : Place → ARec) (ρl : Place) (first : Bool) (vs : List Value)
    (rs : List Place) (S : Outcome → Prop) (k : Nat) (heap' : eval.heap.Heap)
    (g' : eval.query.astep.Gathered) : Prop :=
  Kept nodes heap heap' ∧ (∀ j ρ, j < k → EPend first vs j ρ → ρ ∈ gv) ∧
    ∃ C' any', GatheredRep nodes heap' g' C' (readsAdd rs (EReadsL ρl R first vs k)) any' ∧
      Exact (Clo (Union S (EHead w first vs k))) C'

/-- What `ends_of` gives: an error is a stop, or the place of a pending end element that is not
given; otherwise every such place is given, the rep is exact for the closure of what it had joined
with what forcing the end elements may give, and the reads are `EReadsL` added. -/
def EndsPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : Late.World)
    (gv : List Place) (R : Place → ARec) (ρl : Place) (first : Bool) (vs : List Value)
    (rs : List Place) (S : Outcome → Prop)
    (r : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap ×
      eval.query.astep.Gathered) : Prop :=
  Kept nodes heap r.2.1 ∧
  (∀ h, r.1 = .Err h → h = .Stop .Index ∨ ∃ q j ρ, h = .Need q ∧ EPend first vs j ρ ∧ ρ ∉ gv ∧
    PlaceRep nodes r.2.1 q ρ) ∧
  (∀ u, r.1 = .Ok u → EndInv nodes heap w gv R ρl first vs rs S vs.length r.2.1 r.2.2)

/-- **`ends_of`**: the end element of each list. -/
theorem ends_with_storage {M : Type} {rows : eval.cells.RowBuffer M}
    {ids : eval.table.IndexBuffer M} {slots : plan.typing.Slot M eval.outcome.Place}
    {active : M → Prop} {denied : eval.storage.Stop → Prop} {state : M} (start : active state)
    {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {«at» : eval.query.astep.lists.At} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap «at».look.reps gv R) (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    {ρl : Place} (hrho : PlaceRep nodes heap «at».rho ρl)
    (first : Bool) {lists : Slice Usize} {vs : List Value}
    (hl : List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap i.val x) lists.val vs)
    (hlk : ∀ v ∈ vs, v.IsListLike)
    {g : eval.query.astep.Gathered} {C : ARep} {rs : List Place} {any : Bool}
    {S : Outcome → Prop} (hg : GatheredRep nodes heap g C rs any) (hC : Exact (Clo S) C)
    (row : ∀ {h1 g1 t n i v C1 any1},
      active t → n < vs.length → Kept nodes heap h1 →
      h1.cells.val.length ≤ heap.cells.val.length + 2 * n →
      h1.cells.val.length ≤ heapRoom → (readsAdd rs (EReadsL ρl R first vs n)).length ≤ heapRoom →
      ValueRep nodes h1 (UScalar.val (i : Usize)) v → v.IsListLike →
      GatheredRep nodes h1 g1 C1 (readsAdd rs (EReadsL ρl R first vs n)) any1 →
      Exact (Clo (Union S (EHead w first vs n))) C1 →
      eval.query.astep.lists.end_of rows ids slots h1 «at» i first g1 t ⦃ r =>
        (active r.2.2.2 ∧ endRow h1 «at» i first g1 = ok (r.1,r.2.1,r.2.2.1)) ∨
        ∃ reason, r.1 = .Err (.Stop reason) ∧ denied reason ⦄) :
    eval.query.astep.lists.ends_of rows ids slots heap «at» lists first g state ⦃ r =>
      (active r.2.2.2 ∧ eval.query.astep.lists.ends_of Lemma.Link.Lists.directRows directIds
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) heap «at» lists first g () =
          ok (r.1,r.2.1,r.2.2.1,()) ∧ EndsPost nodes heap w gv R ρl first vs rs S (r.1,r.2.1,r.2.2.1)) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied reason ⦄ := by
  have hlen : lists.val.length = vs.length := hl.length_eq
  generalize entry : eval.query.astep.lists.ends_of Lemma.Link.Lists.directRows directIds
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) heap «at» lists first g () = direct
  unfold eval.query.astep.lists.ends_of at entry
  unfold eval.query.astep.lists.ends_of eval.query.astep.lists.ends_of_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.astep.Gathered × M × Usize =>
      vs.length - x.2.2.2.val)
    (inv := fun x => active x.2.2.1 ∧
      eval.query.astep.lists.ends_of_loop Lemma.Link.Lists.directRows directIds
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) x.1
        «at».ctx.program «at».ctx.annotations «at».ctx.tables «at».ctx.request
        «at».look.ctx.program «at».look.ctx.annotations «at».look.ctx.tables «at».look.ctx.request
        «at».look.reps «at».place «at».rho lists first x.2.1 () x.2.2.2 = direct ∧
      x.1.cells.val.length ≤ heap.cells.val.length + 2 * x.2.2.2.val ∧
      x.2.2.2.val ≤ vs.length ∧
      EndInv nodes heap w gv R ρl first vs rs S x.2.2.2.val x.1 x.2.1)
  · rintro ⟨heap1, g1, t, k⟩ ⟨ht,same, size, hk, hI⟩
    dsimp only at ht size hk hI ⊢
    unfold eval.query.astep.lists.ends_of_loop at same
    rw [loop.eq_1] at same
    dsimp only [uncurry,eval.query.astep.lists.ends_of_loop.body] at same
    unfold eval.query.astep.lists.ends_of_loop.body
    by_cases hkl : k.val < vs.length
    · have hlt : k < Slice.len lists := by
        have := Slice.len_val lists
        scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨hK, hgv, C', any', hg1, hC1⟩ := hI
      obtain ⟨r2, hr2, hr2v⟩ := spec_imp_exists
        (WorldEnsure.table_room_spec (alloc.vec.Vec.len heap1.cells))
      simp only [hlt,↓reduceIte,hr2,bind_ok] at same
      rw [hr2, bind_ok]
      cases r2 with
      | Err h =>
        simp only at hr2v
        subst hr2v
        simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
        simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err'] at same
        exact Or.inl ⟨ht,same.symm, hK, fun h hh => by cases hh; exact Or.inl rfl, fun u hu => by cases hu⟩
      | Ok _ =>
      simp only [QueryWorld.branch_ok', bind_ok]
      obtain ⟨r3, hr3, hr3v⟩ := spec_imp_exists
        (WorldEnsure.table_room_spec (alloc.vec.Vec.len g1.reads))
      simp only [QueryWorld.branch_ok',hr3,bind_ok] at same
      rw [hr3, bind_ok]
      cases r3 with
      | Err h =>
        simp only at hr3v
        subst hr3v
        simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
        simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err'] at same
        exact Or.inl ⟨ht,same.symm, hK, fun h hh => by cases hh; exact Or.inl rfl, fun u hu => by cases hu⟩
      | Ok _ =>
      simp only [QueryWorld.branch_ok', bind_ok]
      obtain ⟨v, hv⟩ : ∃ v, vs[k.val]? = some v := ⟨_, List.getElem?_eq_getElem hkl⟩
      obtain ⟨i4, hi4, hi4v⟩ := Lemma.Link.forall₂_getElem?' hl hv
      rw [Lemma.Link.typ_slice_index _ _ _ hi4, bind_ok]
      have hrl : (readsAdd rs (EReadsL ρl R first vs k.val)).length ≤ heapRoom := by
        rw [← hg1.2.1.1.length_eq]
        simpa using hr3v
      refine spec_bind (row ht hkl hK size (by simpa using hr2v) hrl (i := i4) (heapExtends_value hK.1 hi4v)
        (hlk v (List.mem_of_getElem? hv)) hg1 hC1) ?_
      rintro ⟨r4, heap2, g2, t2⟩ (⟨ht2,run⟩ | ⟨reason,eq,stop⟩)
      case inr =>
        dsimp only at eq
        subst r4
        simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
        exact .inr ⟨reason,rfl,stop⟩
      have spec := end_of_spec (w := w)
        («at» := ⟨«at».ctx, «at».look, «at».place, «at».rho⟩) hn hK.2.1 hK.2.2
        (readRepsRep_mono hK.1 hrr) hEx
        (placeRep_mono (nodesMono_refl _) hK.1 hrho) first (heapExtends_value hK.1 hi4v)
        (hlk v (List.mem_of_getElem? hv)) hg1 hC1 (by simpa using hr2v) hrl
      dsimp only at run ht2
      rw [run,spec_ok] at spec
      obtain ⟨growth, hK2, herr, hok⟩ := spec
      simp only [uncurry]
      dsimp only at growth hK2 herr hok
      have hK' := hK.trans hK2
      simp only [QueryWorld.branch_ok',bind_ok,Lemma.Link.typ_slice_index _ _ _ hi4] at same
      erw [direct_end_row,run,bind_ok] at same
      simp only [uncurry,bind_ok] at same
      cases r4 with
      | Err h =>
        simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
        simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err'] at same
        refine Or.inl ⟨ht2,same.symm,hK', fun h' hh => ?_, fun u hu => by cases hu⟩
        cases hh
        obtain ⟨q, e, Ψ, rfl, h1, h2, h3⟩ := herr h rfl
        exact Or.inr ⟨q, k.val, _, rfl, ⟨v, e, Ψ, hv, h1, rfl⟩, h2, h3⟩
      | Ok u =>
        obtain ⟨h1, C2, any2, h2, h3⟩ := hok u rfl
        simp only [QueryWorld.branch_ok', bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := Cursor.usize_succ (k := k) (by scalar_tac)
        rw [hk1, bind_ok, spec_ok]
        dsimp only
        have hb : (vs[k.val]?).bind (endT first) = endT first v := by rw [hv]; rfl
        simp only [QueryWorld.branch_ok',hk1,bind_ok] at same
        refine ⟨⟨ht2,same,by omega,by omega, hK', ?_, C2, any2, ?_, ?_⟩, by omega⟩
        · intro j ρ hj hp
          rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < k.val + 1) with hj | rfl
          · exact hgv j ρ hj hp
          · obtain ⟨v', e, Ψ, hv', hte, rfl⟩ := hp
            rw [hv] at hv'
            cases hv'
            exact h1 e Ψ hte
        · rw [hk1v]
          simp only [EReadsL, hb]
          rw [readsAdd_append_list]
          exact h2
        · rw [hk1v]
          refine exact_congr (clo_congr fun o => ?_) h3
          simp only [RecordJoin.Union, eHead_succ, hb, or_assoc]
    · have hlt : ¬ k < Slice.len lists := by
        have := Slice.len_val lists
        scalar_tac
      simp only [hlt, ↓reduceIte]
      have hke : k.val = vs.length := by omega
      rw [hke] at hI
      simp only [hlt,↓reduceIte,bind_ok] at same
      exact (spec_ok _).mpr (Or.inl ⟨ht,same.symm,hI.1, fun h hh => (by cases hh), fun _ _ => hI⟩)
  · refine ⟨start,entry,by simp,by simp, Kept.refl hw hcs, fun j ρ hj => by simp at hj, C, any,
      by simpa [EReadsL, readsAdd] using hg, ?_⟩
    refine exact_congr (fun o => clo_congr (fun o => ?_) o) hC
    simp [RecordJoin.Union, EHead]

/-- **`ends_of`**: the end element of each list. -/
theorem ends_of_spec {w : Late.World} (hn : WfExprs nodes) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {«at» : eval.query.astep.lists.At} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap «at».look.reps gv R) (hEx : ∀ ρ ∈ gv, Late.ARec.Rep w ρ (R ρ))
    {ρl : Place} (hrho : PlaceRep nodes heap «at».rho ρl)
    (first : Bool) {lists : Slice Usize} {vs : List Value}
    (hl : List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap i.val x) lists.val vs)
    (hlk : ∀ v ∈ vs, v.IsListLike)
    {g : eval.query.astep.Gathered} {C : ARep} {rs : List Place} {any : Bool}
    {S : Outcome → Prop} (hg : GatheredRep nodes heap g C rs any) (hC : Exact (Clo S) C) :
    eval.query.astep.lists.ends_of directRows directIds
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
        heap «at» lists first g () ⦃ r =>
      EndsPost nodes heap w gv R ρl first vs rs S (r.1,r.2.1,r.2.2.1) ⦄ := by
  refine spec_mono (ends_with_storage (active := fun _ => True) (denied := fun _ => False)
    (S := S) («at» := «at») trivial hn hw hcs hrr hEx hrho first hl hlk hg hC ?_) ?_
  · rintro h1 g1 t n i v C1 any1 _ _ hK _ room reads hi hv hg1 hC1
    cases t
    rw [direct_end_row]
    obtain ⟨⟨r,h2,g2⟩,run,_⟩ := spec_imp_exists (end_of_spec (w := w) («at» := «at»)
      hn hK.2.1 hK.2.2 (readRepsRep_mono hK.1 hrr) hEx
      (placeRep_mono (nodesMono_refl _) hK.1 hrho) first hi hv hg1 hC1
      room reads)
    simp only [run,bind_ok,uncurry,spec_ok]
    exact .inl ⟨trivial,trivial⟩
  · rintro r (⟨_,_,ok⟩ | ⟨_,_,absurd⟩)
    · exact ok
    · contradiction

end Lemma.Link.QueryLists
