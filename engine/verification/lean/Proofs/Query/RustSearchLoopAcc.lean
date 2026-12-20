module

public import Proofs.Query.RustSearchLoopBase
public import Proofs.Query.RustSearchMember

/-! What the loop keeps of the leaves it has
visited (`AccAt`), and what visiting one leaf does to it.

- `acc_skip`: a leaf with no witness changes nothing in the Rust.
- `acc_done`: a done leaf: `Gathered::add` (`gathered_add_spec`).
- `acc_miss`: a place missing: `KeyTable::insert` and `Vec::push` of `missing` add it once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.MemoSpec Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Ir
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.WorldMono (repRep_mono)
open Lemma.Link.WorldEnsure (Fit)
open Classical

/-- `Rep::of_outcome` is the closed set of one outcome. -/
theorem aRep_ofOutcome_eq (o : Outcome) : ARep.ofOutcome o = RecordJoin.ofOutcome o := by
  rcases o with v | ⟨ss, hss⟩
  · by_cases hr : v.Rigid
    · simp [ARep.ofOutcome, RecordJoin.ofOutcome, hr]
    · simp only [ARep.ofOutcome, RecordJoin.ofOutcome, hr, ↓reduceIte]
      cases v <;> simp_all [partsOf, Value.IsListLike, Value.asList?]
  · simp [ARep.ofOutcome, RecordJoin.ofOutcome]

theorem aRep_ofOutcome_exact (o : Outcome) : Exact (· = o) (ARep.ofOutcome o) := by
  rw [aRep_ofOutcome_eq]
  exact ofOutcome_exact o

variable {K : List LFrame → TNode Place Outcome Lbl}

/-- What the loop keeps of the leaves `V`: the rep gathered is
exact for the closure of their outcomes, its reads are theirs (each once),
`any` says whether they have one, and `missing` holds the places missing of them, each once. -/
def AccAt (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (K : List LFrame → TNode Place Outcome Lbl) (V : List LFrame → Prop)
    (g : eval.query.astep.Gathered) (missing : alloc.vec.Vec eval.outcome.Place)
    (seen : eval.table.KeyTable) : Prop :=
  ∃ a rs any ms, GatheredRep nodes heap g a rs any ∧ Exact (Clo (DoneOut K V)) a ∧
    (∀ ρ, ρ ∈ rs ↔ DoneRead K V ρ) ∧ (any = true ↔ ∃ o, DoneOut K V o) ∧
    SeenRep nodes heap missing.val seen ms ∧ (∀ q, q ∈ ms ↔ Missed K V q)

variable {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
  {V V' : List LFrame → Prop} {g : eval.query.astep.Gathered}
  {missing : alloc.vec.Vec eval.outcome.Place} {seen : eval.table.KeyTable}

theorem accAt_mono (hx : HeapExtends heap heap') (h : AccAt nodes heap K V g missing seen) :
    AccAt nodes heap' K V g missing seen := by
  obtain ⟨a, rs, any, ms, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨a, rs, any, ms, gatheredRep_mono hx h1, h2, h3, h4, seenRep_mono hx h5, h6⟩

theorem accAt_congr (hV : ∀ gs, V' gs ↔ V gs)
    (h : AccAt nodes heap K V g missing seen) : AccAt nodes heap K V' g missing seen := by
  obtain ⟨a, rs, any, ms, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨a, rs, any, ms, h1, exact_congr (clo_congr fun o => (doneOut_congr hV o).symm) h2,
    fun ρ => (h3 ρ).trans (doneRead_congr hV ρ).symm, ?_, h5,
    fun q => (h6 q).trans (missed_congr hV q).symm⟩
  rw [h4]
  exact exists_congr fun o => (doneOut_congr hV o).symm

/-- **A leaf that adds nothing**: a leaf with no witness. -/
theorem acc_skip {fs : List LFrame} (hV : ∀ gs, V' gs ↔ V gs ∨ gs = fs)
    (hk : K fs = .leaf .empty)
    (h : AccAt nodes heap K V g missing seen) :
    AccAt nodes heap K V' g missing seen := by
  have hd : ∀ o, ¬ ∃ rs, K fs = .leaf (.done rs o) := by
    rintro o ⟨rs, hk'⟩
    rw [hk] at hk'
    cases hk'
  have hm : ∀ q, ¬ K fs = .leaf (.miss q) := by
    intro q hk'
    rw [hk] at hk'
    cases hk'
  have hr : ∀ ρ, ¬ ∃ rs o, K fs = .leaf (.done rs o) ∧ ρ ∈ rs := by
    rintro ρ ⟨rs, o, hk', -⟩
    exact hd o ⟨rs, hk'⟩
  obtain ⟨a, rs, any, ms, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨a, rs, any, ms, h1, exact_congr (clo_congr fun o => ?_) h2, fun ρ => ?_, ?_, h5,
    fun q => ?_⟩
  · rw [doneOut_insert hV o]
    simp [hd o]
  · rw [doneRead_insert hV ρ, h3 ρ]
    simp only [hr ρ, or_false]
  · rw [h4]
    exact exists_congr fun o => by rw [doneOut_insert hV o]; simp [hd o]
  · rw [missed_insert hV q, h6 q]
    simp [hm q]

/-- **A done leaf**: `Gathered::add`. -/
theorem acc_done (hn : WfExprs nodes) (hw : WfHeap nodes heap) {fs : List LFrame}
    (hV : ∀ gs, V' gs ↔ V gs ∨ gs = fs) {rs' : List Place} {o' : Outcome}
    (hk : K fs = .leaf (.done rs' o'))
    {reads : Slice eval.outcome.Place} (hr : List.Forall₂ (PlaceRep nodes heap) reads.val rs')
    {o : eval.outcome.Outcome} (ho : OutcomeRep nodes heap o o')
    (hfit : Fit heap 5) (hroomR : g.reads.val.length + rs'.dedup.length + 2 ≤ Usize.max)
    (h : AccAt nodes heap K V g missing seen) :
    eval.query.astep.Gathered.add g heap reads o ⦃ g' =>
      AccAt nodes heap K V' g' missing seen ⦄ := by
  obtain ⟨a, rs, any, ms, h1, h2, h3, h4, h5, h6⟩ := h
  have hR : g.reads.val.length = rs.length := h1.2.1.1.length_eq
  have hsz := fit_size hfit h1.1
  have hlen := length_readsAdd_distinct h1.2.1.2.1 rs'
  refine spec_mono (gathered_add_spec hn hw h1 hr ho (by omega) (by omega)) ?_
  rintro g' ⟨C, hC, hs⟩
  have heqv : ∀ r s : Value, r.Rigid → s.Rigid →
      ((fun x y => @decide (x = y) (Classical.propDecidable _)) r s = true ↔ r = s) :=
    fun r s _ _ => by simp
  have hU : ∀ x, Union (DoneOut K V) (· = o') x ↔ DoneOut K V' x := by
    intro x
    rw [doneOut_insert hV x]
    constructor
    · rintro (hx | rfl)
      · exact Or.inl hx
      · exact Or.inr ⟨rs', hk⟩
    · rintro (hx | ⟨rs'', hk'⟩)
      · exact Or.inl hx
      · rw [hk] at hk'
        cases hk'
        exact Or.inr rfl
  have hex : Exact (Clo (DoneOut K V')) C :=
    exact_same (Lemma.Ir.ARep.Same.symm' hs)
      (exact_congr (clo_congr hU) (join_exact_clo heqv h2 (exact_clo (aRep_ofOutcome_exact o'))))
  refine ⟨C, readsAdd rs rs', true, ms, hC, hex, fun ρ => ?_, ?_, h5, fun q => ?_⟩
  · rw [mem_readsAdd, h3 ρ, doneRead_insert hV ρ]
    constructor
    · rintro (hρ | hρ)
      · exact Or.inl hρ
      · exact Or.inr ⟨rs', o', hk, hρ⟩
    · rintro (hρ | ⟨rs'', o'', hk', hρ⟩)
      · exact Or.inl hρ
      · rw [hk] at hk'
        cases hk'
        exact Or.inr hρ
  · simp only [true_iff]
    exact ⟨o', (doneOut_insert hV o').mpr (Or.inr ⟨rs', hk⟩)⟩
  · rw [h6 q, missed_insert hV q, hk]
    simp

/-- **A place missing**: `missing` gets it once (`KeyTable::insert`, then `Vec::push` when new). -/
theorem acc_miss (hn : WfExprs nodes) (hw : WfHeap nodes heap) {fs : List LFrame}
    (hV : ∀ gs, V' gs ↔ V gs ∨ gs = fs) {πq : Place} (hk : K fs = .leaf (.miss πq))
    {p : eval.outcome.Place} (hp : PlaceRep nodes heap p πq) (hroomM : missing.val.length + 2 ≤ Usize.max)
    (h : AccAt nodes heap K V g missing seen) :
    eval.table.KeyTable.insert seen (p.frame, p.expr, 0#usize) (alloc.vec.Vec.len missing) ⦃ r =>
      (r.1 = false → AccAt nodes heap K V' g missing r.2) ∧
      (r.1 = true → missing.val.length + 1 ≤ Usize.max ∧
        ∀ v1 : alloc.vec.Vec eval.outcome.Place, v1.val = missing.val ++ [p] →
          AccAt nodes heap K V' g v1 r.2) ⦄ := by
  obtain ⟨a, rs, any, ms, h1, h2, h3, h4, h5, h6⟩ := h
  have hlen : missing.val.length = ms.length := h5.1.length_eq
  have hd : ∀ o, ¬ ∃ rs, K fs = .leaf (.done rs o) := by
    rintro o ⟨rs, hk'⟩
    rw [hk] at hk'
    cases hk'
  have hr : ∀ ρ, ¬ ∃ rs o, K fs = .leaf (.done rs o) ∧ ρ ∈ rs := by
    rintro ρ ⟨rs, o, hk', -⟩
    rw [hk] at hk'
    cases hk'
  have hout : Exact (Clo (DoneOut K V')) a :=
    exact_congr (clo_congr fun o => by rw [doneOut_insert hV o]; simp [hd o]) h2
  have hrd : ∀ ρ, ρ ∈ rs ↔ DoneRead K V' ρ := fun ρ => by
    rw [doneRead_insert hV ρ, h3 ρ]; simp only [hr ρ, or_false]
  have hany : any = true ↔ ∃ o, DoneOut K V' o := by
    rw [h4]
    exact exists_congr fun o => by rw [doneOut_insert hV o]; simp [hd o]
  have hms : ∀ q, Missed K V' q ↔ q ∈ ms ∨ q = πq := fun q => by
    rw [missed_insert hV q, h6 q, hk]
    simp [eq_comm]
  refine spec_mono (seen_insert_spec hn hw h5 hp (alloc.vec.Vec.len missing)
    (by simp [alloc.vec.Vec.len, hlen]) (by omega)) ?_
  rintro ⟨b1, seen2⟩ hpost
  by_cases hin : πq ∈ ms
  · obtain ⟨hb, hs⟩ := hpost.1 hin
    dsimp only at hb hs
    subst hb hs
    refine ⟨fun _ => ⟨a, rs, any, ms, h1, hout, hrd, hany, h5, fun q => ?_⟩, fun h => absurd h (by simp)⟩
    rw [hms q]
    exact ⟨Or.inl, fun h => h.elim id (fun h => h ▸ hin)⟩
  · obtain ⟨hb, hs⟩ := hpost.2 hin
    dsimp only at hb hs
    subst hb
    refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
    refine ⟨by omega, fun v1 hv1 => ?_⟩
    refine ⟨a, rs, any, ms ++ [πq], h1, hout, hrd, hany, by rw [hv1]; exact hs, fun q => ?_⟩
    rw [hms q]
    simp

end Lemma.Link.QuerySearch
