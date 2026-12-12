module

public import Proofs.Query.RustSearchProject
public import Proofs.Query.RustLists1EndSpec
public import Proofs.QueryPinnedUnique
public import Proofs.QueryFamily

/-! Part C7c of goal 5 (proof plan 2.5): **what `abstract_step` (`astep.rs`) gives**, the shape that
`compute` (`world.rs`, part C9b) uses, and the facts of the world that discharge the premises of
the per-rule theorems.

- `AStepErr`: an error names a place `q` that has no set given (`σ ∉ ps`), and `more` grows by
  places without a set, no two of them, `q` among them, equal.
- `AStepOk`: the rep and the reads of the result, each read once. Either (the general case) the
  premises of `Record.Hyp` (QueryRecordElems.lean): the rep is exact for the closure of a set `S` of
  outcomes of the place, `S ⊆ MayOut`, every outcome of `AStep` is in `S` or in `GivenOut`, and the
  reads are those of `AStepOwn`; or (`first`/`last` over a list place that may still change,
  `end_top_exact`, `end_top_reads`) the rep is exact for the closure of the outcomes of `AStep`
  with a `present` source and the list place is the one read: the other outcomes and reads are
  `PickOut`/`PickRead` (`end_top_pick`), which `pick_rules` of `compute` gives; or (`lookup` in a
  table place that may still change, `TopLookup`) the rep is exact for the closure of the outcomes
  of `AStep` with a `present` source, the other outcomes being `PickOut` of the table
  (`FamilyUnobserved.lookup`), and the reads are those of `AStepOwn`; or (`unique`/`index` of a list
  place that may still change, `TopKeys`) the rep is exact for the closure of the outcomes of
  `AStep` and the list place is the one read: the other reads are `KeyElemRead`, which `key_rules`
  of `compute` gives.
- `AStepPost`: the heap extends and stays well formed, the depths stay represented, then the error
  or the result. On `Ok`, `more` is unchanged.
- `QWorld`: the world of a query (the widening or the accepting world of a setup). In it G11
  (`Sufficient`, `PartSufficient`) holds at every searched place and `RowsFixed` holds. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Link.QueryLists

/-! ## The shape -/

/-- The error of `abstract_step`: `q` stands for a place without a set given, and `more'` is `more`
with places without a set given added at the end, no two of these places equal. -/
def AStepErr (nodes : List ir.program.Node) (ps : List Place) (heap' : eval.heap.Heap)
    (more more' : alloc.vec.Vec eval.outcome.Place) (q : eval.outcome.Place) : Prop :=
  ∃ σ tl σs, PlaceRep nodes heap' q σ ∧ σ ∉ ps ∧ more'.val = more.val ++ tl ∧
    List.Forall₂ (PlaceRep nodes heap') tl σs ∧ (∀ σ' ∈ σs, σ' ∉ ps) ∧ (σ :: σs).Nodup

/-- A pick from a list place that may still change: `first` or `last` of it. -/
def TopPick (w : World) (π : Place) (l : Expr) : Prop :=
  (∃ first, π.expr = endX first l) ∧ MayBePresent w ⟨π.frame, l⟩

/-- A `lookup` in a table place that may still change (`FamilyUnobserved.lookup`). -/
def TopLookup (w : World) (π : Place) (tb : Expr) : Prop :=
  (∃ ks, π.expr = .lookup tb ks) ∧ MayBePresent w ⟨π.frame, tb⟩

/-- `unique` or `index` of a list place that may still change (`FamilyUnobserved.keys`). -/
def TopKeys (w : World) (π : Place) (l : Expr) : Prop :=
  (π.expr = .unique l ∨ π.expr = .index l) ∧ MayBePresent w ⟨π.frame, l⟩

/-- The rep `C` and the reads `rds` of the result of `abstract_step` at `π`: the premises
`st`, `S1`, `S2`, `sr` of `Record.Hyp` for some `S`; or a pick from a list place that may still
change, whose rep is exact for the outcomes with a `present` source and which reads the list; or
a `lookup` in a table place that may still change, whose rep is exact for the outcomes with a
`present` source and whose reads are those of `AStepOwn` (the table and the keys); or `unique` or
`index` of a list place that may still change, whose rep is exact for the outcomes of `AStep` and
which reads the list (its other reads, `KeyRead`, are those of `key_rules`). -/
def AStepSets (w : World) (π : Place) (C : ARep) (rds : List Place) : Prop :=
  (∃ S : Outcome → Prop, Exact (Clo S) C ∧ (∀ o, S o → MayOut w π o) ∧
      (∀ o, StepOut w π o → S o ∨ GivenOut w π o) ∧
      ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∨
    (∃ l, TopPick w π l ∧ Exact (Clo (fun o => StepOut w π o ∧ o.HasPresent)) C ∧
      ∀ ρ, ρ ∈ rds ↔ ρ = ⟨π.frame, l⟩) ∨
    (∃ tb, TopLookup w π tb ∧ Exact (Clo (fun o => StepOut w π o ∧ o.HasPresent)) C ∧
      ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∨
    (∃ l, TopKeys w π l ∧ Exact (Clo (StepOut w π)) C ∧ ∀ ρ, ρ ∈ rds ↔ ρ = ⟨π.frame, l⟩)

/-- What `abstract_step` gives when no place is missing. -/
def AStepOk (nodes : List ir.program.Node) (w : World) (π : Place) (heap' : eval.heap.Heap)
    (res : eval.query.astep.AResult) : Prop :=
  ∃ C rds, RepRep nodes heap' res.rep C ∧ List.Forall₂ (PlaceRep nodes heap') res.reads.val rds ∧
    rds.Nodup ∧ AStepSets w π C rds

/-- **The post of `abstract_step`** at `π` with the sets of the places `ps` given. -/
def AStepPost (nodes : List ir.program.Node) (w : World) (ps : List Place) (π : Place)
    (heap : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place)
    (r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place) : Prop :=
  HeapExtends heap r.2.1 ∧ WfHeap nodes r.2.1 ∧ CellsSmall r.2.1 ∧ DepthRep nodes r.2.1 r.2.2.1 ∧
  (∀ q, r.1 = .Err q → AStepErr nodes ps r.2.1 more r.2.2.2 q) ∧
  (∀ res, r.1 = .Ok res → r.2.2.2.val = more.val ∧ AStepOk nodes w π r.2.1 res)

/-! ## From the outcomes of `AStep` -/

/-- At a place that is not a `given`, the rules are the rules but `openReads`. -/
theorem aStepOwn_of_notGiven {w : World} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hng : ∀ l fb, π.expr ≠ .given l fb) (h : AStep w M π rs o) : AStepOwn w M π rs o := by
  cases h with
  | step h he hc hd => exact .step h he hc hd
  | supplied hb hD hm hs ho => exact .supplied hb hD hm hs ho
  | openReads => exact absurd rfl (hng _ _)
  | member hj hD hm h => exact .member hj hD hm h
  | head hl hv h => exact .head hl hv h
  | tail hl hv ht h => exact .tail hl hv ht h
  | found hl hv ht hf hc h hch => exact .found hl hv ht hf hc h hch
  | keys hx hl hv h ho => exact .keys hx hl hv h ho

theorem reads_own_iff {w : World} {π : Place} (hng : ∀ l fb, π.expr ≠ .given l fb) (ρ : Place) :
    (∃ M rs o, AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      ∃ M rs o, AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs :=
  ⟨fun ⟨M, rs, o, h, hV, hρ⟩ => ⟨M, rs, o, aStepOwn_of_notGiven hng h, hV, hρ⟩,
    fun ⟨M, rs, o, h, hV, hρ⟩ => ⟨M, rs, o, aStepOwn_aStep h, hV, hρ⟩⟩

theorem stepOut_mayOut {w : World} {π : Place} {o : Outcome} (h : StepOut w π o) : MayOut w π o := by
  obtain ⟨M, rs, h, hV⟩ := h
  exact MayOut.step h hV

/-- A rep exact for the closure of `StepOut` and the reads of `AStep`, at a place that is not a
`given`: the general case of `AStepSets` with `S = StepOut`. -/
theorem astepSets_stepOut {w : World} {π : Place} {C : ARep} {rds : List Place}
    (hng : ∀ l fb, π.expr ≠ .given l fb) (hC : Exact (Clo (StepOut w π)) C)
    (hr : ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) :
    AStepSets w π C rds :=
  Or.inl ⟨StepOut w π, hC, fun _ => stepOut_mayOut, fun _ h => Or.inl h,
    fun ρ => (hr ρ).trans (reads_own_iff hng ρ)⟩

/-! ## The world of a query -/

/-- The world of a query: the widening or the accepting world of a setup with the annotations
`A`. -/
def QWorld (w : World) (A : Annotations) : Prop :=
  ∃ (c : Ctx) (L : Limits), Setup c A L ∧ (w = c.widening A L ∨ w = c.accepting A L)

theorem qWorld_widening {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    QWorld (c.widening A L) A :=
  ⟨c, L, hS, Or.inl rfl⟩

theorem qWorld_accepting {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    QWorld (c.accepting A L) A :=
  ⟨c, L, hS, Or.inr rfl⟩

/-- G11 at a searched place of the world of a query. -/
theorem qWorld_sufficient {w : World} {A : Annotations} (hW : QWorld w A) (R : Place → ARec)
    {π : Place} (hk : Searched π.expr) : Sufficient w R π := by
  obtain ⟨c, L, hS, rfl | rfl⟩ := hW
  · exact sufficient_widening hS R hk
  · exact sufficient_accepting (fun _ => rfl) R hk

/-- G11 in its prefix form at a searched place of the world of a query. -/
theorem qWorld_partSufficient {w : World} {A : Annotations} (hW : QWorld w A) (R : Place → ARec)
    (ps : List Place) {π : Place} (hk : Searched π.expr) : PartSufficient w R ps π := by
  obtain ⟨c, L, hS, rfl | rfl⟩ := hW
  · exact partSufficient_widening hS R ps hk
  · exact partSufficient_accepting (fun _ => rfl) R ps hk

/-- `RowsFixed` in the world of a query. -/
theorem qWorld_rowsFixed {w : World} {A : Annotations} (hW : QWorld w A) : TS.RowsFixed w := by
  obtain ⟨c, L, hS, rfl | rfl⟩ := hW
  · exact TS.rowsFixed_widening hS _
  · exact TS.rowsFixed_accepting _

/-- The families of the world of a query are unobserved (design L.2). -/
theorem qWorld_family {w : World} {A : Annotations} (hW : QWorld w A) : FamilyUnobserved w A := by
  obtain ⟨c, L, hS, rfl | rfl⟩ := hW
  · exact family_unobserved_widening hS
  · exact family_unobserved_accepting hS

/-- A list that may change may have a `present` source. -/
theorem qWorld_fix {w : World} {A : Annotations} (hW : QWorld w A) (ρ : Place)
    (hc : w.Changes ρ) : MayBePresent w ρ := by
  obtain ⟨c, L, hS, rfl | rfl⟩ := hW
  · exact (famW_widening hS).changes ρ hc
  · exact (famW_accepting hS).changes ρ hc

/-- A good place with no `present` source has one outcome at most (L.1, `pinned_unique`). -/
theorem qWorld_pinned {w : World} {A : Annotations} (hW : QWorld w A) {π : Place}
    (hg : GoodP w A π) (hnp : ¬ MayBePresent w π) {o o' : Outcome} (h : MayOut w π o)
    (h' : MayOut w π o') : o = o' := by
  obtain ⟨c, L, hS, rfl | rfl⟩ := hW
  · exact pinned_unique hS hg hnp h h'
  · exact pinned_uniqueA hS hg hnp h h'

end Lemma.Link.QueryAStep
