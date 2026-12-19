module

public import Proofs.Query.ComputeDefs
public import Proofs.Query.RustLists1EndSpec
public import Proofs.Query.RustLists2LookupSpec

/-! **What `abstract_step` gives** (`AStepPost`), one form for every rule, and the maps from the
results of the rules to it.

- `AStepSets w π C rds`: the rep `C` is exact for the closure of a set of outcomes of `π` that has
  every outcome of the abstract step but those of `GivenOut`, and the reads `rds` are those of
  `AStepOwn`; or, for a pick from a list place that may still change (`first` and `last`, `TopPick`;
  `lookup` in a table place, `TopLookup`), the rep is exact for the closure of the outcomes of the
  abstract step with a `present` source, and the others are given by `pick_rules` of `compute`; or,
  for `unique` and `index` of such a list place (`TopKeys`), the list place is the one read: the
  other reads are `KeyElemRead`, which `key_rules` of `compute` gives.
- `stepHyp_of_sets`: it gives the fields of `Record.Hyp` that come from the abstract step.
- `AStepPost`: the heap extends and stays well formed; every place that an error reports is asked
  for (`AskErr`); on `Ok`, `more` is unchanged and the result stands for `AStepSets`.
- `astepPost_body`, `astepPost_end`, `astepPost_keyed`, `astepPost_lookup`: the list operators. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Classical

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.Rank
open Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.QuerySearch Lemma.Link.WorldEnsure
open Lemma.Link.QueryLists (endX endX_picks end_top_pick end_cut_reads keyed_cut_reads
  lookup_top_pick)

/-! ## The sets and the reads of a result -/

/-- A pick from a list place that may still change: `first` or `last` of it. -/
def TopPick (w : Late.World) (π : Place) (l : Expr) : Prop :=
  (∃ first, π.expr = QueryLists.endX first l) ∧ Late.MayBePresent w ⟨π.frame, l⟩

/-- A `lookup` in a table place that may still change (`FamilyUnobserved.lookup`). -/
def TopLookup (w : Late.World) (π : Place) (tb : Expr) : Prop :=
  (∃ ks, π.expr = .lookup tb ks) ∧ Late.MayBePresent w ⟨π.frame, tb⟩

/-- `unique` or `index` of a list place that may still change (`FamilyUnobserved.keys`). -/
def TopKeys (w : Late.World) (π : Place) (l : Expr) : Prop :=
  (π.expr = .unique l ∨ π.expr = .index l) ∧ Late.MayBePresent w ⟨π.frame, l⟩

/-- The rep `C` and the reads `rds` of the result of `abstract_step` at `π`: the premises
`st`, `S1`, `S2`, `sr` of `Record.Hyp` for some `S`; or a pick from a list place that may still
change, whose rep is exact for the outcomes with a `present` source and which reads the list; or
a `lookup` in a table place that may still change, whose rep is exact for the outcomes with a
`present` source and whose reads are those of `AStepOwn` (the table and the keys); or `unique` or
`index` of a list place that may still change, whose rep is exact for the outcomes of `AStep` and
which reads the list (its other reads, `KeyRead`, are those of `key_rules`). -/
def AStepSets (w : Late.World) (π : Place) (C : ARep) (rds : List Place) : Prop :=
  (∃ S : Outcome → Prop, Exact (Clo S) C ∧ (∀ o, S o → Late.MayOut w π o) ∧
      (∀ o, StepOut w π o → S o ∨ GivenOut w π o) ∧
      ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, Late.AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∨
    (∃ l, TopPick w π l ∧ Exact (Clo (fun o => StepOut w π o ∧ o.HasPresent)) C ∧
      ∀ ρ, ρ ∈ rds ↔ ρ = ⟨π.frame, l⟩) ∨
    (∃ tb, TopLookup w π tb ∧ Exact (Clo (fun o => StepOut w π o ∧ o.HasPresent)) C ∧
      ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, Late.AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∨
    (∃ l, TopKeys w π l ∧ Exact (Clo (StepOut w π)) C ∧ ∀ ρ, ρ ∈ rds ↔ ρ = ⟨π.frame, l⟩)

/-! ## From the outcomes of `AStep` -/

/-- At a place that is not a `given`, the rules are the rules but `openReads`. -/
theorem aStepOwn_of_notGiven {w : Late.World} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hng : ∀ l fb, π.expr ≠ .given l fb) (h : Late.AStep w M π rs o) : Late.AStepOwn w M π rs o := by
  cases h with
  | step h he hc hl => exact .step h he hc hl
  | supplied hb hD hm hs ho => exact .supplied hb hD hm hs ho
  | openReads => exact absurd rfl (hng _ _)
  | member hj hD hm h hl => exact .member hj hD hm h hl
  | head hl hv h => exact .head hl hv h
  | tail hl hv ht h => exact .tail hl hv ht h
  | found hl hv ht hf hc h hch => exact .found hl hv ht hf hc h hch
  | keys hx hl hv h ho => exact .keys hx hl hv h ho

theorem reads_own_iff {w : Late.World} {π : Place} (hng : ∀ l fb, π.expr ≠ .given l fb) (ρ : Place) :
    (∃ M rs o, Late.AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      ∃ M rs o, Late.AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs :=
  ⟨fun ⟨M, rs, o, h, hV, hρ⟩ => ⟨M, rs, o, aStepOwn_of_notGiven hng h, hV, hρ⟩,
    fun ⟨M, rs, o, h, hV, hρ⟩ => ⟨M, rs, o, aStepOwn_aStep h, hV, hρ⟩⟩

theorem stepOut_mayOut {w : Late.World} {π : Place} {o : Outcome} (h : StepOut w π o) : Late.MayOut w π o := by
  obtain ⟨M, rs, h, hV⟩ := h
  exact Late.MayOut.step h hV

/-- A rep exact for the closure of `StepOut` and the reads of `AStep`, at a place that is not a
`given`: the general case of `AStepSets` with `S = StepOut`. -/
theorem astepSets_stepOut {w : Late.World} {π : Place} {C : ARep} {rds : List Place}
    (hng : ∀ l fb, π.expr ≠ .given l fb) (hC : Exact (Clo (StepOut w π)) C)
    (hr : ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, Late.AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) :
    AStepSets w π C rds :=
  Or.inl ⟨StepOut w π, hC, fun _ => stepOut_mayOut, fun _ h => Or.inl h,
    fun ρ => (hr ρ).trans (reads_own_iff hng ρ)⟩

/-- **Every case of `AStepSets` gives the fields of `Record.Hyp`** that come from the abstract
step, at a good place of a family world, but for what a member read late may be. -/
theorem stepOf_sets {w : Late.World} {A : Annotations} (F0 : FamWorld w A) {π : Place}
    (hg : Late.GoodP w A π) {C : ARep} {rds : List Place} (h : AStepSets w π C rds) :
    ∃ S : Outcome → Prop, Exact (Clo S) C ∧ (∀ o, S o → Late.MayOut w π o) ∧
      (∀ o, StepOut w π o → S o ∨ GivenOut w π o ∨ RecordJoin.PickOut w π o) ∧
      (∀ M rs o ρ, Late.AStepOwn w M π rs o → Valid w M rs → ρ ∈ rs →
        ρ ∈ rds ∨ PickElemRead w π ρ ∨ KeyElemRead w π ρ) ∧
      (∀ ρ ∈ rds, ∃ M rs o, Late.AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) := by
  have F := family_unobserved F0
  rcases h with ⟨S, hC, hS1, hS2, hr⟩ | ⟨l, ⟨⟨first, hx⟩, hm⟩, hC, hr⟩ |
    ⟨tb, ⟨⟨ks, hx⟩, hm⟩, hC, hr⟩ | ⟨l, ⟨hx, hm⟩, hC, hr⟩
  · refine ⟨S, hC, hS1, fun o ho => ?_, fun M rs o ρ hA hV hρ => Or.inl ((hr ρ).mpr
      ⟨M, rs, o, hA, hV, hρ⟩), fun ρ hρ => (hr ρ).mp hρ⟩
    rcases hS2 o ho with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨Φ, x⟩ := π
    dsimp only at hx hm hr ⊢
    subst hx
    have hch : w.cut → w.Changes ⟨Φ, l⟩ := fun _ =>
      top_changes F0 (F0.ranked.operand hg (Or.inr (Or.inl (endX_picks first l)))).1 hm
    refine ⟨fun o => StepOut w ⟨Φ, endX first l⟩ o ∧ o.HasPresent, hC,
      fun o ho => stepOut_mayOut ho.1, fun o ho => ?_, fun M rs o ρ hA hV hρ => ?_,
      fun ρ hρ => ?_⟩
    · by_cases hp : o.HasPresent
      · exact Or.inl ⟨ho, hp⟩
      · obtain ⟨M, rs, hA, hV⟩ := ho
        exact Or.inr (Or.inr (end_top_pick F hm hch hA hV).1)
    · by_cases hc : w.cut
      · have hrs : rs = [⟨Φ, l⟩] := end_cut_reads ⟨hc, hch hc⟩ (aStepOwn_aStep hA)
        rw [hrs] at hρ
        exact Or.inl ((hr ρ).mpr (List.mem_singleton.mp hρ))
      rcases (end_top_pick F hm hch (aStepOwn_aStep hA) hV).2 ρ hρ with rfl | ⟨e, Ψ, rfl, he⟩
      · exact Or.inl ((hr _).mpr rfl)
      · exact Or.inr (Or.inl ⟨hc, l, e, Ψ, endX_picks first l, hm, rfl, he⟩)
    · rw [hr ρ] at hρ
      subst hρ
      obtain ⟨M, o, hA, hV, -, -⟩ := end_top (w := w) (Φ := Φ) (x := endX first l) (l := l)
        (by cases first <;> simp [endX]) hm
      refine ⟨M, _, o, aStepOwn_of_notGiven (fun l' fb => ?_) hA, hV, List.mem_singleton_self _⟩
      cases first <;> simp [endX]
  · obtain ⟨Φ, x⟩ := π
    dsimp only at hx hm hr ⊢
    subst hx
    refine ⟨fun o => StepOut w ⟨Φ, .lookup tb ks⟩ o ∧ o.HasPresent, hC,
      fun o ho => stepOut_mayOut ho.1, fun o ho => ?_, fun M rs o ρ hA hV hρ =>
        Or.inl ((hr ρ).mpr ⟨M, rs, o, hA, hV, hρ⟩), fun ρ hρ => (hr ρ).mp hρ⟩
    by_cases hp : o.HasPresent
    · exact Or.inl ⟨ho, hp⟩
    · exact Or.inr (Or.inr (lookup_top_pick (fun _ =>
        top_changes F0 (F0.ranked.operand hg (Or.inr (Or.inl rfl))).1 hm) hm ho))
  · obtain ⟨Φ, x⟩ := π
    dsimp only at hx hm hr ⊢
    have hkl : keyList? x = some l := by rcases hx with rfl | rfl <;> rfl
    refine ⟨StepOut w ⟨Φ, x⟩, hC, fun o ho => stepOut_mayOut ho, fun o ho => Or.inl ho,
      fun M rs o ρ hA hV hρ => ?_, fun ρ hρ => ?_⟩
    · have hk := (fam_keys hx hm (aStepOwn_aStep hA) hV).2.1 ρ hρ
      by_cases hne : ρ = ⟨Φ, l⟩
      · exact Or.inl ((hr ρ).mpr hne)
      · refine Or.inr (Or.inr ⟨fun hc => hne ?_, l, hkl, hm, hk, hne⟩)
        have hcut : w.CutAt Φ l := ⟨hc, top_changes F0 (F0.ranked.operand hg
          (Or.inr (Or.inr (by rcases hx with rfl | rfl <;> simp)))).1 hm⟩
        rw [keyed_cut_reads hx hcut (aStepOwn_aStep hA)] at hρ
        exact List.mem_singleton.mp hρ
    · rw [hr ρ] at hρ
      subst hρ
      obtain ⟨M, o, hA, hV, -, -⟩ := (keys_top F hx hm).1
      refine ⟨M, _, o, aStepOwn_of_notGiven (fun l' fb => ?_) hA, hV, List.mem_singleton_self _⟩
      rcases hx with rfl | rfl <;> simp

/-- **Every case of `AStepSets` gives the fields of `Record.Hyp`** that come from the abstract
step, at a good place of a family world that reads no member late. -/
theorem stepHyp_of_sets {w : Late.World} {A : Annotations} (F0 : FamWorld w A) {π : Place}
    (hg : Late.GoodP w A π) (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    {C : ARep} {rds : List Place} (h : AStepSets w π C rds) : StepHyp w π C rds := by
  obtain ⟨S, h1, h2, h3, h4, h5⟩ := stepOf_sets F0 hg h
  refine ⟨S, h1, h2, h3, h4, h5, ?_⟩
  rintro o ⟨e, l, ds, ty, j, D, m, he, hc, -⟩
  exact absurd hc (hcut e l ds ty he)

/-! ## The post -/

/-- What `abstract_step` gives when no place is missing. -/
def AStepOk (nodes : List ir.program.Node) (w : Late.World) (π : Place) (heap' : eval.heap.Heap)
    (res : eval.query.astep.AResult) : Prop :=
  ∃ C rds, RepRep nodes heap' res.rep C ∧ List.Forall₂ (PlaceRep nodes heap') res.reads.val rds ∧
    rds.Nodup ∧ AStepSets w π C rds

/-- **The post of `abstract_step`** at `π` with the sets of the places `gv` given. -/
def AStepPost (nodes : List ir.program.Node) (w : Late.World) (A : Annotations) (heap : eval.heap.Heap)
    (gv : List Place) (π : Place) (more : alloc.vec.Vec eval.outcome.Place)
    (r : core.result.Result eval.query.astep.AResult eval.query.table.Halt × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  Kept nodes heap r.2.1 ∧ (∀ e, r.1 = .Err e → AskErr nodes w A gv π r.2.1 more r.2.2 e) ∧
  (∀ res, r.1 = .Ok res → r.2.2.val = more.val ∧ AStepOk nodes w π r.2.1 res)

variable {nodes : List ir.program.Node} {w : Late.World} {A : Annotations} {heap : eval.heap.Heap}
  {gv : List Place} {more : alloc.vec.Vec eval.outcome.Place}
  {r : core.result.Result eval.query.astep.AResult eval.query.table.Halt × eval.heap.Heap ×
    alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {x l : Expr}

theorem astepPost_body {π : Place} (hng : ∀ l fb, π.expr ≠ .given l fb)
    (h : QueryLists.BodyPost nodes w A heap gv π more r) : AStepPost nodes w A heap gv π more r :=
  ⟨h.1, h.2.1, fun res hres => by
    obtain ⟨hm, C, rds, h1, h2, h3, h4, h5⟩ := h.2.2 res hres
    exact ⟨hm, C, rds, h1, h2, h3, astepSets_stepOut hng h4 h5⟩⟩

theorem astepPost_end {first : Bool}
    (h : Kept nodes heap r.2.1 ∧
      (∀ e, r.1 = .Err e → AskErr nodes w A gv ⟨Φ, QueryLists.endX first l⟩ r.2.1 more r.2.2 e) ∧
      (∀ res, r.1 = .Ok res → r.2.2.val = more.val ∧
        QueryLists.EndOk nodes w Φ l first r.2.1 res)) :
    AStepPost nodes w A heap gv ⟨Φ, QueryLists.endX first l⟩ more r :=
  ⟨h.1, h.2.1, fun res hres => by
    obtain ⟨hm, C, rds, h1, h2, h3, h4, h5⟩ := h.2.2 res hres
    refine ⟨hm, C, rds, h1, h2, h3, ?_⟩
    by_cases hp : Late.MayBePresent w ⟨Φ, l⟩
    · exact Or.inr (Or.inl ⟨l, ⟨⟨first, rfl⟩, hp⟩, (h5 hp).1, (h5 hp).2⟩)
    · exact astepSets_stepOut (fun l' fb => by cases first <;> simp [QueryLists.endX])
        (h4 hp).1 (h4 hp).2⟩

theorem astepPost_keyed (hx : x = .unique l ∨ x = .index l)
    (h : QueryLists.KeyedPost nodes w A heap gv ⟨Φ, x⟩ ⟨Φ, l⟩ more r) :
    AStepPost nodes w A heap gv ⟨Φ, x⟩ more r :=
  ⟨h.1, h.2.1, fun res hres => by
    obtain ⟨hm, C, rds, h1, h2, h3, h4, h5, h6⟩ := h.2.2 res hres
    refine ⟨hm, C, rds, h1, h2, h3, ?_⟩
    by_cases hp : Late.MayBePresent w ⟨Φ, l⟩
    · exact Or.inr (Or.inr (Or.inr ⟨l, ⟨hx, hp⟩, h4, h6 hp⟩))
    · exact astepSets_stepOut (fun l' fb => by rcases hx with rfl | rfl <;> simp) h4 (h5 hp)⟩

theorem astepPost_lookup {t : Expr} {ks : List Expr}
    (h : QueryLists.LookupPost nodes w A heap gv ⟨Φ, .lookup t ks⟩ ⟨Φ, t⟩ more r) :
    AStepPost nodes w A heap gv ⟨Φ, .lookup t ks⟩ more r :=
  ⟨h.1, h.2.1, fun res hres => by
    obtain ⟨hm, C, rds, h1, h2, h3, h4, h5, h6⟩ := h.2.2 res hres
    refine ⟨hm, C, rds, h1, h2, h3, ?_⟩
    have hng : ∀ l' fb, (⟨Φ, .lookup t ks⟩ : Place).expr ≠ .given l' fb := fun l' fb => by simp
    by_cases hp : Late.MayBePresent w ⟨Φ, t⟩
    · exact Or.inr (Or.inr (Or.inl ⟨t, ⟨⟨ks, rfl⟩, hp⟩, h6 hp,
        fun ρ => (h4 ρ).trans (reads_own_iff hng ρ)⟩))
    · exact astepSets_stepOut hng (h5 hp) h4⟩

end Lemma.Link.QueryAStep
