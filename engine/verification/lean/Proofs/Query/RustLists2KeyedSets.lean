module

public import Proofs.Query.RustLists2TopCases
public import Proofs.Query.RustLists1BodyAbs

/-! Part C8 of goal 5, run 4: **the sets of `keyed`** (`unique`, `index` of `astep/lists.rs`)
against the abstract step, case by case of the rep of the list place.

- `keyed_inv`: a run reads a list place that may be a list, or gives a violation of the list and
  reads the list alone; `keyed_none_run` is that second run.
- `keyed_noList`: a list place that is not `Top` and has no list in its rep gives the violations of
  the list and reads the list alone, exactly when it may be a violation.
- `keyed_top_exact`: when a run may give a `present` source, a rep exact for the closure of the
  violations and rigid values (what `top_rep` joined to nothing is) is exact for the closure of the
  outcomes of the abstract step.
- Over the one list of a pinned list place (`keys_rep`): no run when not `run.every`
  (`keyed_list_none`); when `run.every` and not `run.any_top`, the outcomes are the violations
  read (when `run.any_violation`, `keyed_final_exact`) and the outcomes of the rows `keyed_values`
  enumerates (`KOut`, `keyed_list_rows`); the reads are the list and the places `KeyReadAt` an
  element (`keyed_list_reads`). -/

@[expose] public section

open Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.QueryAStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Decide

variable {w : World} {Φ : Ir.Frame} {x l : Expr}

theorem keyed_listOf (hx : x = .unique l ∨ x = .index l) : listOf? x = some l := by
  rcases hx with rfl | rfl <;> rfl

theorem keyed_notGiven (hx : x = .unique l ∨ x = .index l) : ∀ l' fb, x ≠ .given l' fb := by
  rcases hx with rfl | rfl <;> intro l' fb h <;> cases h

theorem keyed_notElement (hx : x = .unique l ∨ x = .index l) : ¬ (⟨Φ, x⟩ : Place).IsElement :=
  listOp_notElement (keyed_listOf hx)

theorem keyed_hx {b : Bool} (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) :
    x = .unique l ∨ x = .index l := by
  rcases hxb with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **A run of `unique` or `index`** reads a list place that may be a list, or gives a violation of
the list and reads the list alone. -/
theorem keyed_inv (hx : x = .unique l ∨ x = .index l) {M : Memo} {rs : List Place} {o : Outcome}
    (hA : AStep w M ⟨Φ, x⟩ rs o) (hV : Valid w M rs) :
    (∃ v ts, MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts) ∨
      (o.NoValue ∧ MayOut w ⟨Φ, l⟩ o ∧ rs = [⟨Φ, l⟩]) := by
  rcases hx with rfl | rfl
  · cases hA with
    | step hs =>
      cases hs with
      | unique hl hv _ _ => exact Or.inl ⟨_, _, hV _ List.mem_cons_self _ hl, hv⟩
      | uniqueNone hl hn => exact Or.inr ⟨hn, hV _ List.mem_cons_self _ hl, rfl⟩
    | keys hx' hl hv _ _ =>
      rcases hx' with ⟨h, -⟩ | ⟨h, -⟩
      · cases h
        exact Or.inl ⟨_, _, hl, hv⟩
      · cases h
  · cases hA with
    | step hs =>
      cases hs with
      | index hl hv _ _ => exact Or.inl ⟨_, _, hV _ List.mem_cons_self _ hl, hv⟩
      | indexNone hl hn => exact Or.inr ⟨hn, hV _ List.mem_cons_self _ hl, rfl⟩
    | keys hx' hl hv _ _ =>
      rcases hx' with ⟨h, -⟩ | ⟨h, -⟩
      · cases h
      · cases h
        exact Or.inl ⟨_, _, hl, hv⟩

/-- The run of `unique` or `index` that passes a violation of the list on. -/
theorem keyed_none_run (hx : x = .unique l ∨ x = .index l) {y : Outcome}
    (hy : MayOut w ⟨Φ, l⟩ y) (hn : y.NoValue) :
    AStep w (setM (fun _ => none) ⟨Φ, l⟩ y) ⟨Φ, x⟩ [⟨Φ, l⟩] y ∧
      Valid w (setM (fun _ => none) ⟨Φ, l⟩ y) [⟨Φ, l⟩] :=
  ⟨AStep.step (step_none (keyed_listOf hx) (setM_at _ _ _) hn) (keyed_notElement hx)
      (fun l' b' hb => by rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at hb)
      (depth_noValue hn _),
    valid_set (valid_nil _) hy⟩

/-- **Over a list place with no list** (not `Top`): the violations of the list, read alone. -/
theorem keyed_noList (hx : x = .unique l ∨ x = .index l) {a : ARec} (hA : ARec.Rep w ⟨Φ, l⟩ a)
    (hnt : ¬ MayBePresent w ⟨Φ, l⟩) (hnl : repLists a.rep = []) :
    (∀ o, StepOut w ⟨Φ, x⟩ o ↔ NoneOut w ⟨Φ, l⟩ o) ∧
    ∀ ρ, (∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      (∃ o, NoneOut w ⟨Φ, l⟩ o) ∧ ρ = ⟨Φ, l⟩ := by
  have inv : ∀ M rs o, AStep w M ⟨Φ, x⟩ rs o → Valid w M rs →
      NoneOut w ⟨Φ, l⟩ o ∧ rs = [⟨Φ, l⟩] := by
    intro M rs o hA' hV
    rcases keyed_inv hx hA' hV with ⟨v, ts, hv, hts⟩ | ⟨hn, ho, hrs⟩
    · have := (mem_repLists hA hnt v).mpr ⟨⟨ts, hts⟩, hv⟩
      rw [hnl] at this
      cases this
    · exact ⟨⟨ho, hn⟩, hrs⟩
  refine ⟨fun o => ⟨?_, ?_⟩, fun ρ => ⟨?_, ?_⟩⟩
  · rintro ⟨M, rs, hA', hV⟩
    exact (inv M rs o hA' hV).1
  · rintro ⟨ho, hn⟩
    obtain ⟨h1, h2⟩ := keyed_none_run hx ho hn
    exact ⟨_, _, h1, h2⟩
  · rintro ⟨M, rs, o, hA', hV, hρ⟩
    obtain ⟨h1, rfl⟩ := inv M rs o hA' hV
    exact ⟨⟨o, h1⟩, List.mem_singleton.mp hρ⟩
  · rintro ⟨⟨o, ho, hn⟩, rfl⟩
    obtain ⟨h1, h2⟩ := keyed_none_run hx ho hn
    exact ⟨_, _, _, h1, h2, List.mem_singleton_self _⟩

/-- **`Top`**: when a run may give a `present` source, a rep exact for the closure of the
violations and rigid values is exact for the closure of the outcomes of the abstract step (its
values are rigid or list-like, `keyed_stepOut_val`). -/
theorem keyed_top_exact (hx : x = .unique l ∨ x = .index l)
    (hp : ∃ o, StepOut w ⟨Φ, x⟩ o ∧ o.HasPresent) {C : ARep}
    (hC : Exact (Clo (Union (fun _ => False) RV)) C) : Exact (Clo (StepOut w ⟨Φ, x⟩)) C := by
  obtain ⟨p0, hp0, hpp⟩ := hp
  refine exact_transfer hC (fun o ho => ⟨p0, hp0, .present ?_ hpp⟩) (fun o ho => ⟨presentOut,
    Or.inr presentOut_rv, .present ?_ presentOut_has⟩)
  · rcases ho with h | h
    · exact h.elim
    · cases o with
      | val v => exact Or.inr ⟨v, rfl, Or.inl (h v rfl)⟩
      | violation => exact Or.inl (fun v hv => by cases hv)
  · cases o with
    | val v => exact Or.inr ⟨v, rfl, keyed_stepOut_val hx ho⟩
    | violation => exact Or.inl (fun v hv => by cases hv)

/-- `unique`/`index` over a list place that may be present: a rep exact as `top_rep` joined to
nothing, reading the list, is the case `TopKeys` of `AStepSets`. -/
theorem keyed_top_sets' (hx : x = .unique l ∨ x = .index l) (hm : MayBePresent w ⟨Φ, l⟩)
    {C : ARep} (hC : Exact (Clo (Union (fun _ => False) RV)) C) {rds : List Place}
    (hr : ∀ ρ, ρ ∈ rds ↔ ρ = ⟨Φ, l⟩) : AStepSets w ⟨Φ, x⟩ C rds := by
  refine Or.inr (Or.inr (Or.inr ⟨l, ⟨hx, hm⟩, keyed_top_exact hx ?_ hC, hr⟩))
  obtain ⟨p, hp, hpp⟩ := hm
  exact ⟨p, ⟨_, _, (keyed_none_run hx hp (present_noValue hpp)).1,
    (keyed_none_run hx hp (present_noValue hpp)).2⟩, hpp⟩

/-! ## Over the one list of a pinned list place -/

/-- The rows that `keyed_values` enumerates: per element an instance of its set, and per key place
of that instance a value of its set. -/
def KRows (P : Program) (A : Place → ARep) (ts : List Thunk) (rows : List (Instance × List Value)) :
    Prop :=
  List.Forall₂ (fun t (r : Instance × List Value) => r.1 ∈ elemInsts A t ∧
    ∃ ps, keyPlaces P r.1 = some ps ∧ List.Forall₂ (fun p u => u ∈ (A p).values) ps r.2) ts rows

/-- The outcomes of `keyedOut` over the rows that `keyed_values` enumerates. -/
def KOut (c : Ctx) (Φ : Ir.Frame) (b : Bool) (A : Place → ARep) (ts : List Thunk) (o : Outcome) :
    Prop :=
  ∃ rows, KRows c.prog A ts rows ∧ keyedOut c Φ b (FKeyed.flat rows) = some o

section List

variable {b : Bool} {v : Value} {ts : List Thunk} {A : Place → ARec}
  (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
  (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
  (hR : ∀ t ∈ ts, ∀ r, KeyLook w t r → ARec.Rep w r (A r))
include hxb hpin hv hR

/-- **No run** when not `run.every`. -/
theorem keyed_list_none (hE : keysEvery w.ctx.prog (repOf A) ts = false) :
    (∀ o, ¬ StepOut w ⟨Φ, x⟩ o) ∧ ∀ ρ, ¬ ∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
  have h1 := (keys_rep hxb hpin hv hR).1
  refine ⟨fun o ⟨M, rs, hA, hV⟩ => ?_, fun ρ ⟨M, rs, o, hA, hV, _⟩ => ?_⟩ <;>
  · have := h1.mp ⟨M, rs, o, hA, hV⟩
    rw [hE] at this
    cases this

/-- **The reads**: the list and the places `KeyReadAt` an element, when `run.every`. -/
theorem keyed_list_reads (ρ : Place) :
    (∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      keysEvery w.ctx.prog (repOf A) ts = true ∧ (ρ = ⟨Φ, l⟩ ∨ ∃ t ∈ ts, KeyReadAt w t ρ) := by
  rw [keys_reads hxb hpin hv ρ, keysEvery_iff hR]

/-- **A `present` source** exactly when `run.every` and `run.any_top`. -/
theorem keyed_list_present :
    (∃ o, StepOut w ⟨Φ, x⟩ o ∧ o.HasPresent) ↔
      keysEvery w.ctx.prog (repOf A) ts = true ∧ keysAnyTop w.ctx.prog (repOf A) ts = true := by
  have h := (keys_rep hxb hpin hv hR).2.1
  constructor
  · rintro ⟨o, ⟨M, rs, hA, hV⟩, hp⟩
    exact h.mp ⟨o, ⟨M, rs, hA, hV⟩, hp⟩
  · intro h'
    obtain ⟨o, ⟨M, rs, hA, hV⟩, hp⟩ := h.mpr h'
    exact ⟨o, ⟨M, rs, hA, hV⟩, hp⟩

/-- **The outcomes** when `run.every` and not `run.any_top`: the violations read when
`run.any_violation`, and the outcomes of the rows `keyed_values` enumerates. -/
theorem keyed_list_rows (hT : keysAnyTop w.ctx.prog (repOf A) ts = false) (o : Outcome) :
    StepOut w ⟨Φ, x⟩ o ↔
      (keysAnyViolation w.ctx.prog (repOf A) ts = true ∧ StepOut w ⟨Φ, x⟩ o ∧ o.NoValue) ∨
        KOut w.ctx Φ b (repOf A) ts o := by
  obtain ⟨-, -, h3⟩ := keys_rep hxb hpin hv hR
  obtain ⟨hviol, hrows⟩ := h3 hT
  have hout := keys_outcomes hxb hpin hv o
  constructor
  · rintro ⟨M, rs, hA, hV⟩
    obtain ⟨rk, os, hK, ho⟩ := hout.mp ⟨M, rs, hA, hV⟩
    rcases AbsStep.strict_split ho with ⟨vs, rfl, hf⟩ | ⟨hn, ⟨y, hy, hyn⟩, -⟩
    · obtain ⟨rows, hr, rfl⟩ := keysW_vals hK vs rfl
      exact Or.inr ((hrows o).mp ⟨rows, hr, hf⟩)
    · exact Or.inl ⟨(hviol.mp ⟨rk, os, hK, y, hy, hyn⟩).2, ⟨M, rs, hA, hV⟩, hn⟩
  · rintro (⟨-, h, -⟩ | h)
    · exact h
    · obtain ⟨rows, hr, hf⟩ := (hrows o).mpr h
      obtain ⟨rk, hK⟩ := keysW_of_rows hr
      obtain ⟨M, rs, hA, hV⟩ := hout.mpr ⟨rk, _, hK, by rw [(strictLike_strict [] _).vals]; exact hf⟩
      exact ⟨M, rs, hA, hV⟩

/-- **The final violation** (`final_rep`) is exact for the violations of the abstract step when
`run.every`, `run.any_violation` and not `run.any_top`. -/
theorem keyed_final_exact (hE : keysEvery w.ctx.prog (repOf A) ts = true)
    (hT : keysAnyTop w.ctx.prog (repOf A) ts = false)
    (hV : keysAnyViolation w.ctx.prog (repOf A) ts = true) :
    Exact (Clo (fun o => StepOut w ⟨Φ, x⟩ o ∧ o.NoValue)) (.plain true AParts.empty) := by
  obtain ⟨-, -, h3⟩ := keys_rep hxb hpin hv hR
  have hnp : ∀ o, StepOut w ⟨Φ, x⟩ o → ¬ o.HasPresent := fun o ho hp => by
    have := ((keyed_list_present hxb hpin hv hR).mp ⟨o, ho, hp⟩).2
    rw [hT] at this
    cases this
  have hnv : ∀ v, ¬ (StepOut w ⟨Φ, x⟩ (.val v) ∧ (Outcome.val v).NoValue) := fun v h => h.2 v rfl
  refine mkPlain ?_ (fun v _ => hnv v) ⟨fun _ => rfl, fun _ => ?_⟩ ?_ ?_ ?_ ?_ ?_
  · rintro (⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, -, hr⟩)
    · exact hnp o ho.1 hp
    · rcases hr with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩
      · exact hnv u h₁
      · exact hnv u h₂
  · obtain ⟨rk, os, hK, y, hy, hyn⟩ := ((h3 hT).1).mpr ⟨hE, hV⟩
    have hall : ¬ os.all Outcome.IsVal = true := by
      intro hall
      have := List.all_eq_true.mp hall y hy
      cases y with
      | val u => exact hyn u rfl
      | violation => simp [Outcome.IsVal] at this
    obtain ⟨o, ho, hn, -⟩ := strict_noVal (f := keyedOut w.ctx Φ b) hall
    obtain ⟨M, rs, hA, hV'⟩ := (keys_outcomes hxb hpin hv o).mpr ⟨rk, os, hK, ho⟩
    exact ⟨o, ⟨⟨M, rs, hA, hV'⟩, hn⟩, hn⟩
  · intro u _
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    exact hnv u
  · intro u hu
    simp [AParts.empty] at hu
  · intro j
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    exact hnv _
  · intro u _ _ _
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    exact hnv u
  · intro u hu
    simp [AParts.empty] at hu

end List

end Lemma.Link.QueryLists
