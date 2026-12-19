module

public import Proofs.Query.RustLists1EndSets
public import Proofs.Query.RustLists1EwAbs

/-! The abstract side of `body_operator` of
`astep/lists.rs` over a list place that is not `Top`.

- `ListBody`: the operators of `over_list` (`filter`, `sort`, `sum`, `product`, `find`, `any`,
  `all`); `map` is searched.
- `bodyOp_inv`: a run of a body operator reads a list place that may be a list, or gives the
  violation of the list and reads the list alone.
- `NoneOut`: the violations of the list place. `mayViolation_iff`: the rep may be a violation
  exactly when the place may; `noneOut_exact`: under the pinned premise the final violation is
  exact for them.
- **`body_noList`**: over a list place with no list, the outcomes of a body operator are the
  violations of the list, and it reads the list alone, exactly when it has one.
- **`pinned_lists`**: under the pinned premise (at most one outcome) and with lists that differ,
  the lists of the rep are none, or one list to which the place is pinned, and then the place is
  no violation.
- **`map_wit_exact`**, **`map_wit_reads`**: over a list place that is not `Top`, the search of
  `map` in the mode `Pass` gives the outcomes and the reads of the abstract step. -/

@[expose] public section

open Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Ir.Decide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Classical

variable {w : Late.World}

/-! ## The operators -/

/-- The list operators with a body that `over_list` runs over each list: all but `map`. -/
def ListBody (x l e : Expr) : Prop := EwX x l e ∨ x = .find l e ∨ x = .any l e ∨ x = .all l e

theorem listBody_bodyOp {x l e : Expr} (h : ListBody x l e) : x.bodyOp? = some (l, e) := by
  rcases h with (rfl | ⟨d, rfl⟩ | ⟨ty, rfl⟩ | rfl) | rfl | rfl | rfl <;> rfl

/-- A body operator is `map` or one of `ListBody`. -/
theorem bodyOp_cases {x l e : Expr} (h : x.bodyOp? = some (l, e)) : x = .map l e ∨ ListBody x l e := by
  cases x <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [ListBody, EwX]

theorem bodyOp_listOf {x l e : Expr} (h : x.bodyOp? = some (l, e)) : listOf? x = some l := by
  cases x <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    (obtain ⟨rfl, rfl⟩ := h; rfl)

theorem listBody_ne_map {x l e : Expr} (h : ListBody x l e) (l' b' : Expr) : x ≠ .map l' b' := by
  rcases h with (rfl | ⟨d, rfl⟩ | ⟨ty, rfl⟩ | rfl) | rfl | rfl | rfl <;> simp

/-- **A run of a body operator** reads a list place that may be a list, or gives the violation of
the list and reads the list alone. -/
theorem bodyOp_inv {M : Memo} {Φ : Ir.Frame} {x l e : Expr} {rs : List Place} {o : Outcome}
    (hx : x.bodyOp? = some (l, e)) (hA : Late.AStep w M ⟨Φ, x⟩ rs o) (hV : Valid w M rs) :
    (∃ v ts, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts) ∨
      (o.NoValue ∧ Late.MayOut w ⟨Φ, l⟩ o ∧ rs = [⟨Φ, l⟩]) := by
  cases hA with
  | step hs _ _ =>
    cases x <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hx <;>
      obtain ⟨rfl, rfl⟩ := hx <;> cases hs <;>
      first
      | exact Or.inl ⟨_, _, hV _ List.mem_cons_self _ (by assumption), by assumption⟩
      | exact Or.inr ⟨by assumption, hV _ List.mem_cons_self _ (by assumption), rfl⟩
  | supplied => simp [Expr.bodyOp?] at hx
  | openReads => simp [Expr.bodyOp?] at hx
  | member => simp [Expr.bodyOp?] at hx
  | head => simp [Expr.bodyOp?] at hx
  | tail => simp [Expr.bodyOp?] at hx
  | found hl' hv' =>
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact Or.inl ⟨_, _, hl', hv'⟩
  | keys hk => rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Expr.bodyOp?] at hx

/-- The run of a body operator that passes a violation of the list on. -/
theorem bodyOp_none_run {Φ : Ir.Frame} {x l e : Expr} {y : Outcome} (hx : x.bodyOp? = some (l, e))
    (hy : Late.MayOut w ⟨Φ, l⟩ y) (hn : y.NoValue) (hch : ¬ w.Changes ⟨Φ, l⟩) :
    Late.AStep w (setM (fun _ => none) ⟨Φ, l⟩ y) ⟨Φ, x⟩ [⟨Φ, l⟩] y ∧
      Valid w (setM (fun _ => none) ⟨Φ, l⟩ y) [⟨Φ, l⟩] :=
  ⟨Late.AStep.step (step_none (bodyOp_listOf hx) (setM_at _ _ _) hn)
      (listOp_notElement (bodyOp_listOf hx)) (notChanges_of hx hch) (fun y hy hc => by
        obtain rfl : l = y := by cases x <;> simp_all [Expr.through?, Expr.bodyOp?]
        exact absurd hc.2 hch),
    valid_set (valid_nil _) hy⟩

/-! ## The violations of the list -/

/-- The violations of a place. -/
def NoneOut (w : Late.World) (ρ : Place) (o : Outcome) : Prop := Late.MayOut w ρ o ∧ o.NoValue

/-- The rep of a place that is not `Top` may be a violation exactly when the place may. -/
theorem mayViolation_iff {ρ : Place} {a : ARec} (hA : Late.ARec.Rep w ρ a) (hnt : ¬ Late.MayBePresent w ρ) :
    a.rep.mayViolation = true ↔ ∃ o, NoneOut w ρ o := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · exact absurd (hA.top.mp ⟨p, hr⟩) hnt
  · simp only [ARep.mayViolation, Bool.false_eq_true, false_iff]
    rintro ⟨o, ho, hn⟩
    have := ((hA.single r hr).2 o).mp ho
    exact hn r this
  · simp only [ARep.mayViolation]
    exact ((hA.plain f p hr).2).symm

/-- The rep of the final violation is exact for the violations of a place that is not `Top`, may be
one, and has at most one outcome. -/
theorem noneOut_exact {ρ : Place} (hnt : ¬ Late.MayBePresent w ρ)
    (hpu : ∀ o o', Late.MayOut w ρ o → Late.MayOut w ρ o' → o = o') (hs : ∃ o, NoneOut w ρ o) :
    Exact (Clo (NoneOut w ρ)) (.plain true AParts.empty) := by
  have hnv : ∀ v, ¬ NoneOut w ρ (.val v) := fun v h => h.2 v rfl
  refine mkPlain ?_ (fun v _ => hnv v) ⟨fun _ => rfl, fun _ => ?_⟩ ?_ ?_ ?_ ?_ ?_
  · rintro (⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, hne, -⟩)
    · exact hnt ⟨o, ho.1, hp⟩
    · exact hne (hpu o₁ o₂ h₁.1 h₂.1)
  · obtain ⟨o, ho⟩ := hs
    exact ⟨o, ho, ho.2⟩
  · intro v _
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    exact hnv v
  · intro v hv
    simp [AParts.empty] at hv
  · intro j
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    exact hnv _
  · intro v _ _ _
    simp only [AParts.empty, List.not_mem_nil, iff_false]
    exact hnv v
  · intro v hv
    simp [AParts.empty] at hv

/-- **Over a list place with no list** (not `Top`), a body operator gives the violations of the
list, and reads the list alone, exactly when it has one. -/
theorem body_noList {Φ : Ir.Frame} {x l e : Expr} {a : ARec} (hx : x.bodyOp? = some (l, e))
    (hA : Late.ARec.Rep w ⟨Φ, l⟩ a) (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩) (hnl : repLists a.rep = [])
    (hch : ¬ w.Changes ⟨Φ, l⟩) :
    (∀ o, StepOut w ⟨Φ, x⟩ o ↔ NoneOut w ⟨Φ, l⟩ o) ∧
    ∀ ρ, (∃ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      (∃ o, NoneOut w ⟨Φ, l⟩ o) ∧ ρ = ⟨Φ, l⟩ := by
  have inv : ∀ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o → Valid w M rs →
      NoneOut w ⟨Φ, l⟩ o ∧ rs = [⟨Φ, l⟩] := by
    intro M rs o hA' hV
    rcases bodyOp_inv hx hA' hV with ⟨v, ts, hv, hts⟩ | ⟨hn, ho, hrs⟩
    · have := (mem_repLists hA hnt v).mpr ⟨⟨ts, hts⟩, hv⟩
      rw [hnl] at this
      cases this
    · exact ⟨⟨ho, hn⟩, hrs⟩
  refine ⟨fun o => ⟨?_, ?_⟩, fun ρ => ⟨?_, ?_⟩⟩
  · rintro ⟨M, rs, hA', hV⟩
    exact (inv M rs o hA' hV).1
  · rintro ⟨ho, hn⟩
    obtain ⟨h1, h2⟩ := bodyOp_none_run hx ho hn hch
    exact ⟨_, _, h1, h2⟩
  · rintro ⟨M, rs, o, hA', hV, hρ⟩
    obtain ⟨h1, rfl⟩ := inv M rs o hA' hV
    exact ⟨⟨o, h1⟩, List.mem_singleton.mp hρ⟩
  · rintro ⟨⟨o, ho, hn⟩, rfl⟩
    obtain ⟨h1, h2⟩ := bodyOp_none_run hx ho hn hch
    exact ⟨_, _, _, h1, h2, List.mem_singleton_self _⟩

/-- **The lists of a pinned rep**: a place that is not `Top` and has at most one outcome, with
lists that differ, has no list in its rep, or one list to which it is pinned and then no
violation. -/
theorem pinned_lists {ρ : Place} {a : ARec} (hA : Late.ARec.Rep w ρ a) (hnt : ¬ Late.MayBePresent w ρ)
    (hpu : ∀ o o', Late.MayOut w ρ o → Late.MayOut w ρ o' → o = o') (hnd : (repLists a.rep).Nodup) :
    repLists a.rep = [] ∨ ∃ v ts, repLists a.rep = [v] ∧ v.asList? = some ts ∧
      (∀ o, Late.MayOut w ρ o ↔ o = .val v) ∧ ∀ o, ¬ NoneOut w ρ o := by
  rcases hvs : repLists a.rep with _ | ⟨v, tl⟩
  · exact Or.inl rfl
  · right
    have hv : v ∈ repLists a.rep := by rw [hvs]; exact List.mem_cons_self
    obtain ⟨⟨ts, hts⟩, hm⟩ := (mem_repLists hA hnt v).mp hv
    have hpin : ∀ o, Late.MayOut w ρ o ↔ o = .val v := fun o =>
      ⟨fun ho => hpu o _ ho hm, fun h => h ▸ hm⟩
    have htl : tl = [] := by
      rcases tl with _ | ⟨u, tl'⟩
      · rfl
      · exfalso
        have hu : u ∈ repLists a.rep := by rw [hvs]; simp
        have hmu := ((mem_repLists hA hnt u).mp hu).2
        have huv : u = v := by
          have := (hpin _).mp hmu
          cases this
          rfl
        rw [hvs] at hnd
        subst huv
        exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
    subst htl
    exact ⟨v, ts, rfl, hts, hpin, fun o ho => ho.2 v ((hpin o).mp ho.1)⟩

/-! ## `map` -/

section Map

variable {R : Place → ARec} {Φ : Ir.Frame} {l b : Expr}

theorem map_notElement : ¬ (⟨Φ, .map l b⟩ : Place).IsElement := listOp_notElement rfl

/-- The run of `map` over a list of the list place. -/
theorem map_run {v : Value} {ts : List Thunk} (hl : Late.MayOut w ⟨Φ, l⟩ (.val v))
    (hv : v.asList? = some ts) (hch : ¬ w.Changes ⟨Φ, l⟩) :
    Late.AStep w (setM (fun _ => none) ⟨Φ, l⟩ (.val v)) ⟨Φ, .map l b⟩ [⟨Φ, l⟩]
        (.val (.list (ts.mapIdx fun j t => Thunk.pending b (Φ.extend (.map l b) t (j + 1))))) ∧
      Valid w (setM (fun _ => none) ⟨Φ, l⟩ (.val v)) [⟨Φ, l⟩] :=
  ⟨Late.AStep.step (Step.map (setM_at _ _ _) hv) map_notElement (notChanges_of rfl hch),
    valid_set (valid_nil _) hl⟩

/-- A step of `map` over witnesses of the list place has a run of the abstract step that reads the
list alone and gives an outcome of its class. -/
theorem map_wit_real (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) (hch : ¬ w.Changes ⟨Φ, l⟩)
    {M' : Memo} {rs : List Place} {o : Outcome} (hW : WitMemo w.ctx R .pass rs M')
    (hs : Step w.ctx M' ⟨Φ, .map l b⟩ rs o) :
    rs = [⟨Φ, l⟩] ∧ ∃ M o', Late.AStep w M ⟨Φ, .map l b⟩ [⟨Φ, l⟩] o' ∧ Valid w M [⟨Φ, l⟩] ∧
      WCov o o' := by
  cases hs with
  | map hM hv =>
    obtain ⟨x, hx, -, he⟩ := real_of_witness hA w.ctx .pass (hW _ List.mem_cons_self _ hM)
    cases he (Or.inl ⟨_, rfl⟩)
    obtain ⟨h1, h2⟩ := map_run hx hv hch
    exact ⟨rfl, _, _, h1, h2, WCov.same⟩
  | mapNone hM hn =>
    obtain ⟨x, hx, hc, -⟩ := real_of_witness hA w.ctx .pass (hW _ List.mem_cons_self _ hM)
    have hxn : x.NoValue := by
      cases hc with
      | same => exact hn
      | present _ hp => exact present_noValue hp
      | final _ _ h _ => exact h
    obtain ⟨h1, h2⟩ := bodyOp_none_run (x := .map l b) rfl hx hxn hch
    exact ⟨rfl, _, _, h1, h2, hc⟩

/-- A run of the abstract step of `map` over a list place that is not `Top` is a step over
witnesses that reads the list alone and gives an outcome of its class. -/
theorem map_real_wit (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩)
    {M : Memo} {rs : List Place} {o : Outcome} (h : Late.AStep w M ⟨Φ, .map l b⟩ rs o)
    (hV : Valid w M rs) :
    rs = [⟨Φ, l⟩] ∧ ∃ o', WitOut w R .pass ⟨Φ, .map l b⟩ o' ∧ WCov o o' ∧
      WitRead w R .pass ⟨Φ, .map l b⟩ ⟨Φ, l⟩ := by
  have hR : ∀ ρ ∈ [(⟨Φ, l⟩ : Place)], Late.ARec.Rep w ρ (R ρ) := fun ρ hρ => by
    cases List.mem_singleton.mp hρ
    exact hA
  cases h with
  | step hs _ _ =>
    cases hs with
    | map hM hv =>
      have hx : Late.MayOut w ⟨Φ, l⟩ (.val _) := hV _ List.mem_cons_self _ hM
      have hy := list_witness w.ctx ⟨Φ, l⟩ ((mem_repLists hA hnt _).mpr ⟨⟨_, hv⟩, hx⟩)
      have hs' : Step w.ctx (setM (fun _ => none) ⟨Φ, l⟩ (.val _)) ⟨Φ, .map l b⟩ [⟨Φ, l⟩] _ :=
        Step.map (setM_at _ _ _) hv
      exact ⟨rfl, _, ⟨map_notElement, _, _, witMemo_one hy, hR, hs'⟩, WCov.same,
        ⟨map_notElement, _, _, _, witMemo_one hy, hR, hs', List.mem_singleton_self _⟩⟩
    | mapNone hM hn =>
      have hx : Late.MayOut w ⟨Φ, l⟩ o := hV _ List.mem_cons_self _ hM
      obtain ⟨y, hy, hc, -⟩ := witness_cover hA hx .pass (fun h => by cases h) w.ctx
      have hyn : y.NoValue := by
        cases hc with
        | same => exact hn
        | present _ hp => exact present_noValue hp
        | final _ _ h _ => exact h
      have hs' : Step w.ctx (setM (fun _ => none) ⟨Φ, l⟩ y) ⟨Φ, .map l b⟩ [⟨Φ, l⟩] y :=
        Step.mapNone (setM_at _ _ _) hyn
      exact ⟨rfl, y, ⟨map_notElement, _, _, witMemo_one hy, hR, hs'⟩, hc,
        ⟨map_notElement, _, _, _, witMemo_one hy, hR, hs', List.mem_singleton_self _⟩⟩
  | keys hk => rcases hk with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- **`map` over a list place that is not `Top`**: a rep exact for the closure of `T` joined with
what the search in the mode `Pass` gathers is exact for the closure of `T` joined with the
outcomes of the abstract step. -/
theorem map_wit_exact (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩)
    (hch : ¬ w.Changes ⟨Φ, l⟩) {T : Outcome → Prop} {a : ARep}
    (ha : Exact (Clo (Union T (WitOut w R .pass ⟨Φ, .map l b⟩))) a) :
    Exact (Clo (Union T (StepOut w ⟨Φ, .map l b⟩))) a := by
  refine exact_transfer ha ?_ ?_
  · rintro o (hT | ⟨-, M', rs, hW, -, hs⟩)
    · exact ⟨o, Or.inl hT, WCov.same⟩
    · obtain ⟨-, M, o', h1, h2, hc⟩ := map_wit_real hA hch hW hs
      exact ⟨o', Or.inr ⟨M, _, h1, h2⟩, hc⟩
  · rintro o (hT | ⟨M, rs, h1, hV⟩)
    · exact ⟨o, Or.inl hT, WCov.same⟩
    · obtain ⟨-, o', h, hc, -⟩ := map_real_wit (R := R) hA hnt h1 hV
      exact ⟨o', Or.inr h, hc⟩

/-- **The reads of the search of `map`** over a list place that is not `Top` are those of the
abstract step. -/
theorem map_wit_reads (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩)
    (hch : ¬ w.Changes ⟨Φ, l⟩) (ρ : Place) :
    WitRead w R .pass ⟨Φ, .map l b⟩ ρ ↔
      ∃ M rs o, Late.AStep w M ⟨Φ, .map l b⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
  constructor
  · rintro ⟨-, M', rs, o, hW, -, hs, hρ⟩
    obtain ⟨rfl, M, o', h1, h2, -⟩ := map_wit_real hA hch hW hs
    exact ⟨M, _, o', h1, h2, hρ⟩
  · rintro ⟨M, rs, o, h1, hV, hρ⟩
    obtain ⟨rfl, -, -, -, h⟩ := map_real_wit (R := R) hA hnt h1 hV
    cases List.mem_singleton.mp hρ
    exact h

end Map

end Lemma.Link.QueryLists
