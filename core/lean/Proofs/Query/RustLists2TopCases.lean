module

public import Proofs.Query.RustAStepSpec
public import Proofs.QueryRecordElems

/-! Part C8 of goal 5: **the `Top` cases of `AStepSets`**.

`AStepSets` (RustAStepSpec.lean, part C7c) has a case for a pick from a list place that may still
change for `first`/`last` (`TopPick`), for `lookup` (`TopLookup`, run 3) and for `unique`/`index`
(`TopKeys`, run 4). The Rust (`astep/lists.rs`) gives:

- `lookup` over a table rep that is `Top`: the rep `top_rep()` (`topR`); the case `TopLookup`.
  `topR_inst`: outside `TopPick` and `TopLookup`, when a run of `AStep` at the place gives an
  instance, no `AStepSets` holds of `topR`.
- `unique`/`index` over a list rep that is `Top`: the reads `[⟨Φ, l⟩]`; the case `TopKeys`.
  `keyed_top_reads`: outside `TopPick` and `TopKeys`, when a valid run of `AStep` at the place reads
  another place, no `AStepSets` holds of these reads. -/

@[expose] public section

open Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.QueryAStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Decide

theorem not_topPick_of {w : World} {π : Place} {l : Expr}
    (hx : ∀ first l', π.expr ≠ endX first l') : ¬ TopPick w π l := by
  rintro ⟨⟨first, he⟩, -⟩
  exact hx first l he

/-- Outside the cases `TopPick` and `TopLookup`, no `AStepSets` holds of `topR` when a run gives an
instance. -/
theorem topR_inst {w : World} {π : Place} {rds : List Place} {j : Instance}
    (hx : ∀ first l', π.expr ≠ endX first l') (hl : ∀ tb, ¬ TopLookup w π tb)
    (hs : StepOut w π (.val (.inst j))) (hg : ¬ GivenOut w π (.val (.inst j))) :
    ¬ AStepSets w π topR rds := by
  rintro (⟨S, hC, -, hS, -⟩ | ⟨l, ht, -⟩ | ⟨tb, ht, -⟩ | ⟨l, -, hC, -⟩)
  · rcases hS _ hs with h | h
    · have := (hC.insts j).mp (Or.inl h)
      simp [topR, AParts.empty, ARep.parts] at this
    · exact hg h
  · exact not_topPick_of hx ht
  · exact hl tb ht
  · have := (hC.insts j).mp (Or.inl hs)
    simp [topR, AParts.empty, ARep.parts] at this

/-- Outside `TopPick` and `TopKeys`: no `AStepSets` holds of the reads `[⟨π.frame, l⟩]` when a
valid run reads another place. -/
theorem keyed_top_reads {w : World} {π : Place} {C : ARep} {l : Expr} {M : Memo} {rs : List Place}
    {o : Outcome} {ρ : Place}
    (hx : ∀ first l', π.expr ≠ endX first l') (hk : ∀ l', ¬ TopKeys w π l')
    (hrun : AStepOwn w M π rs o) (hV : Valid w M rs) (hρ : ρ ∈ rs) (hne : ρ ≠ ⟨π.frame, l⟩) :
    ¬ AStepSets w π C [⟨π.frame, l⟩] := by
  rintro (⟨S, -, -, -, hr⟩ | ⟨l', ht, -⟩ | ⟨tb, -, -, hr⟩ | ⟨l', ht, -⟩)
  · have := (hr ρ).mpr ⟨M, rs, o, hrun, hV, hρ⟩
    simp only [List.mem_singleton] at this
    exact hne this
  · exact not_topPick_of hx ht
  · have := (hr ρ).mpr ⟨M, rs, o, hrun, hV, hρ⟩
    simp only [List.mem_singleton] at this
    exact hne this
  · exact hk l' ht

/-- A value of `unique` or `index`: a boolean (rigid) or a table (list-like). -/
theorem keyed_stepOut_val {w : World} {Φ : Frame} {x l : Expr} (hx : x = .unique l ∨ x = .index l)
    {v : Value} (h : StepOut w ⟨Φ, x⟩ (.val v)) : v.Rigid ∨ v.IsListLike := by
  obtain ⟨M, rs, hA, hV⟩ := h
  obtain ⟨b, hxb⟩ : ∃ b, (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true) := by
    rcases hx with h | h
    · exact ⟨false, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨true, Or.inr ⟨h, rfl⟩⟩
  rcases keyRun_of hxb hA hV with ⟨v', ts, rk, os, -, -, -, ho, -⟩ | ⟨-, hn⟩
  · rcases Family.strict_cases ho with ⟨vs, -, hf⟩ | hn
    · rcases QueryDepthW.TS.keyedOut_val hf with ⟨-, y, rfl⟩ | ⟨-, rows, rfl⟩
      · exact Or.inl (Value.Rigid.scalar (by simp [view]))
      · exact Or.inr ⟨_, rfl⟩
    · exact absurd rfl (hn v)
  · exact absurd rfl (hn v)

/-- **`unique`/`index` over a list place that may be present** (`keyed` when the list rep is
`Top`): `topR`, reading the list, is the case `TopKeys` of `AStepSets`. -/
theorem keyed_top_sets {w : World} {Φ : Frame} {x l : Expr} (hx : x = .unique l ∨ x = .index l)
    (hm : MayBePresent w ⟨Φ, l⟩) {rds : List Place} (hr : ∀ ρ, ρ ∈ rds ↔ ρ = ⟨Φ, l⟩) :
    AStepSets w ⟨Φ, x⟩ topR rds := by
  refine Or.inr (Or.inr (Or.inr ⟨l, ⟨hx, hm⟩, ?_, hr⟩))
  have hrun : ∃ o, StepOut w ⟨Φ, x⟩ o ∧ o.HasPresent := by
    obtain ⟨p, hp, hpp⟩ := hm
    have hlx : listOf? x = some l := by rcases hx with rfl | rfl <;> rfl
    refine ⟨p, ⟨setM (fun _ => none) ⟨Φ, l⟩ p, [⟨Φ, l⟩], ?_, valid_set (valid_nil _) hp⟩, hpp⟩
    refine AStep.step (step_none hlx (setM_at _ _ _) (present_noValue hpp))
      (listOp_notElement hlx) ?_ (depth_noValue (present_noValue hpp) _)
    intro l' b' hb
    rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at hb
  refine mkTop (Or.inl hrun) rfl (fun j => ?_) (fun v hv hl _ => ?_) (fun v hv => by
    simp [AParts.empty] at hv)
  · simp only [AParts.empty, List.not_mem_nil, iff_false]
    intro h
    rcases keyed_stepOut_val hx h with h | h
    · exact not_rigid_inst' j h
    · exact inst_not_listLike j h
  · simp only [AParts.empty, List.not_mem_nil, iff_false]
    intro h
    rcases keyed_stepOut_val hx h with h | h
    · exact hv h
    · exact hl h

end Lemma.Link.QueryLists
