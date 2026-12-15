module

public import Proofs.Query.RustAStepDet
public import Proofs.QueryRecord

/-! sl-run-19, job 4: **the member places of a finished `name` or `project` have ids** (for RD's
`FormCover`). A run of `abstract_step` that ends `Ok` gives `StepDone w π gs` (`AbstractStepSpecA`,
`AbstractStepSpecG`). At a projection that is `ProjectDone`: the operand and every member place of
an instance it may give are places given (`gs`). At a name the search misses no place, so the
member place that its root needs is given (`stepRes_name_root`). Every place given has an id in the
heap the run starts from (`ReadRepsRep`), so the frames `form_set` interns at `name` and `project`
are held in that heap and in every heap that extends it (`formFrames_held`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Link.QueryLists Lemma.Ir.Record
open Classical

/-- The parts of a member place. -/
theorem memberPlace_some {P : Program} {l : Nat} {j : Instance} {σ : Place}
    (h : memberPlace P l j = some σ) : ∃ D, P.definitions[j.definition]? = some D ∧
      ∃ m, D.member l = some m ∧ σ = ⟨j.frame l, m.expr⟩ := by
  unfold memberPlace at h
  cases hD : P.definitions[j.definition]? with
  | none => simp [hD] at h
  | some D =>
    cases hm : D.member l with
    | none => simp [hD, hm] at h
    | some m =>
      simp only [hD, hm, Option.bind_some, Option.map_some, Option.some.injEq] at h
      exact ⟨D, rfl, m, hm, h.symm⟩

/-- The root of the search at a name needs the place of the member. -/
theorem stepRes_name_root {c : Ctx} {Φ : Ir.Frame} {l : Nat} {σ : Place}
    (hσ : memberPlace c.prog l Φ.instance = some σ) :
    stepRes c ⟨Φ, .name l⟩ [] = .need σ := by
  obtain ⟨D, hD, m, hm, rfl⟩ := memberPlace_some hσ
  unfold stepRes
  have hex : ∃ x : Memo × List Place × Outcome, ExtOf [] x.1 ∧ Step c x.1 ⟨Φ, .name l⟩ x.2.1 x.2.2 ∧
      x.2.2.DimBounded :=
    ⟨(fun _ => some (.val (.bool true)), [⟨Φ.instance.frame l, m.expr⟩], .val (.bool true)),
      fun _ _ h => by simp [Memo.ofEntries] at h, .name hD hm rfl, trivial⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, hs, -⟩ := Classical.choose_spec hex
  generalize Classical.choose hex = x at hs ⊢
  obtain ⟨M, rs, o⟩ := x
  cases hs with
  | «name» hD' hm' _ =>
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    simp [firstMissing, Memo.ofEntries]

/-- A place of `gs` has an id in the heap of `ReadRepsRep`. -/
theorem readRepsRep_placeRep {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    (h : ReadRepsRep nodes heap rr gs R) {ρ : Place} (hρ : ρ ∈ gs) :
    ∃ p, PlaceRep nodes heap p ρ := by
  obtain ⟨p, -, hp⟩ := forall₂_mem_right' h.1.1 hρ
  exact ⟨p, hp⟩

/-- `memberPlace?` of the world is `memberPlace` of its program. -/
theorem memberPlace?_eq {w : World} {l : Nat} {j : Instance} :
    memberPlace? w l j = memberPlace w.ctx.prog l j := by
  cases h : w.ctx.prog.definitions[j.definition]? <;>
    simp [memberPlace?, memberOf?, memberPlace, h]

/-- **The member places of a finished name or projection are given** (`StepDone`): at a name, the
place of its member; at a projection, the place of the member of every instance the operand may
give. -/
theorem stepDone_members {w : World} {gs : List Place} {R : Place → ARec}
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) {Φ : Ir.Frame} {x : Expr}
    (hel : ¬ Place.IsElement ⟨Φ, x⟩) (hd : StepDone w ⟨Φ, x⟩ gs) :
    (∀ l σ, x = .name l → memberPlace? w l Φ.instance = some σ → σ ∈ gs) ∧
    (∀ e lab ds ty j σ, x = .project e lab ds ty → MayOut w ⟨Φ, e⟩ (.val (.inst j)) →
      memberPlace? w lab j = some σ → σ ∈ gs) := by
  have hn : ¬ AErrRule w gs R Φ x := fun h => hd R hA ⟨hel, h⟩
  refine ⟨fun l σ hx hσ => ?_, fun e lab ds ty j σ hx hj hσ => ?_⟩
  · subst hx
    have hroot : stepRes w.ctx ⟨Φ, .name l⟩ [] = .need σ := by
      apply stepRes_name_root
      rw [memberPlace?_eq] at hσ
      exact hσ
    by_contra hσg
    have hK : SK w.ctx R gs (modeOf (.name l)) ⟨Φ, .name l⟩ [] = .leaf (.miss σ) := by
      simp [SK, kindOf, nodeEntries, hroot, hσg]
    exact hn ⟨σ, [], ⟨.nil [], by rw [hK]; trivial⟩, hK⟩
  · subst hx
    have hpd : ProjectDone w gs R Φ e lab ⟨Φ, .project e lab ds ty⟩ := Classical.not_not.mp hn
    exact hpd.2.2 σ ((mem_memberPlaces (hA _ hpd.2.1) lab σ).mpr (by
      rw [memberPlace?_eq] at hσ
      obtain ⟨D, hD, m, hm, rfl⟩ := memberPlace_some hσ
      exact ⟨j, D, m, hj, hD, hm, rfl⟩))

/-- **Job 4 (RD's `FormCover`): the frames `form_set` interns at a finished `name` or `project`
are held** in the heap the finishing run of `abstract_step` starts from (`ReadRepsRep` of the
places given `gs`, `StepDone` from its `Ok`), and so in every heap that extends it. At a name,
the frame of its member; at a projection, the frame of the member of every instance the operand
may give (the objects of `FormObjs.name`/`FormObjs.project`). -/
theorem formFrames_held {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rr : eval.query.astep.ReadReps} {w : World} {gs : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap rr gs R) (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) {Φ : Ir.Frame}
    {x : Expr} (hel : ¬ Place.IsElement ⟨Φ, x⟩) (hd : StepDone w ⟨Φ, x⟩ gs) :
    (∀ l σ, x = .name l → memberPlace? w l Φ.instance = some σ →
      ∃ p, PlaceRep nodes heap p σ ∧ ∃ i, RoomLedger.ObjRep nodes heap i (.frame (Φ.instance.frame l))) ∧
    (∀ e lab ds ty j σ, x = .project e lab ds ty → MayOut w ⟨Φ, e⟩ (.val (.inst j)) →
      memberPlace? w lab j = some σ →
      ∃ p, PlaceRep nodes heap p σ ∧ ∃ i, RoomLedger.ObjRep nodes heap i (.frame σ.frame)) := by
  obtain ⟨hN, hP⟩ := stepDone_members hA hel hd
  refine ⟨fun l σ hx hσ => ?_, fun e lab ds ty j σ hx hj hσ => ?_⟩
  · obtain ⟨p, hp⟩ := readRepsRep_placeRep hrr (hN l σ hx hσ)
    have hf : σ.frame = Φ.instance.frame l := by
      rw [memberPlace?_eq] at hσ
      obtain ⟨D, -, m, -, rfl⟩ := memberPlace_some hσ
      rfl
    exact ⟨p, hp, p.frame.val, by rw [← hf]; exact hp.1⟩
  · obtain ⟨p, hp⟩ := readRepsRep_placeRep hrr (hP e lab ds ty j σ hx hj hσ)
    exact ⟨p, hp, p.frame.val, hp.1⟩

end Lemma.Link.QueryAStep
