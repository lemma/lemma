module
public import Proofs.F1.PrimOut
public import Proofs.Steps.StepRaise
public import Proofs.Steps.KeyedBasics
public import Proofs.Math.LinkExact
public import Proofs.Steps.GivenCells
public import Proofs.Steps.GivenAccess
public import Proofs.Encode.Exprs
public import Proofs.CommonRust

/-! `num_of`, `size_out`, `size_place` and `size_places` of `engine/src/core/eval/units.rs`
(`Ir.numOf`, `Ir.sizeOut`, `Ir.sizePlaces`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

open Lemma.Ir.Execution

/-- Each magnitude read has the same value as the stored rational and
extends the existing allocation history. Other cells have no magnitude. -/
theorem magnitude_call {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize} {x : Value}
    (hv : ValueRep nodes heap v.val x) :
    ∃ r events, ArithmeticCall (fun slot => eval.cells.try_num_of slot heap v) r events ∧
      match numOf x with
      | none => r = none
      | some q => ∃ r', r = some r' ∧ Rational.Valid r' ∧ Rational.toQ r' = q := by
  cases hv with
  | num h hr hv hq | amt h hr hv hq _ =>
    obtain ⟨_,read⟩ := rational_checked heap hr hv
    refine ⟨_,_,read.map ?_ ?_,_,rfl,hv,hq⟩
    · intro M slot s t run
      simp [eval.cells.try_num_of,given_index_cell heap v _ h,run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
    · intro M slot s t reason run
      simp [eval.cells.try_num_of,given_index_cell heap v _ h,run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | bool h | text h _ _ | range h _ _ | list h _ _ | inst h _ | keyed h _ _ _ =>
    exact ⟨none,[],.pure (by intros; simp [eval.cells.try_num_of,given_index_cell heap v _ h]),rfl⟩

/-- The number that a value is. -/
theorem num_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize} {x : Value}
    (hv : ValueRep nodes heap v.val x) :
    eval.cells.num_of heap v ⦃ r =>
      match numOf x with
      | none => r = none
      | some q => ∃ r', r = some r' ∧ Rational.Valid r' ∧ Rational.toQ r' = q ⦄ := by
  obtain ⟨r,events,read,meaning⟩ := magnitude_call hv
  simp only [eval.cells.num_of,read.direct,uncurry,bind_ok,spec_ok]
  exact meaning

abbrev directSize := plan.occurrences.Direct.Insts.Lemma_irEvalUnitsSizeBuffer

/-- The size of a unit from the outcome of its row: at most three cells (the violation). -/
theorem size_out_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hW : WfProgram ctx.program)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : heap.cells.val.length + 4 ≤ Usize.max) {frame m u : Usize} {Φ : Frame} {ml ul : Nat}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ) (hm : NatRep m ml)
    (hu : NatRep u ul) {o : eval.outcome.Outcome} {o' : Outcome}
    (ho : OutcomeRep ctx.program.exprs.nodes.val heap o o') :
    eval.units.size_out directSize ctx heap frame m u o () ⦃ r =>
      ∃ out, r.1 = .Ok out ∧ Lists.Grew ctx.program.exprs.nodes.val heap r.2.1 3 ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2.1 out (sizeOut c Φ ml ul o') ⦄ := by
  unfold eval.units.size_out
  cases ho with
  | @val v x hv =>
    obtain ⟨r,_,read,hr⟩ := magnitude_call hv
    simp only [read.direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases hn : numOf x with
    | none =>
      rw [hn] at hr
      subst hr
      simp only [sizeOut, hn, spec_ok]
      exact ⟨_,rfl,(Lists.Grew.refl hwf).mono (by omega), trivial⟩
    | some q =>
      rw [hn] at hr
      obtain ⟨r', rfl, hrv, hrq⟩ := hr
      obtain ⟨z, hz, hzb⟩ := rationals_is_zero_ok hrv.wf
      obtain ⟨ng, hng, hngb⟩ := rationals_is_negative_ok hrv.wf
      simp only [hz, bind_ok]
      have hraise : ∀ (e : Prop), (e ↔ q ≤ 0) → e → eval.outcomes.raise ctx heap frame
          (eval.heap.Requirement.ScalePositive m u r') ⦃ o2 heap2 => Lists.Grew ctx.program.exprs.nodes.val heap heap2 3 ∧
            OutcomeRep ctx.program.exprs.nodes.val heap2 o2 (c.raise Φ (.scalePositive ml ul q)) ⦄ := by
        intro e _ _
        have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
            (eval.heap.Requirement.ScalePositive m u r') (.scalePositive ml ul q) := ⟨hm, hu, hrv, hrq⟩
        have := s1_raise hp hT rfl hwf hW.1 hroom hsm hfr hreq
          (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens])
        refine spec_mono this ?_
        intro ⟨o2, heap2⟩ ⟨h1, h2, h3, h4, h5⟩
        exact ⟨⟨h1, h2, h3, fun _ => h4⟩, h5⟩
      simp only [plan.occurrences.Direct.Insts.Lemma_irEvalUnitsSizeBuffer.raise_scale]
      by_cases hz' : z = true
      · simp only [hz', ↓reduceIte]
        have hq0 : q ≤ 0 := by have := hzb.mp hz'; rw [← hrq]; exact le_of_eq this
        obtain ⟨⟨o2,heap2⟩,raise,hg,hrep⟩ := spec_imp_exists (hraise (q ≤ 0) Iff.rfl hq0)
        simp only [raise,uncurry,bind_ok,spec_ok]
        simp only [sizeOut, hn, hq0, ↓reduceIte]
        exact ⟨_,rfl,hg, hrep⟩
      · simp only [hz', Bool.false_eq_true, ↓reduceIte, hng, bind_ok]
        by_cases hng' : ng = true
        · simp only [hng', ↓reduceIte]
          have hq0 : q ≤ 0 := by have := hngb.mp hng'; rw [← hrq]; exact le_of_lt this
          obtain ⟨⟨o2,heap2⟩,raise,hg,hrep⟩ := spec_imp_exists (hraise (q ≤ 0) Iff.rfl hq0)
          simp only [raise,uncurry,bind_ok,spec_ok]
          simp only [sizeOut, hn, hq0, ↓reduceIte]
          exact ⟨_,rfl,hg, hrep⟩
        · simp only [hng', Bool.false_eq_true, ↓reduceIte]
          simp only [spec_ok]
          have hq0 : ¬ q ≤ 0 := by
            intro h
            rcases lt_or_eq_of_le h with h | h
            · exact hng' (hngb.mpr (by rw [hrq]; exact h))
            · exact hz' (hzb.mpr (by rw [hrq]; exact h))
          simp only [sizeOut, hn, hq0, ↓reduceIte]
          exact ⟨_,rfl,(Lists.Grew.refl hwf).mono (by omega), OutcomeRep.val hv⟩
  | @violation vv ss hne hss =>
    simp only [sizeOut, spec_ok]
    exact ⟨_,rfl,(Lists.Grew.refl hwf).mono (by omega), .violation hne hss⟩

/-- The place that the Lean reads for the size of a unit in the instance that an outcome is. -/
def sizePlaceOf (n : Nat × Nat) (o : Outcome) : Option Place :=
  match o with
  | .val (.inst j) => some ⟨j.sizeFrame, .sizeOf n.1 n.2⟩
  | _ => none

theorem sizePlaces_eq (nl : List (Nat × Nat)) (os : List Outcome) :
    sizePlaces nl os = (nl.zip os).filterMap fun p => sizePlaceOf p.1 p.2 := by
  unfold sizePlaces sizePlaceOf
  rfl

/-- A place that may be none, and what the Lean reads. -/
def OptPlaceRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (r : Option eval.outcome.Place) (l : Option Place) : Prop :=
  match r, l with
  | none, none => True
  | some p, some q => PlaceRep nodes heap p q
  | _, _ => False

theorem value_not_inst {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Nat}
    {x : Value} (hx : ∀ I, x ≠ .inst I) (hv : ValueRep nodes heap v x) :
    ∃ c, heap.cells.val[v]? = some c ∧ ∀ i, c ≠ .Inst i := by
  cases hv with
  | bool h => exact ⟨_, h, by simp⟩
  | num h _ _ _ => exact ⟨_, h, by simp⟩
  | amt h _ _ _ _ => exact ⟨_, h, by simp⟩
  | text h _ _ => exact ⟨_, h, by simp⟩
  | range h _ _ => exact ⟨_, h, by simp⟩
  | list h _ _ => exact ⟨_, h, by simp⟩
  | inst h hj => exact absurd rfl (hx _)
  | keyed h _ _ _ => exact ⟨_, h, by simp⟩

theorem size_place_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) {nm : Usize × Usize} {nl : Nat × Nat}
    (hn : NatRep nm.1 nl.1 ∧ NatRep nm.2 nl.2)
    {o : eval.outcome.Outcome} {o' : Outcome}
    (ho : OutcomeRep ctx.program.exprs.nodes.val heap o o')
    (hex : (∃ I, o' = .val (.inst I)) → ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf nl.1 nl.2)) :
    ∃ place dst, eval.units.size_place plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer
      ctx heap nm o () = ok (.Ok place,dst,()) ∧ Lists.Grew ctx.program.exprs.nodes.val heap dst 1 ∧
      OptPlaceRep ctx.program.exprs.nodes.val dst place (sizePlaceOf nl o') := by
  obtain ⟨n1, n2⟩ := nm
  unfold eval.units.size_place
  cases ho with
  | @val v x hv =>
    simp only
    cases x with
    | inst I =>
      cases hv with
      | inst hc hj =>
        rw [given_instance_of_value heap v _ hc]
        simp only [bind_ok]
        obtain ⟨fr, heap1, hfr, hint, hrep⟩ := s1_make_frame hwf hroom _ I hj none none trivial
        simp only [
          plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,hfr,bind_ok,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]
        have hg : Lists.Grew ctx.program.exprs.nodes.val heap heap1 1 :=
          ⟨hint.1, hint.2.1, hint.2.2.2.1, fun hs => s1_small_of_interned hs hint trivial⟩
        have hex' := Lemma.Link.TableSpec.size_of_expr_rep hT hn.1 hn.2 (hex ⟨I, rfl⟩)
        obtain ⟨e,lookup,he⟩ := s1_spec_exists hex'
        rw [lookup,bind_ok]
        exact ⟨_,_,rfl,hg,hrep,he⟩
    | bool _ | num _ | amt _ _ | text _ | range _ _ | list _ | keyed _ =>
      obtain ⟨cc, hc, hnot⟩ := value_not_inst (by intro I h; cases h) hv
      rw [given_instance_of_value_other heap v cc hc hnot, bind_ok]
      exact ⟨none,heap,rfl,(Lists.Grew.refl hwf).mono (by omega), by simp [sizePlaceOf, OptPlaceRep]⟩
  | violation hne hss =>
    exact ⟨none,heap,rfl,(Lists.Grew.refl hwf).mono (by omega), trivial⟩

/-- The loop of `size_places`. -/
theorem sizePlaces_prefix (nl : List (Nat × Nat)) (os : List Outcome) (i : Nat)
    (hi : i < (nl.zip os).length) :
    ((nl.zip os).take (i + 1)).filterMap (fun p => sizePlaceOf p.1 p.2) =
      ((nl.zip os).take i).filterMap (fun p => sizePlaceOf p.1 p.2) ++
        (sizePlaceOf (nl.zip os)[i].1 (nl.zip os)[i].2).toList := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.filterMap_append]
  generalize (nl.zip os)[i] = e
  cases h : sizePlaceOf e.1 e.2 <;> simp [h]

theorem size_places_unroll {M : Type} (buf : eval.cells.FrameBuffer M)
    (p : ir.program.Program) (a : ir.annotations.Annotations) (t : eval.context.Tables)
    (r : eval.request.Request) (h : eval.heap.Heap) (names : Slice (Usize × Usize))
    (os : Slice eval.outcome.Outcome) (s : M) (pl : alloc.vec.Vec eval.outcome.Place) (i : Usize) :
    eval.units.try_size_places_loop buf p a t r h names os s pl i = (do
      let action ← eval.units.try_size_places_loop.body buf p a t r names os h s pl i
      match action with
      | .cont next => eval.units.try_size_places_loop buf p a t r next.1 names os next.2.1 next.2.2.1 next.2.2.2
      | .done z => ok z) := by
  unfold eval.units.try_size_places_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

end Lemma.Link.F1
