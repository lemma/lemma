module
public import Proofs.Steps.StepBinder
public import Proofs.Steps.GivenContext

/-! Package S1: the rule of `name` (`StepRefines.nameBinder`, the name half): the outcome of the
member's place in the frame of the instance. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- What `pass` gives. -/
def S1PassPost (nodes : List ir.program.Node) (cells : List eval.heap.Cell) (M : Memo)
    (p : eval.outcome.Place) (πp : Place) : eval.outcome.Stepped → Prop
  | .Need q => q = p ∧ M πp = none
  | .Done rs o => ∃ o', rs.val = [p] ∧ M πp = some o' ∧ OutcomeRep nodes cells o o'

theorem s1_pass_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : MemoRep nodes heap.cells.val memo es) {p : eval.outcome.Place}
    {πp : Place} (hp : PlaceRep nodes heap.cells.val p πp) :
    eval.reads.pass memo p ⦃ s => S1PassPost nodes heap.cells.val (Memo.ofEntries es) p πp s ⦄ := by
  unfold eval.reads.pass
  obtain ⟨r, hr, hrr⟩ := s1_spec_exists (s1_get_spec hwf hwe hm hp)
  rw [hr]
  simp only [bind_ok]
  cases r with
  | none =>
    have hM : Memo.ofEntries es πp = none := by
      cases hh : Memo.ofEntries es πp <;> simp_all [OptOutcomeRep]
    simp [S1PassPost, hM]
  | some o1 =>
    obtain ⟨o', hM, hor⟩ : ∃ o', Memo.ofEntries es πp = some o' ∧
        OutcomeRep nodes heap.cells.val o1 o' := by
      cases hh : Memo.ofEntries es πp <;> simp_all [OptOutcomeRep]
    obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_one_place p)
    obtain ⟨o2, ho2, rfl⟩ := s1_spec_exists (s1_copy_outcome o1)
    simp only [hv, ho2, bind_ok, spec_ok]
    exact ⟨o', hvl, hM, hor⟩

theorem s1_frame_inst {nodes : List ir.program.Node} (heap : eval.heap.Heap) {frame : Usize}
    {Φ : Frame} (hfr : FrameRep nodes heap.cells.val frame.val Φ) :
    ∃ j, eval.cells.frame_instance heap frame = ok j ∧
      InstanceRep nodes heap.cells.val j.val Φ.instance := by
  cases hfr with
  | @mk _ j bs o I bl ol hc hj hb ho =>
    exact ⟨j, by
      unfold eval.cells.frame_instance
      rw [given_index_cell heap frame _ hc]
      simp, hj⟩

theorem s1_inst_def {nodes : List ir.program.Node} (heap : eval.heap.Heap) {j : Usize}
    {I : Instance} (hj : InstanceRep nodes heap.cells.val j.val I) :
    ∃ d, eval.cells.instance_definition heap j = ok d ∧ NatRep d I.definition := by
  cases hj with
  | @mk _ d p args dl k al hc hd hp ha =>
    exact ⟨d, given_instance_definition heap j d p args hc, hd⟩

theorem s1_name_exec (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap)
    (memo : eval.outcome.Memo) (place : eval.outcome.Place) (u j d f : Usize)
    (m : ir.program.Member) (s : eval.outcome.Stepped)
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Name u))
    (hfi : eval.cells.frame_instance heap place.frame = ok j)
    (hdef : eval.cells.instance_definition heap j = ok d)
    (hmem : eval.context.Ctx.member ctx d u = ok (some m))
    (hmf : eval.cells.make_frame heap j (some u) = ok (f, heap1))
    (hpass : eval.reads.pass memo { frame := f, expr := m.expr } = ok s) :
    eval.steps.step ctx heap memo place = ok (s, heap1) := by
  unfold eval.steps.step
  rw [s1_node_index ctx place _ hn]
  simp only [bind_ok]
  unfold eval.steps.step_name
  rw [hfi]
  simp only [bind_ok]
  rw [hdef]
  simp only [bind_ok]
  rw [hmem]
  simp only [bind_ok]
  unfold eval.cells.member_place
  rw [hmf]
  simp only [bind_ok]
  simp [hpass]

/-- The rule of `name`, for a heap with room. -/
theorem s1_stepAt_name {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {l : Nat} (henv : StepEnv ctx heap c L memo es) (hroom : S1Room heap)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (hex : ExprRep ctx.program.exprs.nodes.val place.expr.val (.name l)) :
    S1Body ctx heap c memo es place ⟨Φ, .name l⟩ := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hroom' := s1_room_succ hroom
  have hp : ProgramRep ctx.program c.prog := henv.1.1
  cases hex with
  | «name» hn hl =>
    rename_i u
    obtain ⟨j, hfi, hjI⟩ := s1_frame_inst heap hfr
    obtain ⟨d, hdef, hd⟩ := s1_inst_def heap hjI
    obtain ⟨r, hr, hrr⟩ := s1_spec_exists (given_member hp d u)
    have hdv : d.val = Φ.instance.definition := hd.1
    by_cases hmem : ∃ D md, c.prog.definitions[Φ.instance.definition]? = some D ∧
        D.member l = some md
    · obtain ⟨D, md, hD, hmd⟩ := hmem
      have hlu : u.val = l := hl.1
      rw [hdv, hD] at hrr
      simp only [hlu, hmd] at hrr
      obtain ⟨m, hrm, hmr⟩ := hrr
      subst hrm
      obtain ⟨f, heap1, hmf, hint, hfrep⟩ := s1_make_frame hwf hwe hroom' j Φ.instance hjI
        (some u) (some l) hl
      have hwf1 := hint.2.1
      have hgrow : heap1.cells.val.length ≤ heap.cells.val.length + 16 := by
        have := hint.2.2.2.1; omega
      have hsmall := s1_small_of_interned (s1_env_small henv) hint
        (by simp [S1CellSmall, alloc.vec.Vec.new])
      have hext := hint.1
      have hm1 : MemoRep ctx.program.exprs.nodes.val heap1.cells.val memo es :=
        HeapSpec.memoRep_mono (HeapSpec.NodesMono.of_prefix (List.prefix_refl _))
          (HeapSpec.CellsMono.of_prefix hext) hm
      have hprep : PlaceRep ctx.program.exprs.nodes.val heap1.cells.val
          ({ frame := f, expr := m.expr } : eval.outcome.Place)
          ⟨Φ.instance.frame l, md.expr⟩ := ⟨hfrep, hmr.2.2.2⟩
      obtain ⟨s, hs, hpost⟩ := s1_spec_exists (s1_pass_spec hwf1 hwe hm1 hprep)
      have hexec := s1_name_exec ctx heap heap1 memo place u j d f m s hn hfi hdef hr hmf hs
      refine ⟨?_, ?_⟩
      · intro s' heap' h
        rw [hexec] at h
        have h' := s1_ok_inj h
        injection h' with h1 h2
        subst h1 h2
        refine ⟨hext, hwf1, hsmall, ?_⟩
        cases s with
        | Need q => exact ⟨⟨_, hpost.1 ▸ hprep⟩, hgrow⟩
        | Done rs o =>
          obtain ⟨o', hrs, hM, hor⟩ := hpost
          have hdone : DoneRep ctx.program.exprs.nodes.val heap1.cells.val rs o
              [⟨Φ.instance.frame l, md.expr⟩] o' := ⟨by rw [hrs]; exact .cons hprep .nil, hor⟩
          refine ⟨⟨_, _, hdone⟩, ?_⟩
          intro rs'' o'' hd'
          have e1 := Lists.placesFun hd'.1 hdone.1
          have e2 := Lists.outcomeFun hd'.2 hdone.2
          subst e1 e2
          exact ⟨Step.name hD hmd hM, by omega⟩
      · intro M' rs'' o'' hext' hs' _
        cases hs' with
        | «name» hD' hmd' hM' =>
          rw [hD] at hD'
          cases hD'
          rw [hmd] at hmd'
          cases hmd'
          cases s with
          | Need q =>
            have hMn := hpost.2
            refine ⟨fun hc => absurd hMn (hc _ (by simp)), fun _ => ?_⟩
            have hq : q = { frame := f, expr := m.expr } := hpost.1
            subst hq
            exact ⟨_, heap1, _, hexec, hprep, [], [], rfl, hMn, by simp⟩
          | Done rs o =>
            obtain ⟨o', hrs, hM, hor⟩ := hpost
            have hdone : DoneRep ctx.program.exprs.nodes.val heap1.cells.val rs o
                [⟨Φ.instance.frame l, md.expr⟩] o' := ⟨by rw [hrs]; exact .cons hprep .nil, hor⟩
            have := hext' _ _ hM
            rw [hM'] at this
            have ho := Option.some.inj this
            subst ho
            refine ⟨fun _ => ⟨rs, o, heap1, hexec, hdone⟩, fun hn' => absurd ?_ hn'⟩
            intro r hr
            simp only [List.mem_singleton] at hr
            subst hr
            simp [hM]
    · -- the member is not found: no rule applies, and the rule panics
      have hnone : r = none := by
        have hlu : u.val = l := hl.1
        rw [hdv] at hrr
        cases hD : c.prog.definitions[Φ.instance.definition]? with
        | none => rw [hD] at hrr; exact hrr
        | some D =>
          cases hmd : D.member l with
          | none => simp only [hD, hlu, hmd] at hrr; exact hrr
          | some md => exact absurd ⟨D, md, hD, hmd⟩ hmem
      subst hnone
      refine ⟨?_, ?_⟩
      · intro s' heap' h
        unfold eval.steps.step at h
        rw [s1_node_index ctx place _ hn] at h
        simp only [bind_ok] at h
        unfold eval.steps.step_name at h
        rw [hfi] at h
        simp only [bind_ok] at h
        rw [hdef] at h
        simp only [bind_ok] at h
        rw [hr] at h
        exact absurd h (by simp)
      · intro M' rs'' o'' _ hs' _
        cases hs' with
        | «name» hD' hmd' _ => exact absurd ⟨_, _, hD', hmd'⟩ hmem

/-- The rule of `name` and `binder`, for a heap with room. -/
theorem stepAt_nameBinder_room : S1StepAt Fam.nameBinder := by
  rintro ctx heap c L memo es place π henv hroom hπ hfam - -
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | «name» l => exact s1_stepAt_name henv hroom hfr hex
  | binder k => exact s1_stepAt_binder henv hfr hex
  | _ => exact absurd hfam (by simp [Fam.nameBinder])

end Lemma.Link
