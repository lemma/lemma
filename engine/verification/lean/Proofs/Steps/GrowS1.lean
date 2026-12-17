module
public import Proofs.Steps.PureProofs
public import Proofs.Steps.GrowChoose
public import Proofs.Steps.GivenObjects

/-! The cells the rules of `boolean`, `number`, `text`, `self`, `name`, `binder` and
`project` add, relative to the objects they intern (`StepRefinesGrow.leaf`, `.nameBinder`,
`.project`): each interns at most one object (`GrowObjs.*`), and adds no other cell. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- **Interning one object of `S` adds no cell relative to `S`.** -/
theorem grow_of_interned {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {d : eval.heap.Draft} {id : Usize} (hi : S1Interned nodes heap d id heap') {S : List SObj}
    {o : SObj} (ho : ObjRep nodes heap' id.val o) (hoS : o ∈ S) : Grow nodes S 0 heap heap' :=
  grow_of_one hi.2.1 hi.1 hi.2.2.2.2.1 ho hoS

/-- A step whose result is known: the heap it gives is that heap. -/
theorem s1_heap_of_exec {ctx : eval.context.Ctx} {heap heap1 heap' : eval.heap.Heap}
    {memo : eval.outcome.Memo} {place : eval.outcome.Place} {s s1 : eval.outcome.Stepped}
    (hexec : eval.steps.step ctx heap memo place 0#usize = ok (s1, heap1))
    (h : eval.steps.step ctx heap memo place 0#usize = ok (s, heap')) : heap' = heap1 := by
  rw [hexec] at h
  have h' := s1_ok_inj h
  injection h' with _ h2
  exact h2.symm

/-- **`boolean`, `number`, `text` and `self` intern their value and nothing else.** -/
theorem stepGrow_leaf : StepRefinesGrow.leaf := by
  rintro ctx heap c L memo es place π henv hπ hfam hfit hHas - s heap' hstep S hS
  obtain ⟨hwf, -, -⟩ := s1_step_env_parts henv.core
  have hroom' := s1_room_succ henv.2.2.2.2.2.2.2.1
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | boolean b =>
    cases hex with
    | boolean hn =>
      obtain ⟨v, heap1, hv, hint, hrep⟩ := s1_value_bool hwf hroom' b
      have hexec : eval.steps.step ctx heap memo place 0#usize =
          ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
        unfold eval.steps.step eval.steps.step_with_reads
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok]
        rw [hv]
        simp only [bind_ok]
        rfl
      rw [s1_heap_of_exec hexec hstep]
      exact grow_of_interned hint (o := .val (.bool b)) hrep (hS _ (by simp [GrowObjs.leaf]))
  | number q =>
    cases hex with
    | number hn hv hq hs =>
      rename_i r
      have hfq : Fits q := hfit q rfl
      subst hq
      obtain ⟨v, heap1, hv', hint, hrep⟩ :=
        s1_value_num hwf hroom' r (Rational.valid_iff.mpr ⟨hv, hfq⟩)
      have hexec : eval.steps.step ctx heap memo place 0#usize =
          ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
        unfold eval.steps.step eval.steps.step_with_reads
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok, rational_clone_eq]
        rw [hv']
        simp only [bind_ok]
        rfl
      rw [s1_heap_of_exec hexec hstep]
      exact grow_of_interned hint (o := .val (.num (Rational.toQ r))) hrep
        (hS _ (by simp [GrowObjs.leaf]))
  | text ps =>
    cases hex with
    | text hn hp =>
      rename_i s
      obtain ⟨v, heap1, hv', hint, hrep⟩ := s1_value_text hwf hroom' (alloc.vec.Vec.deref s) ps
        (by rw [s1_deref_val]; exact hp)
      have hexec : eval.steps.step ctx heap memo place 0#usize =
          ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
        unfold eval.steps.step eval.steps.step_with_reads
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok]
        rw [hv']
        simp only [bind_ok]
        rfl
      rw [s1_heap_of_exec hexec hstep]
      exact grow_of_interned hint (o := .val (.text ps)) hrep (hS _ (by simp [GrowObjs.leaf]))
  | self =>
    cases hex with
    | self hn =>
      obtain ⟨I, bl, ol⟩ := Φ
      obtain ⟨j, o, hfi, -, hj, -⟩ := Lists.frame_instance_owner hfr
      obtain ⟨v, heap1, hv', hint, hrep⟩ := s1_value_inst hwf hroom' j I hj
      have hexec : eval.steps.step ctx heap memo place 0#usize =
          ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val v), heap1) := by
        unfold eval.steps.step eval.steps.step_with_reads
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok]
        unfold eval.steps.step_self
        rw [hfi]
        simp only [bind_ok]
        rw [hv']
        simp only [bind_ok]
        rfl
      rw [s1_heap_of_exec hexec hstep]
      exact grow_of_interned hint (o := .val (.inst I)) hrep
        (hS _ (by simp only [GrowObjs.leaf]; exact List.mem_singleton_self _))
  | _ => exact absurd hfam (by simp [Fam.leaf])

/-- **`name` interns the frame of the member it reads; `binder` interns nothing.** -/
theorem stepGrow_nameBinder : StepRefinesGrow.nameBinder := by
  rintro ctx heap c L memo es place π henv hπ hfam - - - s heap' hstep S hS
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hroom' := s1_room_succ henv.2.2.2.2.2.2.2.1
  have hp : ProgramRep ctx.program c.prog := henv.1.1
  have hT : TablesRep ctx.program ctx.annotations ctx.tables := henv.2.1.2.2.2.2
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | «name» l =>
    cases hex with
    | «name» hn hl =>
      rename_i u
      obtain ⟨j, hfi, hjI⟩ := s1_frame_inst heap hfr
      obtain ⟨d, hdef, hd⟩ := s1_inst_def heap hjI
      obtain ⟨r, hr, hrr⟩ := s1_spec_exists (given_member hp hT d u)
      have hdv : d.val = Φ.instance.definition := hd.1
      by_cases hmem : ∃ D md, c.prog.definitions[Φ.instance.definition]? = some D ∧
          D.member l = some md
      · obtain ⟨D, md, hD, hmd⟩ := hmem
        have hlu : u.val = l := hl.1
        rw [hdv, hD] at hrr
        simp only [hlu, hmd] at hrr
        obtain ⟨m, hrm, hmr⟩ := hrr
        subst hrm
        obtain ⟨f, heap1, hmf, hint, hfrep⟩ := s1_make_frame hwf hroom' j Φ.instance hjI
          (some u) (some l) hl
        have hm1 : Lists.MemoReads ctx.program.exprs.nodes.val heap1 memo es :=
          Lists.memoReadsMono hint.1 hm
        have hprep : PlaceRep ctx.program.exprs.nodes.val heap1
            ({ frame := f, expr := m.expr } : eval.outcome.Place)
            ⟨Φ.instance.frame l, md.expr⟩ := ⟨hfrep, hmr.2.2.2⟩
        obtain ⟨s1, hs, -⟩ := s1_spec_exists (s1_pass_spec hint.2.1 hwe hm1 hprep)
        have hexec := s1_name_exec ctx heap heap1 memo place u j d f m s1 hn hfi hdef hr hmf hs
        rw [s1_heap_of_exec hexec hstep]
        exact grow_of_interned hint (o := .frame (Φ.instance.frame l)) hfrep
          (hS _ (by simp [GrowObjs.nameBinder]))
      · -- the member is not found: the rule panics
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
        unfold eval.steps.step eval.steps.step_with_reads at hstep
        rw [s1_node_index ctx place _ hn] at hstep
        simp only [bind_ok] at hstep
        unfold eval.steps.step_name at hstep
        rw [hfi] at hstep
        simp only [bind_ok] at hstep
        rw [hdef] at hstep
        simp only [bind_ok] at hstep
        rw [hr] at hstep
        exact absurd hstep (by simp)
  | binder k =>
    cases hex with
    | binder hn hk =>
      rename_i u
      have hku : u.val = k := hk.1
      by_cases hb : ∃ x, Φ.binders[k]? = some x
      · obtain ⟨x, hbx⟩ := hb
        have hlt : k < Φ.binders.length := (List.getElem?_eq_some_iff.mp hbx).1
        obtain ⟨t, hfb, x', -, hxt⟩ := s1_frame_binder_some heap hwf hfr u
          (by show u.val < Φ.binders.length; omega)
        have hfull := s1_force_full hwf hwe hm hxt
        have hF : ∃ f, eval.reads.force heap memo t = ok f := by
          rcases hfull with ⟨rs, o, hF⟩ | ⟨q, y, Ψ, hF, -⟩
          · exact ⟨_, hF⟩
          · exact ⟨_, hF⟩
        obtain ⟨f, hF⟩ := hF
        rw [s1_heap_of_exec (s1_binder_exec ctx heap memo place u t f hn hfb hF) hstep]
        exact grow_refl _ _ _
      · -- no binder: the rule panics
        have hnb : Φ.binders[u.val]? = none := by
          rw [hku]
          cases h : Φ.binders[k]? with
          | none => rfl
          | some x => exact absurd ⟨x, h⟩ hb
        have hfb := s1_frame_binder_none heap hwf hfr u hnb
        unfold eval.steps.step eval.steps.step_with_reads at hstep
        rw [s1_node_index ctx place _ hn] at hstep
        simp only [bind_ok] at hstep
        unfold eval.steps.step_binder at hstep
        rw [hfb] at hstep
        exact absurd hstep (by simp)
  | _ => exact absurd hfam (by simp [Fam.nameBinder])

/-- **`project` interns the frame of the member of the instance its operand is, once the memo has
the operand, and nothing else.** -/
theorem stepGrow_project : StepRefinesGrow.project := by
  rintro ctx heap c L memo es place π henv hπ hfam - - - s heap' hstep S hS
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hroom' := s1_room_succ henv.2.2.2.2.2.2.2.1
  have hp : ProgramRep ctx.program c.prog := henv.1.1
  have hT : TablesRep ctx.program ctx.annotations ctx.tables := henv.2.1.2.2.2.2
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | project e l ds ty =>
    cases hex with
    | @project _ ej u dsv tv _ _ _ _ hn he hl hs ht =>
      have hnode := s1_project_node ctx heap memo place ej u dsv tv hn
      have hopl : PlaceRep ctx.program.exprs.nodes.val heap
          ({ place with expr := ej } : eval.outcome.Place) ⟨Φ, e⟩ := ⟨hfr, he⟩
      obtain ⟨r, hr, hrr⟩ := s1_spec_exists (s1_get_spec hwf hwe hm hopl)
      have hlu : u.val = l := hl.1
      cases r with
      | none =>
        have hexec : eval.steps.step ctx heap memo place 0#usize =
            ok (.Need { place with expr := ej } 0#usize, heap) := by
          rw [hnode]; unfold eval.steps.step_project; rw [hr]; simp only [bind_ok]
        rw [s1_heap_of_exec hexec hstep]
        exact grow_refl _ _ _
      | some o1 =>
        obtain ⟨o_l, hMo, hor⟩ : ∃ o_l, Memo.ofEntries es ⟨Φ, e⟩ = some o_l ∧
            OutcomeRep ctx.program.exprs.nodes.val heap o1 o_l := by
          cases hh : Memo.ofEntries es ⟨Φ, e⟩ <;> simp_all [OptOutcomeRep]
        cases hor with
        | @violation srcs ss hne hss =>
          obtain ⟨v1, hv1, -⟩ := s1_spec_exists (s1_one_place { place with expr := ej })
          have hexec : eval.steps.step ctx heap memo place 0#usize =
              ok (.Done v1 (.Violation srcs), heap) := by
            rw [hnode]; unfold eval.steps.step_project; rw [hr]
            simp only [bind_ok, hv1]
          rw [s1_heap_of_exec hexec hstep]
          exact grow_refl _ _ _
        | @val v x hvr =>
          by_cases hinst : ∃ I, x = .inst I
          · obtain ⟨I, rfl⟩ := hinst
            cases hvr with
            | @inst _ j' _ hc hj =>
              have hio := given_instance_of_value heap v j' hc
              obtain ⟨d, hdef, hd⟩ := s1_inst_def heap hj
              obtain ⟨r', hr', hrr'⟩ := s1_spec_exists (given_member hp hT d u)
              have hdv : d.val = I.definition := hd.1
              by_cases hmem : ∃ D md, c.prog.definitions[I.definition]? = some D ∧
                  D.member l = some md
              · obtain ⟨D, md, hD, hmd⟩ := hmem
                rw [hdv, hD] at hrr'
                simp only [hlu, hmd] at hrr'
                obtain ⟨m, hrm, hmr⟩ := hrr'
                subst hrm
                obtain ⟨f, heap1, hmf, hint, hfrep⟩ := s1_make_frame hwf hroom' j' I hj
                  (some u) (some l) hl
                have hobj : SObj.frame (I.frame l) ∈ S :=
                  hS _ (by simp [GrowObjs.project, hMo])
                have hm1 := s1_prefix_ext hint.1 hm
                have hprep : PlaceRep ctx.program.exprs.nodes.val heap1
                    ({ frame := f, expr := m.expr } : eval.outcome.Place)
                    ⟨I.frame l, md.expr⟩ := ⟨hfrep, hmr.2.2.2⟩
                obtain ⟨r4, hr4, -⟩ := s1_spec_exists (s1_get_spec hint.2.1 hwe hm1 hprep)
                cases r4 with
                | none =>
                  have hexec : eval.steps.step ctx heap memo place 0#usize =
                      ok (.Need { frame := f, expr := m.expr } 0#usize, heap1) := by
                    rw [hnode]; unfold eval.steps.step_project; rw [hr]
                    simp only [bind_ok, hio, hdef, hr']
                    unfold eval.cells.member_place
                    simp [hmf, hr4]
                  rw [s1_heap_of_exec hexec hstep]
                  exact grow_of_interned hint (o := .frame (I.frame l)) hfrep hobj
                | some o5 =>
                  obtain ⟨v2, hv2, -⟩ := s1_spec_exists (s1_two_places { place with expr := ej }
                    { frame := f, expr := m.expr })
                  have hexec : eval.steps.step ctx heap memo place 0#usize =
                      ok (.Done v2 o5, heap1) := by
                    rw [hnode]; unfold eval.steps.step_project; rw [hr]
                    simp only [bind_ok, hio, hdef, hr']
                    unfold eval.cells.member_place
                    simp [hmf, hr4, hv2]
                  rw [s1_heap_of_exec hexec hstep]
                  exact grow_of_interned hint (o := .frame (I.frame l)) hfrep hobj
              · -- the member is not found: the rule panics
                have hnone : r' = none := by
                  rw [hdv] at hrr'
                  cases hD : c.prog.definitions[I.definition]? with
                  | none => rw [hD] at hrr'; exact hrr'
                  | some D =>
                    cases hmd : D.member l with
                    | none => simp only [hD, hlu, hmd] at hrr'; exact hrr'
                    | some md => exact absurd ⟨D, md, hD, hmd⟩ hmem
                subst hnone
                rw [hnode] at hstep
                unfold eval.steps.step_project at hstep
                rw [hr] at hstep
                simp only [bind_ok, hio, hdef, hr'] at hstep
                exact absurd hstep (by simp)
          · -- the operand is no instance: the rule panics
            have hnot : ∀ j, ¬ (heap.cells.val[v.val]? = some (.Inst j)) := by
              intro j hcj
              cases hvr with
              | inst hc hj => exact hinst ⟨_, rfl⟩
              | _ => rename_i hcc; rw [hcc] at hcj; cases hcj
            have hio : eval.cells.instance_of_value heap v = ok none := by
              obtain ⟨c0, hc0⟩ : ∃ c0, heap.cells.val[v.val]? = some c0 := by
                have := Lists.value_lt hvr
                exact ⟨_, List.getElem?_eq_getElem this⟩
              exact given_instance_of_value_other heap v c0 hc0
                (fun i hh => hnot i (by rw [hc0, hh]))
            rw [hnode] at hstep
            unfold eval.steps.step_project at hstep
            rw [hr] at hstep
            simp only [bind_ok, hio] at hstep
            exact absurd hstep (by simp)
  | _ => exact absurd hfam (by simp [Fam.project])

end Lemma.Link
