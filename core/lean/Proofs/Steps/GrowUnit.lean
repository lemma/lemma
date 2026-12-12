module
public import Proofs.Apply.UnitRule
public import Proofs.Apply.SizeRule
public import Proofs.Steps.GrowPhase
public import Proofs.Steps.GrowSize

/-! sl-run-16: the cells of `unit` and `sizeOf` (`StepRefinesGrow.unitSize`), relative to the size
frames of the instances among the operands of `unit` (`GrowObjs.unitFrames`) and the objects of the
outcome (`stepObjs`).

`gather` takes the heap unchanged. `size_places` interns the size frame of each instance among the
operands (`size_places_grow`). `strict` interns the violation of the sources of the operands and
the sizes when one is no value (`s1_strict_grow`); otherwise `unit_out` interns the amount, or the
raise of `withinExactLimit` (`unit_out_grow`). `size_out` interns the raise of `scalePositive`, or
nothing (`size_out_grow`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1 Lemma.Link.Lists Lemma.Link.Apply
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (srcsOf)

/-- An outcome that `Gets` reads is the outcome of one of its places. -/
theorem gets_out_mem {M : Memo} : ∀ {ps : List Place} {os : List Outcome}, Gets M ps os →
    ∀ o ∈ os, ∃ p ∈ ps, M p = some o
  | _, _, .nil, o, h => by simp at h
  | _, _, .cons hm hr, o, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hm⟩
    · obtain ⟨p, hp, hpm⟩ := gets_out_mem hr o h
      exact ⟨p, List.mem_cons_of_mem _ hp, hpm⟩

/-- The size frame of an instance among the operands of `unit` is one of its size frames. -/
theorem unitFrames_mem {M : Memo} {Φ : Frame} {fl : List (Expr × Nat × Nat × Int)}
    {os : List Outcome} (hg : Gets M (fl.map fun f => (⟨Φ, f.1⟩ : Place)) os) (I : Instance)
    (hI : Outcome.val (.inst I) ∈ os) :
    SObj.frame I.sizeFrame ∈ GrowObjs.unitFrames M ⟨Φ, .unit fl⟩ := by
  obtain ⟨p, hp, hpm⟩ := gets_out_mem hg _ hI
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
  simp only [GrowObjs.unitFrames]
  exact List.mem_filterMap.mpr ⟨f, hf, by simp [hpm]⟩

/-- **`size_out` adds no cell besides the objects of its outcome**: the raise of `scalePositive`,
or nothing. -/
theorem size_out_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hW : WfProgram ctx.program)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hroom : heap.cells.val.length + 4 ≤ Usize.max) {frame m u : Usize} {Φ : Frame} {ml ul : Nat}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ) (hm : NatRep m ml)
    (hu : NatRep u ul) {o : eval.outcome.Outcome} {o' : Outcome}
    (ho : OutcomeRep ctx.program.exprs.nodes.val heap o o') :
    eval.units.size_out ctx heap frame m u o ⦃ r => ∀ S : List SObj,
      (∀ x ∈ optObjs c Φ (sizeOut c Φ ml ul o'), x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  unfold eval.units.size_out
  cases ho with
  | @val v x hv =>
    simp only
    step with num_of_spec hv as ⟨r, hr⟩
    cases hn : numOf x with
    | none =>
      rw [hn] at hr
      subst hr
      simp only [spec_ok]
      exact fun S _ => grow_refl _ _ _
    | some q =>
      rw [hn] at hr
      obtain ⟨r', rfl, hrv, hrq⟩ := hr
      obtain ⟨z, hz, hzb⟩ := rationals_is_zero_ok hrv.wf
      obtain ⟨ng, hng, hngb⟩ := rationals_is_negative_ok hrv.wf
      simp only [hz, bind_ok]
      have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
          (eval.heap.Requirement.ScalePositive m u r') (.scalePositive ml ul q) := ⟨hm, hu, hrv, hrq⟩
      have hraise := s1_raise_grow (c := c) hp hT rfl hwf hW.1 hroom hfr hreq
      by_cases hz' : z = true
      · simp only [hz', ↓reduceIte]
        have hq0 : q ≤ 0 := by have := hzb.mp hz'; rw [← hrq]; exact le_of_eq this
        step with hraise as ⟨o2, heap2, hg⟩
        simp only [sizeOut, hn, hq0, ↓reduceIte]
        intro S hS
        exact hg S fun y hy => hS y (by simpa [optObjs, outObjs_raise] using hy)
      · simp only [hz', Bool.false_eq_true, ↓reduceIte, hng, bind_ok]
        by_cases hng' : ng = true
        · simp only [hng', ↓reduceIte]
          have hq0 : q ≤ 0 := by have := hngb.mp hng'; rw [← hrq]; exact le_of_lt this
          step with hraise as ⟨o2, heap2, hg⟩
          simp only [sizeOut, hn, hq0, ↓reduceIte]
          intro S hS
          exact hg S fun y hy => hS y (by simpa [optObjs, outObjs_raise] using hy)
        · simp only [hng', Bool.false_eq_true, ↓reduceIte, spec_ok]
          exact fun S _ => grow_refl _ _ _
  | violation hne hss =>
    simp only [spec_ok]
    exact fun S _ => grow_refl _ _ _

/-- **`unit_out` adds no cell besides the objects of its outcome**: the amount it interns, or the
raise of `withinExactLimit`. -/
theorem unit_out_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hW : WfProgram ctx.program)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hroom : heap.cells.val.length + 4 ≤ Usize.max) {frame : Usize} {Φ : Frame}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    {exps : Slice I64} {dim : Slice (Usize × I64)} {vs : Slice Usize} {xs : List Value}
    {es : List Int} {d : Dimension} {names : List (Nat × Nat)}
    (hexps : exps.val.map (·.val) = es) (hdim : DimListRep dim.val d)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hnames : names.length = es.length) :
    eval.units.unit_out ctx heap frame exps dim vs ⦃ r => ∀ S : List SObj,
      (∀ x ∈ optObjs c Φ (unitOut c Φ names es d xs), x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  have hel : exps.val.length = es.length := by simpa using congrArg List.length hexps
  unfold eval.units.unit_out
  rw [unitOut_eq]
  have hl := Slice.len_val exps
  step with sizes_of_spec hvs (Slice.len exps) as ⟨o, ho⟩
  have hcount : (Slice.len exps).val = names.length := by
    have := Slice.len_val exps
    have hsl : exps.length = exps.val.length := rfl
    simp only [hnames]; omega
  rw [hcount] at ho
  cases hq : qsOf xs names.length with
  | none =>
    rw [hq] at ho
    cases o with
    | none => simp only [spec_ok]; exact fun S _ => grow_refl _ _ _
    | some _ => exact ho.elim
  | some qs =>
    rw [hq] at ho
    cases o with
    | none => exact ho.elim
    | some sizes =>
      simp only [Option.bind_some]
      obtain ⟨hqf, hql⟩ := qsOf_eq_some.mp hq
      obtain ⟨r1, hr1, hr1v, hr1q⟩ := rationals_one_ok
      rw [hr1]
      simp only [bind_ok]
      have hsz : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
          Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) (alloc.vec.Vec.deref sizes).val qs := by
        rw [s1_deref_val]
        exact ho.imp (fun r q h => ⟨h.1, h.2.1, ne_of_gt h.2.2⟩)
      have hqe : qs.length = es.length := by omega
      step with unit_product_spec (alloc.vec.Vec.deref sizes) exps qs es hsz hexps hqe r1 hr1v as ⟨pr, hpr⟩
      cases pr with
      | Done p1 =>
        obtain ⟨hp1v, hp1e⟩ := hpr
        rw [hr1q] at hp1e
        have hmeas : HeapSpec.MeasDraftRep (.Dimension dim) (.dimension d) := hdim
        obtain ⟨i, heap1, hint, hi, hrv⟩ := s1_amount hwf (by omega) p1 (.Dimension dim)
          (Rational.toQ p1) (.dimension d) hp1v rfl hmeas
        simp only
        rw [HeapSpec.number_draft_eq, bind_ok, hint, hp1e]
        simp only [bind_ok]
        refine (spec_ok _).2 ?_
        intro S hS
        exact grow_of_interned hi (o := .val _) hrv (hS _ (by simp [optObjs, outObjs]))
      | Fails op =>
        rw [hr1q] at hpr
        rw [hpr]
        have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
            (eval.heap.Requirement.WithinExactLimit op)
            (Cause.beyondExact.requirement (opIr op) xs) := rfl
        step with s1_raise_grow (c := c) hp hT rfl hwf hW.1 hroom hfr hreq as ⟨o2, heap2, hg⟩
        intro S hS
        exact hg S fun y hy => hS y (by simpa [optObjs, outObjs_raise] using hy)

/-- **The rule of `sizeOf` adds no cell besides the objects of its outcome.** -/
theorem grow_sizeOf {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {ml ul : Nat} (henv : StepEnv ctx heap c L memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hex : ExprRep ctx.program.exprs.nodes.val place.expr.val (.sizeOf ml ul)) :
    ∀ s heap', eval.steps.step ctx heap memo place 0#usize = .ok (s, heap') →
      ∀ S : List SObj, (∀ x ∈ stepObjs c (Memo.ofEntries es) ⟨Φ, .sizeOf ml ul⟩, x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hp : ProgramRep ctx.program c.prog := henv.1.1
  have hW : WfProgram ctx.program := henv.2.1.1
  have hT : TablesRep ctx.program ctx.annotations ctx.tables := henv.2.1.2.2.2.2
  have hroomE := henv.2.2.2.2.2.2.2.1
  unfold HeapRoom at hroomE
  intro s heap' h S hS
  cases hex with
  | @sizeOf i m u ml' ul' hn hm' hu' =>
    obtain ⟨b, hb, hbs⟩ := s1_spec_exists (is_size_frame_spec hfr)
    by_cases hbt : b = true
    · subst hbt
      have hΦ0 : Φ = Φ.instance.sizeFrame := hbs.mp rfl
      obtain ⟨j, hfi, hjI⟩ := s1_frame_inst heap hfr
      obtain ⟨d, hdef, hd⟩ := s1_inst_def heap hjI
      obtain ⟨r, hr, hr1, -⟩ := s1_spec_exists (size_row_char hp hT d m u)
      have hpre := size_exec_prefix ctx heap memo place m u j d hn hb hfi hdef
      cases r with
      | none =>
        have hexec : eval.steps.step ctx heap memo place 0#usize = fail Error.panic := by
          rw [hpre, hr]
          simp only [bind_ok]
        rw [hexec] at h
        exact absurd h (by simp)
      | some e' =>
        obtain ⟨D, e, hD, he, hee⟩ := hr1 e' rfl
        have hDd : c.prog.definitions[Φ.instance.definition]? = some D := by rw [← hd.1]; exact hD
        have he' : D.size ml ul = some e := by rw [← hm'.1, ← hu'.1]; exact he
        have hplace : PlaceRep ctx.program.exprs.nodes.val heap
            ({ frame := place.frame, expr := e' } : eval.outcome.Place) ⟨Φ, e⟩ := ⟨hfr, hee⟩
        obtain ⟨r2, hr2g, hr2r⟩ := s1_spec_exists (s1_get_spec hwf hwe hm hplace)
        cases r2 with
        | none =>
          have hexec : eval.steps.step ctx heap memo place 0#usize =
              ok (.Need { place with expr := e' } 0#usize, heap) := by
            rw [hpre, hr]
            simp only [bind_ok]
            rw [hr2g]
            simp only [bind_ok]
          rw [hexec] at h
          exact grow_of_same (congrArg Prod.snd (s1_ok_inj h)).symm
        | some o1 =>
          obtain ⟨oe, hM, hor⟩ : ∃ oe, Memo.ofEntries es ⟨Φ, e⟩ = some oe ∧
              OutcomeRep ctx.program.exprs.nodes.val heap o1 oe := by
            cases hh : Memo.ofEntries es ⟨Φ, e⟩ with
            | none => rw [hh] at hr2r; exact absurd hr2r (by simp [OptOutcomeRep])
            | some oo => rw [hh] at hr2r; exact ⟨oo, rfl, hr2r⟩
          obtain ⟨⟨out, heap1⟩, hsr, hgG⟩ := s1_spec_exists
            (size_out_grow (c := c) hp hT hW hwf (by omega) hfr hm' hu' hor)
          have hexecG : eval.steps.step ctx heap memo place 0#usize =
              (do
                let (out, heap1) ← eval.units.size_out ctx heap place.frame m u o1
                match out with
                | none => fail Error.panic
                | some o2 =>
                  let v ← eval.copies.one_place { place with expr := e' }
                  ok (eval.outcome.Stepped.Done v o2, heap1)) := by
            rw [hpre, hr]
            simp only [bind_ok]
            rw [hr2g]
            simp only [bind_ok]
            rfl
          rw [hsr] at hexecG
          simp only [bind_ok] at hexecG
          cases out with
          | none =>
            have hexec : eval.steps.step ctx heap memo place 0#usize = fail Error.panic := hexecG
            rw [hexec] at h
            exact absurd h (by simp)
          | some o2 =>
            obtain ⟨v, hv, -⟩ := s1_spec_exists (s1_one_place { place with expr := e' })
            have hexec : eval.steps.step ctx heap memo place 0#usize =
                ok (.Done v o2, heap1) := by
              rw [hexecG]
              rw [hv]
              simp only [bind_ok]
              rfl
            rw [hexec] at h
            have e2 := congrArg Prod.snd (s1_ok_inj h)
            simp only at e2
            subst e2
            refine hgG S fun x hx => ?_
            cases hso : sizeOut c Φ ml ul oe with
            | none => rw [hso] at hx; simp [optObjs] at hx
            | some o' =>
              rw [hso] at hx
              exact hS x (by rw [stepObjs_of_step (Step.sizeOf hΦ0 hDd he' hM hso)]; exact hx)
    · have hbf : b = false := by simpa using hbt
      subst hbf
      have hexec : eval.steps.step ctx heap memo place 0#usize = fail Error.assertionFailure := by
        unfold eval.steps.step
        rw [s1_node_index ctx place _ hn]
        simp only [bind_ok]
        unfold eval.steps.step_size_of
        rw [hb]
        simp [massert]
      rw [hexec] at h
      exact absurd h (by simp)

/-- **The rule of `unit` adds no cell besides the size frames of the instances among its operands
and the objects of its outcome.** -/
theorem grow_unit {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {fl : List (Expr × Nat × Nat × Int)} (henv : StepEnv ctx heap c L memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hex : ExprRep ctx.program.exprs.nodes.val place.expr.val (.unit fl))
    (hhas : c.prog.HasExpr (.unit fl))
    (hE : StepSide c (Memo.ofEntries es) ⟨Φ, .unit fl⟩) :
    ∀ s heap', eval.steps.step ctx heap memo place 0#usize = .ok (s, heap') →
      ∀ S : List SObj, (∀ x ∈ GrowObjs.unitFrames (Memo.ofEntries es) ⟨Φ, .unit fl⟩ ++
          stepObjs c (Memo.ofEntries es) ⟨Φ, .unit fl⟩, x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
  obtain ⟨hwf, -, -⟩ := s1_step_env_parts henv.core
  have hp : ProgramRep ctx.program c.prog := henv.1.1
  have hW : WfProgram ctx.program := henv.2.1.1
  have hroomE := henv.2.2.2.2.2.2.2.1
  unfold HeapRoom at hroomE
  have hsm := s1_env_small henv
  have hR := henv.2.2.1
  have hcnt := counted_expr hR hhas
  have hfllen : fl.length < nameLimit := by
    have := hcnt.1
    simpa [Expr.parts] using this
  have hfit := hE.unitFits fl rfl
  intro s heap' h S hS
  cases hex with
  | @unit i factors fl' hn hf =>
    have hFR := factors_forall₂ hf
    have hlenF : factors.val.length = fl.length := hFR.length_eq
    have hlenFS : (alloc.vec.Vec.deref factors).val.length = fl.length := by
      rw [s1_deref_val]; exact hlenF
    obtain ⟨⟨exprs, names, exps, mexps⟩, hl0, hexprs, hnames, hexps, hmexps⟩ := s1_spec_exists
      (unit_loop0_spec (alloc.vec.Vec.deref factors) (alloc.vec.Vec.new Usize)
        (alloc.vec.Vec.new (Usize × Usize)) (alloc.vec.Vec.new I64)
        (alloc.vec.Vec.new (Usize × I64)) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
        (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]))
    rw [s1_deref_val] at hexprs hnames hexps hmexps
    have hexprsRep : List.Forall₂ (fun (x : Usize) (e : Expr) =>
        ExprRep ctx.program.exprs.nodes.val x.val e)
        (alloc.vec.Vec.deref exprs).val (fl.map (·.1)) := by
      rw [s1_deref_val, hexprs]
      exact forall₂_map_imp _ _ (fun f x h => h.1) hFR
    obtain ⟨reads, hreads, hrl⟩ := s1_spec_exists
      (f1_places_of place.frame (alloc.vec.Vec.deref exprs))
    have hreadsRep : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) reads.val
        (fl.map fun f => (⟨Φ, f.1⟩ : Place)) := by
      rw [hrl]
      have := f1_places_rep hfr hexprsRep
      simpa [List.map_map, Function.comp_def] using this
    have hexec := unit_exec ctx heap memo place factors hn exprs names exps mexps hl0 reads hreads
    obtain ⟨hg1, -, -, ⟨g, hgdef⟩, -⟩ := helper_gather ctx heap c L memo es
      (alloc.vec.Vec.deref reads) (fl.map fun f => (⟨Φ, f.1⟩ : Place)) henv.core
      (by simpa [s1_deref_val] using hreadsRep)
    cases g with
    | Need q =>
      have hexecN : eval.steps.step ctx heap memo place 0#usize = ok (.Need q 0#usize, heap) := by
        rw [hexec, hgdef]
        simp only [bind_ok]
      rw [hexecN] at h
      exact grow_of_same (congrArg Prod.snd (s1_ok_inj h)).symm
    | Got os =>
      obtain ⟨os', hosrep, hgets⟩ := hg1 os hgdef
      have hnamesRep : List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) =>
          NatRep p.1 q.1 ∧ NatRep p.2 q.2) (alloc.vec.Vec.deref names).val
          (fl.map fun f => (f.2.1, f.2.2.1)) := by
        rw [s1_deref_val, hnames]
        exact forall₂_map_imp _ _ (fun f x h => ⟨h.2.1, h.2.2.1⟩) hFR
      have hzl : ((fl.map fun f => (f.2.1, f.2.2.1)).zip os').length = fl.length := by
        have hosl : os'.length = fl.length := by rw [s1_gets_length hgets]; simp
        simp [List.length_zip, hosl]
      have hnamesl : (alloc.vec.Vec.deref names).val.length = fl.length := by
        have := hnamesRep.length_eq
        simpa using this
      have hexS := unit_size_nodes hp (hE.unitSizes fl _ rfl hgets)
      obtain ⟨⟨sizes, heap1⟩, hsz, hgrew, hsizesRep⟩ := s1_spec_exists
        (size_places_loop_spec' hwf henv.2.1.2.2.2.2 (alloc.vec.Vec.deref names)
          (alloc.vec.Vec.deref os) (fl.map fun f => (f.2.1, f.2.2.1)) os' hnamesRep
          (by simpa [s1_deref_val] using hosrep) hexS (by
            unfold nameLimit at hfllen
            omega))
      simp only at hgrew hsizesRep
      have hszp : eval.units.size_places ctx heap (alloc.vec.Vec.deref names)
          (alloc.vec.Vec.deref os) = ok (sizes, heap1) := by
        unfold eval.units.size_places
        exact hsz
      have hG1 : Grow ctx.program.exprs.nodes.val S 0 heap heap1 :=
        spec_at (P := fun r => Grow ctx.program.exprs.nodes.val S 0 heap r.2)
          (size_places_grow hwf henv.2.1.2.2.2.2 (alloc.vec.Vec.deref names)
            (alloc.vec.Vec.deref os) (fl.map fun f => (f.2.1, f.2.2.1)) os' hnamesRep
            (by simpa [s1_deref_val] using hosrep) hexS (by
              unfold nameLimit at hfllen
              omega) S
            (fun I hI => hS _ (List.mem_append_left _ (unitFrames_mem hgets I hI)))) hszp
      rw [hzl] at hgrew
      have hE1 := ga_stepEnv_ext henv.core hgrew.1 hgrew.2.1
      obtain ⟨hh1, -, -, ⟨g1, hg1def⟩, -⟩ := helper_gather ctx heap1 c L memo es
        (alloc.vec.Vec.deref sizes) (sizePlaces (fl.map fun f => (f.2.1, f.2.2.1)) os') hE1
        (by simpa [s1_deref_val] using hsizesRep)
      cases g1 with
      | Need p =>
        have hexecN : eval.steps.step ctx heap memo place 0#usize =
            ok (.Need p 0#usize, heap1) := by
          rw [unit_exec2 ctx heap memo place factors exps mexps reads names os sizes heap1 hszp
            (eval.steps.step ctx heap memo place 0#usize)
            (by rw [hexec, hgdef]; simp only [bind_ok])]
          rw [hg1def]
          simp only [bind_ok]
        rw [hexecN] at h
        have e2 := congrArg Prod.snd (s1_ok_inj h)
        simp only at e2
        subst e2
        exact hG1
      | Got x =>
        obtain ⟨osS', hxrep, hgetsS⟩ := hh1 x hg1def
        have hszl : (sizePlaces (fl.map fun f => (f.2.1, f.2.2.1)) os').length ≤ fl.length := by
          rw [sizePlaces_eq]
          have := List.length_filterMap_le (fun p : (Nat × Nat) × Outcome => sizePlaceOf p.1 p.2)
            ((fl.map fun f => (f.2.1, f.2.2.1)).zip os')
          omega
        have hxl : x.val.length ≤ fl.length := by
          have h1 := hxrep.length_eq
          have h2 := s1_gets_length hgetsS
          omega
        have hsl : sizes.val.length ≤ fl.length := by
          have := hsizesRep.length_eq
          omega
        have hrl' : reads.val.length = fl.length := by simpa using hreadsRep.length_eq
        have hosl' : os.val.length = fl.length := by
          have := hosrep.length_eq
          have hosl : os'.length = fl.length := by rw [s1_gets_length hgets]; simp
          omega
        have hmax : 2 ^ 45 ≤ Usize.max := by omega
        obtain ⟨reads1, hr1, -⟩ := s1_spec_exists
          (unit_loop1_spec reads sizes 0#usize (by simp) (by unfold nameLimit at hfllen; omega))
        obtain ⟨all, ha, hav⟩ := s1_spec_exists
          (unit_loop2_spec x os 0#usize (by simp) (by unfold nameLimit at hfllen; omega))
        replace hav : all.val = os.val ++ x.val := by simpa using hav
        have hpeR : PureEnvR ctx heap1 c :=
          ⟨hp, hW, hgrew.2.1, henv.2.2.2.1, hgrew.2.2.2 hsm, henv.2.1.2.2.2.2⟩
        have hosM : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap1) os.val os' :=
          hosrep.imp (fun _ _ h => Lists.outcomeMono hgrew.1 h)
        have hrepAll : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap1)
            (alloc.vec.Vec.deref all).val (os' ++ osS') := by
          rw [s1_deref_val, hav]
          exact List.rel_append hosM hxrep
        have hroom1 : heap1.cells.val.length + 2 ≤ Usize.max := by
          have := hgrew.2.2.1; unfold nameLimit at hfllen; omega
        obtain ⟨sr, heapS, hsr, -, hspec⟩ := pure_strict_r ctx heap1 c (alloc.vec.Vec.deref all)
          (os' ++ osS') hpeR hroom1 hrepAll
        obtain ⟨sr', heapS', hsr', hgS⟩ := s1_spec_exists_pair
          (s1_strict_grow hgrew.2.1 hroom1 (alloc.vec.Vec.deref all) hrepAll)
        rw [hsr] at hsr'
        obtain ⟨e1, e2⟩ := Prod.mk.inj (s1_ok_inj hsr')
        subst e1 e2
        have hhead : eval.steps.step ctx heap memo place 0#usize =
            (do
              let reads1 ← eval.steps.step_unit_loop1 reads sizes 0#usize
              let all ← eval.steps.step_unit_loop2 x os 0#usize
              let (s6, heap2) ← eval.outcomes.strict heap1 (alloc.vec.Vec.deref all)
              match s6 with
              | eval.outcomes.Strict.Values vs =>
                let dimension ← eval.context.Ctx.factors_dimension_narrow ctx
                  (alloc.vec.Vec.deref mexps)
                let sizes_only ← eval.copies.copy_tail (alloc.vec.Vec.deref vs)
                  (Slice.len (alloc.vec.Vec.deref factors))
                let (out, heap3) ← eval.units.unit_out ctx heap2 place.frame
                  (alloc.vec.Vec.deref exps) (alloc.vec.Vec.deref dimension)
                  (alloc.vec.Vec.deref sizes_only)
                match out with
                | none => fail Error.panic
                | some o => ok (eval.outcome.Stepped.Done reads1 o, heap3)
              | eval.outcomes.Strict.Violation o =>
                ok (eval.outcome.Stepped.Done reads1 o, heap2)) := by
          rw [unit_exec2 ctx heap memo place factors exps mexps reads names os sizes heap1 hszp
            (eval.steps.step ctx heap memo place 0#usize)
            (by rw [hexec, hgdef]; simp only [bind_ok])]
          rw [hg1def]
          simp only [bind_ok]
          rfl
        rw [hr1, ha] at hhead
        simp only [bind_ok] at hhead
        rw [hsr] at hhead
        simp only [bind_ok, uncurry] at hhead
        cases sr with
        | Violation o1 =>
          obtain ⟨hnall, -⟩ := hspec
          rw [hhead] at h
          have e3 := congrArg Prod.snd (s1_ok_inj h)
          simp only at e3
          subst e3
          refine grow_trans hG1 (hgS S fun y hy => hS y (List.mem_append_right _ ?_))
          cases hh : Outcome.combined (os' ++ osS') with
          | none => rw [hh] at hy; simp [srcsOf] at hy
          | some oo =>
            rw [hh] at hy
            have hstrict : strict (os' ++ osS') (fun vs => unitOut c Φ
                (fl.map fun f => (f.2.1, f.2.2.1)) (fl.map fun f => f.2.2.2)
                (c.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)))
                (vs.drop fl.length)) = some oo := by
              rw [strict_needed hnall]; exact hh
            rw [stepObjs_of_step (Step.unit hgets hgetsS hstrict)]
            exact srcsOf_sub_outObjs c Φ oo y hy
        | Values vs =>
          have hS1 : heap1 = heapS := (s1_strict_values_heap hsr).symm
          subst hS1
          obtain ⟨xs, hxs, hvsrep⟩ := hspec
          have hxsl : xs.length = (os' ++ osS').length := mapM_value_length hxs
          have hfl' : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
              NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) (alloc.vec.Vec.deref mexps).val
              (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)) := by
            rw [s1_deref_val, hmexps]
            exact forall₂_map_imp _ _ (fun f x h => ⟨h.2.1, h.2.2.2⟩) hFR
          have hmexpsl : (alloc.vec.Vec.deref mexps).val.length < nameLimit := by
            have := hfl'.length_eq
            simp only [List.length_map] at this
            omega
          obtain ⟨dimension, hdim, hdimRep⟩ := Helper.factorsDimNarrow_proof ctx heap c L memo es
            (alloc.vec.Vec.deref mexps) (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)) henv.core
            hmexpsl hfl' hfit
          have hvsl : (alloc.vec.Vec.deref vs).val.length = xs.length := by
            have := hvsrep.length_eq
            simpa [ids, s1_deref_val] using this
          have hlenS : (Slice.len (alloc.vec.Vec.deref factors)).val = fl.length := by
            exact (Slice.len_val _).trans hlenFS
          have hosl2 : os'.length ≤ (os' ++ osS').length := by simp
          have hosl : os'.length = fl.length := by rw [s1_gets_length hgets]; simp
          obtain ⟨so, hso, hsov⟩ := s1_spec_exists
            (copy_tail_spec (alloc.vec.Vec.deref vs) (Slice.len (alloc.vec.Vec.deref factors))
              (by rw [hlenS]; omega))
          have hfr1 : FrameRep ctx.program.exprs.nodes.val heap1 place.frame.val Φ :=
            Lists.frameMono hgrew.1 hfr
          have hexpsE : (alloc.vec.Vec.deref exps).val.map (·.val) = fl.map (·.2.2.2) := by
            rw [s1_deref_val, hexps, List.map_map]
            exact forall₂_map_eq _ _ (fun f x h => h.2.2.2.1) hFR
          have hvs : ValuesRep ctx.program.exprs.nodes.val heap1
              (alloc.vec.Vec.deref so) (xs.drop fl.length) := by
            unfold ValuesRep
            rw [s1_deref_val, hsov, hlenS, s1_deref_val, List.map_drop]
            exact List.forall₂_drop _ (by simpa [ids] using hvsrep)
          have hnl : (fl.map fun f => (f.2.1, f.2.2.1)).length =
              (fl.map fun f => f.2.2.2).length := by simp
          obtain ⟨⟨out, heap2⟩, huo, hg2⟩ := s1_spec_exists
            (unit_out_grow (c := c) (heap := heap1) hp henv.2.1.2.2.2.2 hW hgrew.2.1
              (by have := hgrew.2.2.1; unfold nameLimit at hfllen; omega) hfr1
              hexpsE (by rw [s1_deref_val]; exact hdimRep) hvs hnl)
          have hstrict : strict (os' ++ osS') (fun vs => unitOut c Φ
              (fl.map fun f => (f.2.1, f.2.2.1)) (fl.map fun f => f.2.2.2)
              (c.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)))
              (vs.drop fl.length)) = unitOut c Φ (fl.map fun f => (f.2.1, f.2.2.1))
                (fl.map fun f => f.2.2.2)
                (c.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)))
                (xs.drop fl.length) := strict_values hxs _
          rw [hdim] at hhead
          simp only [bind_ok] at hhead
          rw [hso] at hhead
          simp only [bind_ok] at hhead
          rw [huo] at hhead
          simp only [bind_ok] at hhead
          cases out with
          | none =>
            rw [hhead] at h
            exact absurd h (by simp)
          | some o2 =>
            rw [hhead] at h
            have e3 := congrArg Prod.snd (s1_ok_inj h)
            simp only at e3
            subst e3
            exact grow_trans hG1 (hg2 S fun y hy => hS y (List.mem_append_right _
              (optObjs_sub_stepObjs (π := ⟨Φ, .unit fl⟩)
                (fun o ho => Step.unit hgets hgetsS ho) hstrict y hy)))

/-- **`StepRefinesGrow.unitSize`**: `unit` and `sizeOf` add no cell besides the size frames of the
instances among the operands of `unit` and the objects of their outcome. -/
theorem stepGrow_unitSize : StepRefinesGrow.unitSize := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hfr, hex⟩ hfam - hhas hE s heap' hstep S hS
  cases e with
  | unit fl =>
    have hh : c.prog.HasExpr (.unit fl) := by
      rcases hhas with h | ⟨m, u, h⟩
      · exact h
      · cases h
    exact grow_unit henv hfr hex hh hE s heap' hstep S hS
  | sizeOf m u =>
    exact grow_sizeOf henv hfr hex s heap' hstep S fun x hx => hS x (List.mem_append_right _ hx)
  | _ => exact absurd hfam (by simp [Fam.unitSize])

end Lemma.Link
