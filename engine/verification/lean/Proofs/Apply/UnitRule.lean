module
public import Proofs.Apply.UnitExec
public import Proofs.Apply.UnitFacts
public import Proofs.Steps.ListsStepGather
public import Proofs.Steps.PureOutcomesR
public import Proofs.Steps.GivenAmountBase
public import Proofs.F1.Dims

/-! Package R4: the rule of `unit` (`StepRefines.unitSize`, the unit half). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Apply

open Lemma.Ir Lemma.Link Lemma.Link.Lists Lemma.Link.F1

theorem gets_ext {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v) :
    ∀ {ps : List Place} {os : List Outcome}, Gets M ps os → Gets M' ps os
  | _, _, .nil => .nil
  | _, _, .cons hm hr => .cons (hext _ _ hm) (gets_ext hext hr)

theorem mapM_value_length : ∀ {os : List Outcome} {xs : List Value},
    os.mapM Outcome.value? = some xs → xs.length = os.length
  | [], _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | o :: os, xs, h => by
    cases o with
    | val v =>
      cases hh : os.mapM Outcome.value? with
      | none => simp [List.mapM_cons, Outcome.value?, hh] at h
      | some ys =>
        have h' : v :: ys = xs := by simpa [List.mapM_cons, Outcome.value?, hh] using h
        subst h'
        simp [mapM_value_length hh]
    | violation S hS => simp [List.mapM_cons, Outcome.value?] at h

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} (g : α → γ) (h : β → γ)
    (hs : ∀ a b, R a b → g a = h b) {l : List α} {m : List β}
    (H : List.Forall₂ R l m) : l.map g = m.map h := by
  induction H with
  | nil => rfl
  | cons hr _ ih => simp [hs _ _ hr, ih]

theorem forall₂_map_imp {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} (g : α → γ)
    (h : β → δ) (hs : ∀ a b, R a b → S (g a) (h b)) {l : List α} {m : List β}
    (H : List.Forall₂ R l m) : List.Forall₂ S (l.map g) (m.map h) := by
  induction H with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (hs _ _ hr) ih

/-- The end of the rule of a unit: every read is in the memo, and the rule is done. -/
theorem unit_finish {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {fl : List (Expr × Nat × Nat × Int)} (henv : StepEnv ctx heap c L memo es)
    (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome) (heapF : eval.heap.Heap)
    (os' osS' : List Outcome)
    (hexecD : eval.steps.step ctx heap memo place 0#usize = ok (.Done rs o, heapF))
    (hgF : Grew ctx.program.exprs.nodes.val heap heapF (fl.length + 3))
    (hrsRep : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heapF) rs.val
      ((fl.map fun f => (⟨Φ, f.1⟩ : Place)) ++ sizePlaces (fl.map fun f => (f.2.1, f.2.2.1)) os'))
    (hgets : Gets (Memo.ofEntries es) (fl.map fun f => (⟨Φ, f.1⟩ : Place)) os')
    (hgetsS : Gets (Memo.ofEntries es) (sizePlaces (fl.map fun f => (f.2.1, f.2.2.1)) os') osS')
    (hFs : ∃ o', strict (os' ++ osS') (fun vs => unitOut c Φ (fl.map fun f => (f.2.1, f.2.2.1))
        (fl.map fun f => f.2.2.2)
        (c.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)))
        (vs.drop fl.length)) = some o' ∧
      OutcomeRep ctx.program.exprs.nodes.val heapF o o')
    (hFc : ∀ o', strict (os' ++ osS') (fun vs => unitOut c Φ (fl.map fun f => (f.2.1, f.2.2.1))
        (fl.map fun f => f.2.2.2)
        (c.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)))
        (vs.drop fl.length)) = some o' →
      OutcomeRep ctx.program.exprs.nodes.val heapF o o') :
    S1Body ctx heap c memo es place ⟨Φ, .unit fl⟩ := by
  have hsm := s1_env_small henv
  obtain ⟨o', hso, hor⟩ := hFs
  have hdone : DoneRep ctx.program.exprs.nodes.val heapF rs o
      ((fl.map fun f => (⟨Φ, f.1⟩ : Place)) ++ sizePlaces (fl.map fun f => (f.2.1, f.2.2.1)) os')
      o' := ⟨hrsRep, hor⟩
  refine ⟨?_, ?_⟩
  · intro s' heap' h
    rw [hexecD] at h
    have h' := s1_ok_inj h
    injection h' with h1 h2
    subst h1 h2
    refine ⟨hgF.1, hgF.2.1, hgF.2.2.2 hsm, ⟨_, _, hdone⟩, ?_⟩
    intro rs'' o'' hd
    have e1 := Lists.placesFun hd.1 hdone.1
    have e2 := Lists.outcomeFun hd.2 hdone.2
    subst e1 e2
    refine ⟨Step.unit hgets hgetsS hso, ?_⟩
    have := hgF.2.2.1
    simp only [shapeCost]
    omega
  · intro M' rs' o'' hext hs _
    cases hs with
    | @unit _ _ osM osSM _ hgM hsM hoM =>
      obtain rfl : os' = osM := (s1_gets_fun hgM (gets_ext hext hgets)).symm
      obtain rfl : osS' = osSM := (s1_gets_fun hsM (gets_ext hext hgetsS)).symm
      have := hFc _ hoM
      have hdone' : DoneRep ctx.program.exprs.nodes.val heapF rs o
          ((fl.map fun f => (⟨Φ, f.1⟩ : Place)) ++
            sizePlaces (fl.map fun f => (f.2.1, f.2.2.1)) os') o'' := ⟨hrsRep, this⟩
      refine ⟨fun _ => ⟨rs, o, heapF, hexecD, hdone'⟩, fun hn => absurd ?_ hn⟩
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact s1_gets_mem hgets hr
      · exact s1_gets_mem hgetsS hr

theorem rule_unit {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {fl : List (Expr × Nat × Nat × Int)} (henv : StepEnv ctx heap c L memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hex : ExprRep ctx.program.exprs.nodes.val place.expr.val (.unit fl))
    (hhas : c.prog.HasExpr (.unit fl))
    (hE : StepSide c (Memo.ofEntries es) ⟨Φ, .unit fl⟩) :
    S1Body ctx heap c memo es place ⟨Φ, .unit fl⟩ := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hp : ProgramRep ctx.program c.prog := henv.1.1
  have hW : WfProgram ctx.program := henv.2.1.1
  have hroomE := henv.2.2.2.2.2.2.2.1
  unfold HeapRoom at hroomE
  have hsm := s1_env_small henv
  have hR := henv.2.2.1
  have hS := henv.2.2.2.2.1
  have hA := henv.2.2.2.2.2.2.1
  have hcnt := counted_expr hR hhas
  have hfllen : fl.length < nameLimit := by
    have := hcnt.1
    simpa [Expr.parts] using this
  have hfit := hE.unitFits fl rfl
  cases hex with
  | @unit i factors fl' hn hf =>
    have hFR := factors_forall₂ hf
    have hlenF : factors.val.length = fl.length := hFR.length_eq
    have hlenFS : (alloc.vec.Vec.deref factors).val.length = fl.length := by
      rw [s1_deref_val]; exact hlenF
    -- the first loop
    obtain ⟨⟨exprs, names, exps, mexps⟩, hl0, hexprs, hnames, hexps, hmexps⟩ := s1_spec_exists
      (unit_loop0_spec (alloc.vec.Vec.deref factors) (alloc.vec.Vec.new Usize)
        (alloc.vec.Vec.new (Usize × Usize)) (alloc.vec.Vec.new I64)
        (alloc.vec.Vec.new (Usize × I64)) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
        (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]))
    rw [s1_deref_val] at hexprs hnames hexps hmexps
    have hexprsRep : List.Forall₂ (fun (x : Usize) (e : Expr) => ExprRep ctx.program.exprs.nodes.val x.val e)
        (alloc.vec.Vec.deref exprs).val (fl.map (·.1)) := by
      rw [s1_deref_val, hexprs]
      exact forall₂_map_imp _ _ (fun f x h => h.1) hFR
    obtain ⟨reads, hreads, hrl⟩ := s1_spec_exists (f1_places_of place.frame (alloc.vec.Vec.deref exprs))
    have hreadsRep : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) reads.val
        (fl.map fun f => (⟨Φ, f.1⟩ : Place)) := by
      rw [hrl]
      have := f1_places_rep hfr hexprsRep
      simpa [List.map_map, Function.comp_def] using this
    have hexec := unit_exec ctx heap memo place factors hn exprs names exps mexps hl0 reads hreads
    obtain ⟨hg1, hg2, hg3, ⟨g, hgdef⟩, hg5⟩ := helper_gather ctx heap c L memo es
      (alloc.vec.Vec.deref reads) (fl.map fun f => (⟨Φ, f.1⟩ : Place)) henv.core
      (by simpa [s1_deref_val] using hreadsRep)
    cases g with
    | Need q =>
      have hexecN : eval.steps.step ctx heap memo place 0#usize = ok (.Need q 0#usize, heap) := by
        rw [hexec, hgdef]
        simp only [bind_ok]
      refine ⟨?_, ?_⟩
      · intro s' heap' h
        rw [hexecN] at h
        have h' := s1_ok_inj h
        injection h' with h1 h2
        subst h1 h2
        exact ⟨HeapSpec.heapExtends_refl _, hwf, hsm, hg5 q hgdef, by omega⟩
      · intro M' rs' o' hext hs _
        cases hs with
        | @unit _ _ osM osSM _ hgM hsM hoM =>
          refine ⟨fun hc => ?_, fun _ => ?_⟩
          · obtain ⟨osx, hgx⟩ := s1_gets_of_mem (fun r hr => hc r (List.mem_append_left _ hr))
            obtain ⟨os, hos, _⟩ := hg2 osx hgx
            rw [hgdef] at hos
            cases Result.ok_injective hos
          · obtain ⟨πq, hπq⟩ := hg5 q hgdef
            obtain ⟨pre, post, hps, hM, hpre⟩ := hg3 q hgdef πq hπq
            exact ⟨q, 0#usize, heap, πq, hexecN, hπq, pre,
              post ++ sizePlaces (fl.map fun f => (f.2.1, f.2.2.1)) osM, by rw [hps]; simp, hM, hpre⟩
    | Got os =>
      obtain ⟨os', hosrep, hgets⟩ := hg1 os hgdef
      have hosl : os'.length = fl.length := by rw [s1_gets_length hgets]; simp
      have hnamesRep : List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) =>
          NatRep p.1 q.1 ∧ NatRep p.2 q.2) (alloc.vec.Vec.deref names).val
          (fl.map fun f => (f.2.1, f.2.2.1)) := by
        rw [s1_deref_val, hnames]
        exact forall₂_map_imp _ _ (fun f x h => ⟨h.2.1, h.2.2.1⟩) hFR
      have hzl : ((fl.map fun f => (f.2.1, f.2.2.1)).zip os').length = fl.length := by
        simp [List.length_zip, hosl]
      have hnamesl : (alloc.vec.Vec.deref names).val.length = fl.length := by
        have := hnamesRep.length_eq
        simpa using this
      obtain ⟨⟨sizes, heap1⟩, hsz, hgrew, hsizesRep⟩ := s1_spec_exists
        (size_places_loop_spec' hwf henv.2.1.2.2.2.2 (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref os)
          (fl.map fun f => (f.2.1, f.2.2.1)) os' hnamesRep (by simpa [s1_deref_val] using hosrep)
          (unit_size_nodes hp (hE.unitSizes fl _ rfl hgets)) (by
            unfold nameLimit at hfllen
            omega))
      simp only at hgrew hsizesRep
      have hszp : eval.units.size_places ctx heap (alloc.vec.Vec.deref names)
          (alloc.vec.Vec.deref os) = ok (sizes, heap1) := by
        unfold eval.units.size_places
        exact hsz
      rw [hzl] at hgrew
      have hE1 := ga_stepEnv_ext henv.core hgrew.1 hgrew.2.1
      obtain ⟨hh1, hh2, hh3, ⟨g1, hg1def⟩, hh5⟩ := helper_gather ctx heap1 c L memo es
        (alloc.vec.Vec.deref sizes) (sizePlaces (fl.map fun f => (f.2.1, f.2.2.1)) os') hE1
        (by simpa [s1_deref_val] using hsizesRep)
      cases g1 with
      | Need p =>
        have hexecN : eval.steps.step ctx heap memo place 0#usize = ok (.Need p 0#usize, heap1) := by
          rw [unit_exec2 ctx heap memo place factors exps mexps reads names os sizes heap1 hszp
            (eval.steps.step ctx heap memo place 0#usize) (by rw [hexec, hgdef]; simp only [bind_ok])]
          rw [hg1def]
          simp only [bind_ok]
        refine ⟨?_, ?_⟩
        · intro s' heap' h
          rw [hexecN] at h
          have h' := s1_ok_inj h
          injection h' with h1 h2
          subst h1 h2
          refine ⟨hgrew.1, hgrew.2.1, hgrew.2.2.2 hsm, hh5 p hg1def, ?_⟩
          have := hgrew.2.2.1
          simp only [shapeCost]
          omega
        · intro M' rs' o' hext hs _
          cases hs with
          | @unit _ _ osM osSM _ hgM hsM hoM =>
            obtain rfl : os' = osM := (s1_gets_fun hgM (gets_ext hext hgets)).symm
            refine ⟨fun hc => ?_, fun _ => ?_⟩
            · obtain ⟨osx, hgx⟩ := s1_gets_of_mem (fun r hr => hc r (List.mem_append_right _ hr))
              obtain ⟨xs, hxs, _⟩ := hh2 osx hgx
              rw [hg1def] at hxs
              cases Result.ok_injective hxs
            · obtain ⟨πp, hπp⟩ := hh5 p hg1def
              obtain ⟨pre, post, hsplit, hM, hpre⟩ := hh3 p hg1def πp hπp
              refine ⟨p, 0#usize, heap1, πp, hexecN, hπp, (fl.map fun f => (⟨Φ, f.1⟩ : Place)) ++ pre,
                post, by rw [hsplit]; simp, hM, ?_⟩
              intro r hr
              rcases List.mem_append.mp hr with hr | hr
              · exact s1_gets_mem hgets hr
              · exact hpre r hr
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
          omega
        have hmax : 2 ^ 45 ≤ Usize.max := by omega
        obtain ⟨reads1, hr1, hr1v⟩ := s1_spec_exists
          (unit_loop1_spec reads sizes 0#usize (by simp) (by unfold nameLimit at hfllen; omega))
        obtain ⟨all, ha, hav⟩ := s1_spec_exists
          (unit_loop2_spec x os 0#usize (by simp) (by unfold nameLimit at hfllen; omega))
        replace hr1v : reads1.val = reads.val ++ sizes.val := by simpa using hr1v
        replace hav : all.val = os.val ++ x.val := by simpa using hav
        have hpeR : PureEnvR ctx heap1 c :=
          ⟨hp, hW, hgrew.2.1, henv.2.2.2.1, hgrew.2.2.2 hsm, henv.2.1.2.2.2.2⟩
        have hosM : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap1) os.val os' :=
          hosrep.imp (fun _ _ h => Lists.outcomeMono hgrew.1 h)
        have hrepAll : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap1)
            (alloc.vec.Vec.deref all).val (os' ++ osS') := by
          rw [s1_deref_val, hav]
          exact List.rel_append hosM hxrep
        obtain ⟨sr, heapS, hsr, hgS, hspec⟩ := pure_strict_r ctx heap1 c (alloc.vec.Vec.deref all)
          (os' ++ osS') hpeR (by have := hgrew.2.2.1; unfold nameLimit at hfllen; omega) hrepAll
        have hrsRep : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1)
            reads1.val ((fl.map fun f => (⟨Φ, f.1⟩ : Place)) ++
              sizePlaces (fl.map fun f => (f.2.1, f.2.2.1)) os') := by
          rw [hr1v]
          exact List.rel_append (Lists.placesMono hgrew.1 hreadsRep) hsizesRep
        have hgrew2 : Grew ctx.program.exprs.nodes.val heap heapS (fl.length + 3) :=
          (hgrew.trans hgS).mono (by omega)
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
            (eval.steps.step ctx heap memo place 0#usize) (by rw [hexec, hgdef]; simp only [bind_ok])]
          rw [hg1def]
          simp only [bind_ok]
          rfl
        rw [hr1, ha] at hhead
        simp only [bind_ok] at hhead
        rw [hsr] at hhead
        simp only [bind_ok, uncurry] at hhead
        cases sr with
        | Violation o1 =>
          obtain ⟨hnall, hneed⟩ := hspec
          have hexecD : eval.steps.step ctx heap memo place 0#usize =
              ok (.Done reads1 o1, heapS) := hhead
          obtain ⟨oo, hoo, hor⟩ : ∃ oo, Outcome.combined (os' ++ osS') = some oo ∧
              OutcomeRep ctx.program.exprs.nodes.val heapS o1 oo := by
            cases hh : Outcome.combined (os' ++ osS') with
            | none => rw [hh] at hneed; exact absurd hneed (by simp [OptOutcomeRep])
            | some oo => rw [hh] at hneed; exact ⟨oo, rfl, hneed⟩
          refine unit_finish henv reads1 o1 heapS os' osS' hexecD hgrew2
            (Lists.placesMono hgS.1 hrsRep) hgets hgetsS
            ⟨oo, by rw [strict_needed hnall]; exact hoo, hor⟩ ?_
          intro o' ho'
          rw [strict_needed hnall, hoo] at ho'
          cases Option.some.inj ho'
          exact hor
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
          obtain ⟨⟨out, heap2⟩, huo, hg2, hrep2⟩ := s1_spec_exists
            (unit_out_spec (heap := heap1) hp henv.2.1.2.2.2.2 hW hgrew.2.1 (hgrew.2.2.2 hsm)
              (by have := hgrew.2.2.1; unfold nameLimit at hfllen; omega) hfr1
              hexpsE (by rw [s1_deref_val]; exact hdimRep) hvs hnl)
          simp only at hg2 hrep2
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
            have hexecF : eval.steps.step ctx heap memo place 0#usize = fail Error.panic := hhead
            have hn0 : unitOut c Φ (fl.map fun f => (f.2.1, f.2.2.1)) (fl.map fun f => f.2.2.2)
                (c.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)))
                (xs.drop fl.length) = none := by
              cases hh : unitOut c Φ (fl.map fun f => (f.2.1, f.2.2.1)) (fl.map fun f => f.2.2.2)
                  (c.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)))
                  (xs.drop fl.length) with
              | none => rfl
              | some oo => rw [hh] at hrep2; exact absurd hrep2 (by simp [OptOutcomeRep])
            refine ⟨fun s' heap' h => ?_, ?_⟩
            · rw [hexecF] at h
              exact absurd h (by simp)
            · intro M' rs' o' hext hs _
              cases hs with
              | @unit _ _ osM osSM _ hgM hsM hoM =>
                obtain rfl : os' = osM := (s1_gets_fun hgM (gets_ext hext hgets)).symm
                obtain rfl : osS' = osSM := (s1_gets_fun hsM (gets_ext hext hgetsS)).symm
                rw [hstrict, hn0] at hoM
                exact absurd hoM (by simp)
          | some o2 =>
            have hexecD : eval.steps.step ctx heap memo place 0#usize =
                ok (.Done reads1 o2, heap2) := hhead
            obtain ⟨o', hso', hor⟩ : ∃ o', unitOut c Φ (fl.map fun f => (f.2.1, f.2.2.1))
                (fl.map fun f => f.2.2.2)
                (c.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)))
                (xs.drop fl.length) = some o' ∧
                OutcomeRep ctx.program.exprs.nodes.val heap2 o2 o' := by
              cases hh : unitOut c Φ (fl.map fun f => (f.2.1, f.2.2.1)) (fl.map fun f => f.2.2.2)
                  (c.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)))
                  (xs.drop fl.length) with
              | none => rw [hh] at hrep2; exact absurd hrep2 (by simp [OptOutcomeRep])
              | some oo => rw [hh] at hrep2; exact ⟨oo, rfl, hrep2⟩
            refine unit_finish henv reads1 o2 heap2 os' osS' hexecD
              ((hgrew.trans hg2).mono (by omega)) (Lists.placesMono hg2.1 hrsRep) hgets hgetsS
              ⟨o', by rw [hstrict]; exact hso', hor⟩ ?_
            intro o'' ho''
            rw [hstrict, hso'] at ho''
            cases Option.some.inj ho''
            exact hor

end Lemma.Link.Apply

namespace Lemma.Link

open Lemma.Ir

theorem stepRefines_unitSize_proof : StepRefines.unitSize := by
  refine (s1_stepAt_iff Fam.unitSize).mpr ?_
  intro ctx heap c L memo es place π henv hπ hfam hnum hhas hE
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | unit fl =>
    have hh : c.prog.HasExpr (.unit fl) := by
      rcases hhas with h | ⟨m, u, h⟩
      · exact h
      · cases h
    exact Apply.rule_unit henv hfr hex hh hE
  | sizeOf m u => exact Apply.rule_sizeOf henv hfr hex
  | _ => exact absurd hfam (by simp [Fam.unitSize])

end Lemma.Link
