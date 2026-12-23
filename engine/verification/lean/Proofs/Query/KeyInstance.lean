module
public import Proofs.Query.KeyFields
public import Proofs.Steps.StepKeyedLoop

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists
open Lemma.Link.WorldEnsure (table_room_spec)

/-! ## `instance_keys` -/

/-- What `reps_in_order` gives decides whether every key place has an outcome. -/
theorem looked_all {R : Place → ARec} {ps : List Place} {m : Nat}
    (hstop : m = ps.length ∨ ∃ σ, ps[m - 1]? = some σ ∧ 0 < m ∧ (R σ).rep.isEmptyB = true) :
    ((ps.take m).map fun σ => (R σ).rep).all (fun a => !a.isEmptyB) =
      ps.all (fun p => !(R p).rep.isEmptyB) := by
  rcases hstop with rfl | ⟨σ, hσ, hm, he⟩
  · simp [List.all_map, Function.comp_def]
  · have h1 : ps.all (fun p => !(R p).rep.isEmptyB) = false := by
      rw [Bool.eq_false_iff]
      intro hall
      have := List.all_eq_true.mp hall σ (List.mem_of_getElem? hσ)
      simp [he] at this
    rw [h1, Bool.eq_false_iff]
    intro hall
    have hmem : σ ∈ ps.take m := List.mem_iff_getElem?.mpr ⟨m - 1, by
      rw [List.getElem?_take]; simp only [show m - 1 < m by omega, ↓reduceIte]; exact hσ⟩
    have := List.all_eq_true.mp hall _ (List.mem_map_of_mem (f := fun σ => (R σ).rep) hmem)
    simp [he] at this

theorem fields_le_max {P : Program} {j : Instance} {ps : List Place}
    (call : keyPlaces P j = some ps) : ps.length ≤ P.maxKey := by
  have len := ListKeysProof.keyPlaces_length call
  obtain ⟨D,pick,_⟩ := Option.bind_eq_some_iff.mp call
  simp only [Program.keyLen,pick,Option.map_some,Option.some.injEq] at len
  rw [← len]
  exact key_le_kappa pick

structure InstanceCalls {M : Type} (frames : eval.cells.FrameBuffer M)
    (slots : plan.typing.Slot M eval.outcome.Place) (ids : eval.table.IndexBuffer M)
    (reps : plan.typing.Slot M eval.query.table.Rep)
    (live : M → Prop) (denied : M → eval.storage.Stop → Prop) (look : eval.query.astep.Look)
    (heap : eval.heap.Heap) (c : Ctx) (gv : List Place) (R : Place → ARec) (reads : Nat) : Prop where
  fields : ∀ i {j ps}, keyPlaces c.prog j = some ps →
    KeyFieldCalls frames slots live denied look.ctx i heap.cells.val.length ps.length
  store : ∀ {j ps}, keyPlaces c.prog j = some ps → KeyStore slots live denied (reads + ps.length)
  inputs : ∀ t, live t → ∀ {j ps h}, keyPlaces c.prog j = some ps →
    Kept look.ctx.program.exprs.nodes.val heap h → ∀ {keys : Slice eval.outcome.Place},
    List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val h) keys.val ps →
    eval.query.astep.lists.reps_in_order ids reps look keys t ⦃ r =>
      (live r.2 ∧ eval.query.astep.lists.reps_in_order directIds directReps look keys () =
        ok (r.1,()) ∧ (∀ e, r.1 = .Err e → ∃ q d σ, e = .Need q ∧ ps[d]? = some σ ∧
        PlaceRep look.ctx.program.exprs.nodes.val h q σ ∧ σ ∉ gv ∧
        ∀ σ' ∈ ps.take d, σ' ∈ gv ∧ (R σ').rep.isEmptyB = false) ∧
      ∀ xs, r.1 = .Ok xs → ∃ m ≤ ps.length, (∀ σ ∈ ps.take m, σ ∈ gv) ∧
        List.Forall₂ (RepRep look.ctx.program.exprs.nodes.val h) xs.val
          ((ps.take m).map fun σ => (R σ).rep) ∧ NonEmptyBefore R ps m ∧
        (m = ps.length ∨ ∃ σ, ps[m - 1]? = some σ ∧ 0 < m ∧ (R σ).rep.isEmptyB = true)) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2 reason ⦄

/-- **`instance_keys`** of the value id `x` of a value `u`: an instance whose key places all have an
outcome adds them to the run. -/
theorem instance_keys_with_storage {M : Type} {frames : eval.cells.FrameBuffer M}
    {slots : plan.typing.Slot M eval.outcome.Place} {ids : eval.table.IndexBuffer M}
    {reps : plan.typing.Slot M eval.query.table.Rep}
    {live : M → Prop} {denied : M → eval.storage.Stop → Prop} {state : M}
    (look : eval.query.astep.Look) {heap : eval.heap.Heap} {c : Ctx}
    (hpe : PureEnvR look.ctx heap c)
    {gv : List Place} {R : Place → ARec}
    {x : Usize} {u : Value} (hx : ValueRep look.ctx.program.exprs.nodes.val heap x.val u)
    {run : eval.query.astep.lists.KeyRun} {top0 : Bool} {rds : List Place}
    (hrun : RunRep look.ctx.program.exprs.nodes.val heap (repOf R) top0 run rds)
    (hKP : ∀ j, u = .inst j → ∃ ps, keyPlaces c.prog j = some ps)
    (calls : InstanceCalls frames slots ids reps live denied look heap c gv R run.reads.val.length)
    (start : live state) :
    eval.query.astep.lists.instance_keys frames ids slots reps heap look x run state ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧ CellsTo heap r.2.1 0 ∧
      r.2.1.cells.val.length ≤ heap.cells.val.length + c.prog.maxKey ∧
      ((live r.2.2.2 ∧
        eval.query.astep.lists.instance_keys plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer
          directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
          directReps heap look x run () = ok (r.1,r.2.1,r.2.2.1,()) ∧
        (∀ e, r.1 = .Err e → HaltOf look.ctx.program.exprs.nodes.val r.2.1 (fun σ => σ ∉ gv ∧
        ∃ j ps, u = .inst j ∧ keyPlaces c.prog j = some ps ∧ σ ∈ ps) e) ∧
      (∀ b, r.1 = .Ok b → b = valOk c.prog (repOf R) u ∧ r.2.2.1.every = run.every ∧
        RunRep look.ctx.program.exprs.nodes.val r.2.1 (repOf R) top0 r.2.2.1
          (rds ++ valKeys c.prog (repOf R) u) ∧
        ∀ j ps, u = .inst j → keyPlaces c.prog j = some ps → KeysLooked gv R ps)) ∨
       ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2.2 reason) ⦄ := by
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  unfold eval.query.astep.lists.instance_keys
  have hw := hpe.2.2.1
  have hcs := hpe.2.2.2.2.1
  have hc0 : CellsTo heap heap 0 := by unfold CellsTo; omega
  by_cases hu : ∃ I, u = .inst I
  · obtain ⟨I, rfl⟩ := hu
    obtain ⟨ps, hps⟩ := hKP I rfl
    obtain ⟨o, ho, k, rfl, hk⟩ := spec_imp_exists
      (kd_instance_of_value_inst (nodes := nodes) heap x I hx)
    rw [ho, bind_ok]
    dsimp only
    refine spec_bind (key_places_with_storage hpe hk hps (calls.fields k hps) start) ?_
    rintro ⟨r,heap1,t⟩ ⟨hg,hc,added,step⟩
    have length := fields_le_max hps
    have budget := added.trans (Nat.add_le_add_left length _)
    rcases step with ⟨active,replay,herr,hok⟩ | ⟨reason,eq,stop⟩
    case inr =>
      cases eq
      simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
      exact ⟨hg,hc,budget,.inr ⟨reason,rfl,stop⟩⟩
    dsimp only at hg hc replay herr hok
    simp only [replay,bind_ok,Std.uncurry_apply_pair]
    have stop : ∀ {e : eval.query.table.Halt} {S : Place → Prop}, e = .Stop .Index →
        HaltOf nodes heap1 S e := fun he => by subst he; rfl
    cases r with
    | Err e =>
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      exact ⟨hg,hc,budget,.inl ⟨active,trivial,fun e' he' => by cases he'; exact stop (herr e rfl),fun _ h => by cases h⟩⟩
    | Ok keys =>
    have hkeys := hok keys rfl
    simp only [QueryWorld.branch_ok', bind_ok]
    obtain ⟨r1,room1,hr1⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len keys))
    simp only [room1,bind_ok]
    cases r1 with
    | Err e =>
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      exact ⟨hg,hc,budget,.inl ⟨active,trivial,fun e' he' => by cases he'; exact stop hr1,fun _ h => by cases h⟩⟩
    | Ok _ =>
    have hkl : keys.val.length ≤ heapRoom := by simpa using hr1
    simp only [QueryWorld.branch_ok', bind_ok]
    obtain ⟨r2,room2,hr2⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len run.reads))
    simp only [room2,bind_ok]
    cases r2 with
    | Err e =>
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      exact ⟨hg,hc,budget,.inl ⟨active,trivial,fun e' he' => by cases he'; exact stop hr2,fun _ h => by cases h⟩⟩
    | Ok _ =>
    have hrl : run.reads.val.length ≤ heapRoom := by simpa using hr2
    simp only [QueryWorld.branch_ok', bind_ok]
    refine spec_bind (calls.inputs t active hps hg (keys := alloc.vec.Vec.deref keys)
      (by rw [deref_val]; exact hkeys)) ?_
    rintro ⟨r3,t1⟩ (⟨ready,inputs,herr3,hok3⟩ | ⟨reason,eq,halt⟩)
    case inr =>
      cases eq
      simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
      exact ⟨hg,hc,budget,.inr ⟨reason,rfl,halt⟩⟩
    dsimp only at inputs
    simp only [inputs,bind_ok,uncurry]
    cases r3 with
    | Err e =>
      obtain ⟨q, d, σ, rfl, hσ, hq, hσgv, -⟩ := herr3 e rfl
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      refine ⟨hg,hc,budget,.inl ⟨ready,trivial,fun e' he' => ?_,fun _ h => by cases h⟩⟩
      cases he'
      exact ⟨σ, hq, hσgv, I, ps, rfl, hps, List.mem_of_getElem? hσ⟩
    | Ok val =>
    obtain ⟨m, hm, hin, hreps, -, hstop⟩ := hok3 val rfl
    simp only [QueryWorld.branch_ok', bind_ok]
    have hlooked : KeysLooked gv R ps := by
      by_cases hml : m = ps.length
      · subst hml
        exact Or.inl fun σ hσ => hin σ (by rw [List.take_length]; exact hσ)
      · rcases hstop with h' | ⟨σ, hσ, hm0, he⟩
        · exact absurd h' hml
        · refine Or.inr ⟨m - 1, σ, hσ, he, fun σ' hσ' => hin σ' ?_⟩
          rwa [show m - 1 + 1 = m by omega] at hσ'
    have hlk : ∀ j ps', Value.inst I = .inst j → keyPlaces c.prog j = some ps' →
        KeysLooked gv R ps' := by
      rintro j ps' hj hps'
      cases hj
      rw [hps] at hps'
      cases hps'
      exact hlooked
    obtain ⟨⟨al,tp⟩,flags,hfl⟩ := spec_imp_exists (instance_flags_spec hreps)
    simp only [flags,bind_ok]
    simp only [Prod.mk.injEq] at hfl
    obtain ⟨hal, htp⟩ := hfl
    rw [looked_all hstop] at hal
    simp only [Std.uncurry_apply_pair]
    have hok' : valOk c.prog (repOf R) (.inst I) = al := by simp only [valOk, hps]; exact hal.symm
    cases al with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨hg,hc,budget,.inl ⟨ready,trivial,fun _ h => (by cases h),fun b hb => ?_⟩⟩
      cases hb
      refine ⟨hok'.symm, trivial, ?_, hlk⟩
      have : valKeys c.prog (repOf R) (.inst I) = [] := by
        simp only [valKeys, hps]
        rw [← hal]
        rfl
      rw [this, List.append_nil]
      exact hrun.mono hg.1
    | true =>
      have hml : m = ps.length := by
        rcases hstop with h' | ⟨σ, hσ, -, he⟩
        · exact h'
        · have := List.all_eq_true.mp hal.symm σ (List.mem_of_getElem? hσ)
          simp [he] at this
      subst hml
      rw [List.take_length] at htp
      simp only [↓reduceIte, ite_ok_or, bind_ok]
      refine spec_bind (instance_push_spec run.reads keys (by omega)
        (by rw [hkeys.length_eq]; exact calls.store hps) ready) ?_
      rintro ⟨res,v,t2⟩ (⟨eq,hv,live2⟩ | ⟨reason,eq,halt⟩)
      case inr =>
        cases eq
        exact (spec_ok _).mpr ⟨hg,hc,budget,.inr ⟨reason,rfl,halt⟩⟩
      cases eq
      simp only [uncurry,spec_ok]
      obtain ⟨⟨result,vals,⟨⟩⟩,push,⟨yes,len,_⟩ | ⟨_,_,fail⟩⟩ := spec_imp_exists
        (instance_push_spec (state := ()) run.reads keys (by omega) (direct_store _) trivial)
      case inr => exact fail.elim
      dsimp only at yes len
      subst result
      have agree : vals = v := by apply alloc.vec.Vec.ext; exact (len.trans hv.symm)
      subst vals
      simp only [push,uncurry,bind_ok]
      refine ⟨hg,hc,budget,.inl ⟨live2,trivial,fun _ h => (by cases h),fun b hb => ?_⟩⟩
      cases hb
      refine ⟨hok'.symm, trivial, ⟨?_, ?_⟩, hlk⟩
      all_goals
        have hvk : valKeys c.prog (repOf R) (.inst I) = ps := by
          simp only [valKeys, hps]
          rw [← hal]
          rfl
        rw [hvk]
      · dsimp only
        rw [hv]
        exact List.rel_append (hrun.mono hg.1).1 hkeys
      · dsimp only
        rw [hrun.2, htp, List.any_append, Bool.or_assoc]
        simp [List.any_map, Function.comp_def]
  · have hu' : ∀ I, u ≠ .inst I := fun I h => hu ⟨I, h⟩
    obtain ⟨o, ho, rfl⟩ := spec_imp_exists
      (kd_instance_of_value_other (nodes := nodes) heap x u hx hu')
    rw [ho, bind_ok]
    simp only [spec_ok,bind_ok]
    refine ⟨Kept.refl hw hcs,hc0,Nat.le_add_right _ _,.inl ⟨start,trivial,fun _ h => (by cases h),fun b hb => ?_⟩⟩
    cases hb
    have h1 : valOk c.prog (repOf R) u = false := by
      cases u <;> first | rfl | exact absurd rfl (hu' _)
    have h2 : valKeys c.prog (repOf R) u = [] := by
      cases u <;> first | rfl | exact absurd rfl (hu' _)
    rw [h1, h2, List.append_nil]
    exact ⟨rfl, trivial, hrun, fun j ps hj => absurd hj (hu' j)⟩

theorem direct_instance_calls (look : eval.query.astep.Look) {heap : eval.heap.Heap}
    (c : Ctx) {gv : List Place} {R : Place → ARec}
    (hn : WfExprs look.ctx.program.exprs.nodes.val)
    (hrr : ReadRepsRep look.ctx.program.exprs.nodes.val heap look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max) (reads : Nat) :
    InstanceCalls plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      directIds directReps (fun _ => True) (fun _ _ => False) look heap c gv R reads := by
  constructor
  · intro i j ps _
    exact direct_fields _ _ _ _
  · intro j ps _
    exact direct_store _
  · intro t _ j ps h _ kept keys positions
    obtain ⟨⟨r,⟨⟩⟩,call,answer⟩ := spec_imp_exists (reps_in_order_spec (look := look) hn
      kept.2.1 (readRepsRep_mono kept.1 hrr) hsz positions)
    rw [call,spec_ok]
    exact .inl ⟨trivial,rfl,answer⟩

end Lemma.Link.QueryLists
