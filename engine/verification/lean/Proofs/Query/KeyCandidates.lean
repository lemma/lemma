module
public import Proofs.Query.KeyInstance

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists
open Lemma.Link.WorldEnsure (table_room_spec)

open Lemma.plan.occurrences.Direct.Insts

theorem val_keys_length (P : Program) (R : Place → ARep) (u : Value) :
    (valKeys P R u).length ≤ P.maxKey := by
  unfold valKeys
  split
  · split
    · split
      · exact fields_le_max (by assumption)
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem candidates_length (P : Program) (R : Place → ARep) (us : List Value) :
    (us.flatMap (valKeys P R)).length ≤ us.length * P.maxKey := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := val_keys_length P R u
    omega

set_option maxHeartbeats 650000 in
/-- Each actual candidate pays for its own fields. A prior usable key does
    not suppress later reads or change the first missing field. -/
theorem candidates_with_storage {M : Type} {frames : eval.cells.FrameBuffer M}
    {slots : plan.typing.Slot M eval.outcome.Place} {ids : eval.table.IndexBuffer M}
    {reps : plan.typing.Slot M eval.query.table.Rep}
    {live : M → Prop} {denied : M → eval.storage.Stop → Prop} {state : M}
    (look : eval.query.astep.Look) {heap : eval.heap.Heap} {c : Ctx}
    (hpe : PureEnvR look.ctx heap c) {gv : List Place} {R : Place → ARec}
    {xs : Slice Usize} {us : List Value}
    (hxs : List.Forall₂ (fun (x : Usize) u => ValueRep look.ctx.program.exprs.nodes.val heap x.val u)
      xs.val us)
    {run : eval.query.astep.lists.KeyRun} {top0 : Bool} {rds : List Place} (keyed0 : Bool)
    (hrun : RunRep look.ctx.program.exprs.nodes.val heap (repOf R) top0 run rds)
    (hKP : ∀ j, Value.inst j ∈ us → ∃ ps, keyPlaces c.prog j = some ps)
    (calls : ∀ h n, Kept look.ctx.program.exprs.nodes.val heap h →
      h.cells.val.length + c.prog.maxKey ≤ heap.cells.val.length + us.length * c.prog.maxKey →
      n + c.prog.maxKey ≤ run.reads.val.length + us.length * c.prog.maxKey →
      InstanceCalls frames slots ids reps live denied look h c gv R n)
    (start : live state) :
    eval.query.astep.lists.instance_candidates frames ids slots reps heap look xs keyed0 run state ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧ CellsTo heap r.2.1 0 ∧
      r.2.1.cells.val.length ≤ heap.cells.val.length + us.length * c.prog.maxKey ∧
      ((live r.2.2.2 ∧
        eval.query.astep.lists.instance_candidates Lemma_irEvalCellsFrameBuffer directIds
        (Lemma_irPlanTypingSlot eval.outcome.Place) directReps heap look xs keyed0 run () =
          ok (r.1,r.2.1,r.2.2.1,()) ∧
        (∀ e, r.1 = .Err e → HaltOf look.ctx.program.exprs.nodes.val r.2.1 (fun σ => σ ∉ gv ∧
          ∃ j ps, Value.inst j ∈ us ∧ keyPlaces c.prog j = some ps ∧ σ ∈ ps) e) ∧
        (r.1 = .Ok () →
          r.2.2.1.every = (run.every && (keyed0 || us.any (valOk c.prog (repOf R)))) ∧
          RunRep look.ctx.program.exprs.nodes.val r.2.1 (repOf R) top0 r.2.2.1
            (rds ++ us.flatMap (valKeys c.prog (repOf R))) ∧
          ∀ u ∈ us, ∀ j ps, u = .inst j → keyPlaces c.prog j = some ps → KeysLooked gv R ps)) ∨
       ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2.2 reason) ⦄ := by
  set nodes := look.ctx.program.exprs.nodes.val
  let P := c.prog
  have hlen := hxs.length_eq
  generalize first : eval.query.astep.lists.instance_candidates Lemma_irEvalCellsFrameBuffer directIds
        (Lemma_irPlanTypingSlot eval.outcome.Place) directReps heap look xs keyed0 run () = direct
  unfold eval.query.astep.lists.instance_candidates at first
  unfold eval.query.astep.lists.instance_candidates eval.query.astep.lists.instance_candidates_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × Bool × eval.query.astep.lists.KeyRun × M × Usize =>
      us.length - x.2.2.2.2.val)
    (inv := fun x =>
      eval.query.astep.lists.instance_candidates_loop Lemma_irEvalCellsFrameBuffer directIds
        (Lemma_irPlanTypingSlot eval.outcome.Place) directReps x.1 look.ctx.program
        look.ctx.annotations look.ctx.tables look.ctx.request look.reps xs x.2.1 x.2.2.1 () x.2.2.2.2 =
          direct ∧ x.2.2.2.2.val ≤ us.length ∧ live x.2.2.2.1 ∧ Kept nodes heap x.1 ∧
      CellsTo heap x.1 0 ∧ x.1.cells.val.length ≤ heap.cells.val.length + x.2.2.2.2.val * P.maxKey ∧
      x.2.1 = (keyed0 || (us.take x.2.2.2.2.val).any (valOk P (repOf R))) ∧
      x.2.2.1.every = run.every ∧
      RunRep nodes x.1 (repOf R) top0 x.2.2.1
        (rds ++ (us.take x.2.2.2.2.val).flatMap (valKeys P (repOf R))) ∧
      ∀ u ∈ us.take x.2.2.2.2.val, ∀ j ps, u = .inst j → keyPlaces P j = some ps →
        KeysLooked gv R ps)
  · rintro ⟨h,kd,rn,s,j⟩ ⟨same,hj,active,hg,hc,size,hkd,hev,hrn,hlk⟩
    dsimp only at hj hg hc size hkd hev hrn hlk ⊢
    unfold eval.query.astep.lists.instance_candidates_loop at same
    rw [loop.eq_1] at same
    dsimp only [uncurry,eval.query.astep.lists.instance_candidates_loop.body] at same
    unfold eval.query.astep.lists.instance_candidates_loop.body
    by_cases hlt : j < Slice.len xs
    · have hlt' : j.val < us.length := by rw [← hlen]; scalar_tac
      obtain ⟨u, hu⟩ : ∃ u, us[j.val]? = some u := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨x, hxv, hxu⟩ := Lemma.Link.forall₂_getElem?' hxs hu
      simp only [hlt, ↓reduceIte]
      rw [typ_slice_index xs j x hxv,bind_ok]
      have hat : eval.query.astep.Look.mk (eval.context.Ctx.mk look.ctx.program
          look.ctx.annotations look.ctx.tables look.ctx.request) look.reps = look := rfl
      rw [hat]
      have allowance := Nat.mul_le_mul_right P.maxKey hlt'
      rw [Nat.succ_mul] at allowance
      have count := candidates_length P (repOf R) (us.take j.val)
      rw [List.length_take,min_eq_left hj] at count
      have read := hrn.1.length_eq
      rw [List.length_append,← hrun.1.length_eq] at read
      have alloc := calls h rn.reads.val.length hg (by change _ + P.maxKey ≤ _ + _ * P.maxKey; omega)
        (by change _ + P.maxKey ≤ _ + _ * P.maxKey; omega)
      refine spec_bind (instance_keys_with_storage look (kept_pureEnv hpe hg)
        (valueRep_mono (nodesMono_refl _) hg.1 hxu) hrn
        (fun j' hj' => hKP j' (hj' ▸ List.mem_of_getElem? hu)) alloc active) ?_
      rintro ⟨r,h1,rn1,t⟩ ⟨hg1,hc1,growth,result⟩
      dsimp only at hg1 hc1 growth result
      have hg' := hg.trans hg1
      have hc' : CellsTo heap h1 0 := by unfold CellsTo at *; omega
      change h1.cells.val.length ≤ h.cells.val.length + P.maxKey at growth
      have budget : h1.cells.val.length ≤ heap.cells.val.length + us.length * c.prog.maxKey := by
        change _ ≤ _ + _ * P.maxKey; omega
      rcases result with ⟨ready,ordinary,herr1,hok1⟩ | ⟨reason,eq,stop⟩
      case inr =>
        subst r
        simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
        exact ⟨hg',hc',budget,.inr ⟨reason,rfl,stop⟩⟩
      simp only [hlt,↓reduceIte,typ_slice_index xs j x hxv,bind_ok,hat,ordinary,uncurry] at same
      cases r with
      | Err e =>
        simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
        simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err'] at same
        refine ⟨hg',hc',budget,.inl ⟨ready,same.symm,fun e' he' => ?_,fun h => by cases h⟩⟩
        cases he'
        refine (herr1 e rfl).mono (heapExtends_refl _) ?_
        rintro σ ⟨hσ, j', ps, rfl, hps, hm⟩
        exact ⟨hσ, j', ps, List.mem_of_getElem? hu, hps, hm⟩
      | Ok al =>
        obtain ⟨hal, hev1, hrn1, hlk1⟩ := hok1 al rfl
        simp only [uncurry,QueryWorld.branch_ok',ite_ok_or,bind_ok]
        obtain ⟨j1, hje, hj1⟩ := Cursor.usize_succ (k := j) (by scalar_tac)
        rw [hje, bind_ok, spec_ok]
        dsimp only
        rw [hj1, Nat.succ_mul, Lemma.Link.QueryGraph.take_succ_of hu]
        simp only [QueryWorld.branch_ok',ite_ok_or,bind_ok,hje] at same
        refine ⟨⟨?_,by omega,ready,hg',hc',by omega,?_,hev1.trans hev,?_,?_⟩,by omega⟩
        · unfold eval.query.astep.lists.instance_candidates_loop
          simpa only [uncurry,eval.query.astep.lists.instance_candidates_loop.body,hat,ite_ok_or,bind_ok] using same
        · rw [hkd, hal, List.any_append]
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]
          rfl
        · rw [List.flatMap_append, ← List.append_assoc]
          simpa using hrn1
        · intro u' hu'
          rcases List.mem_append.mp hu' with hu' | hu'
          · exact hlk u' hu'
          · rw [List.mem_singleton.mp hu']
            exact hlk1
    · have hjl : j.val = us.length := by
        have : us.length ≤ j.val := by rw [← hlen]; scalar_tac
        omega
      rw [hjl, List.take_length] at hkd hrn hlk
      rw [hjl] at size
      cases every : rn.every <;>
        simp only [hlt,every,↓reduceIte,Bool.false_eq_true,bind_ok] at same <;>
        simp only [hlt,every,↓reduceIte,Bool.false_eq_true,spec_ok] <;>
        refine ⟨hg,hc,size,.inl ⟨active,same.symm,(fun _ h => by cases h),fun _ => ⟨?_,?_,hlk⟩⟩⟩
      · simp [← hev,every]
      · exact hrn
      · simp [← hev,every,hkd,P]
      · exact hrn
  · exact ⟨first,by simp,start,Kept.refl hpe.2.2.1 hpe.2.2.2.2.1,by unfold CellsTo; dsimp only; omega,
      by simp,by simp,rfl,by simpa using hrun,by simp⟩

end Lemma.Link.QueryLists
