module
public import Proofs.Query.KeyElement

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists
open Lemma.Link.WorldEnsure (table_room_spec)

/-! ## `keys_of_list` -/

/-- What the elements `ts` read, when every one may be keyed. -/
def listReads (P : Program) (R : Place → ARep) (ts : List Thunk) : List Place :=
  ts.flatMap (elemReads P R)

/-- What the collection over a list gives without an error: every element may be keyed and the run
holds what they read, or an element looked up may not be keyed. -/
def ListRun (nodes : List ir.program.Node) (heap : eval.heap.Heap) (gv : List Place)
    (R : Place → ARec) (P : Program) (top0 : Bool) (ts : List Thunk)
    (run : eval.query.astep.lists.KeyRun) : Prop :=
  (run.every = true ∧ RunRep nodes heap (repOf R) top0 run (listReads P (repOf R) ts) ∧
    ∀ t ∈ ts, ElemLooked gv R P t ∧ elemOk P (repOf R) t = true) ∨
  (run.every = false ∧ ∃ t ∈ ts, ElemLooked gv R P t ∧ elemOk P (repOf R) t = false)

/-- **`keys_of_list`** of a list `v` with the elements `ts`, from a run that holds nothing. -/
theorem list_with_storage {M : Type} {rows : eval.cells.RowBuffer M}
    {frames : eval.cells.FrameBuffer M} {slots : plan.typing.Slot M eval.outcome.Place}
    {ids : eval.table.IndexBuffer M} {reps : plan.typing.Slot M eval.query.table.Rep}
    {live : M → Prop} {denied : M → eval.storage.Stop → Prop} {state : M}
    (look : eval.query.astep.Look) {heap : eval.heap.Heap} {c : Ctx}
    (hn : WfExprs look.ctx.program.exprs.nodes.val) (hpe : PureEnvR look.ctx heap c)
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep look.ctx.program.exprs.nodes.val heap look.reps gv R)
    {v : Usize} {xv : Value} {ts : List Thunk}
    (hv : ValueRep look.ctx.program.exprs.nodes.val heap v.val xv) (hts : xv.asList? = some ts)
    (hcap : heap.cells.val.length ≤ heapRoom)
    {run : eval.query.astep.lists.KeyRun} {top0 : Bool}
    (hrun : RunRep look.ctx.program.exprs.nodes.val heap (repOf R) top0 run [])
    (hev : run.every = true)
    (hKP : ∀ t ∈ ts, (∀ ρ ∈ t.reads, ρ ∈ gv) →
      ∀ j, Value.inst j ∈ elemVals (repOf R) t → ∃ ps, keyPlaces c.prog j = some ps)
    (cost : Nat)
    (bound : ∀ t ∈ ts, (∀ ρ ∈ t.reads, ρ ∈ gv) →
      2 + (elemVals (repOf R) t).length * c.prog.maxKey ≤ cost)
    (calls : ∀ (k : Usize) t h n, ts[k.val]? = some t →
      Kept look.ctx.program.exprs.nodes.val heap h →
      h.cells.val.length ≤ heap.cells.val.length + k.val * cost → n ≤ k.val * cost →
      ElementCalls rows frames slots ids reps live denied look h c gv R v k t n)
    (start : live state) :
    eval.query.astep.lists.keys_of_list rows frames ids slots reps heap look v run state ⦃ r =>
      (live r.2.2.2 ∧ eval.query.astep.lists.keys_of_list Lemma.Link.Lists.directRows
        plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer directIds
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) directReps heap look v run () =
          ok (r.1,r.2.1,r.2.2.1,()) ∧ Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
      (2 ≤ cost → r.2.1.cells.val.length ≤ heap.cells.val.length + ts.length * cost) ∧
      (r.1 = .Ok () → r.2.2.1.every = true →
        r.2.1.cells.val.length ≤ heap.cells.val.length + ts.length * cost ∧
        r.2.2.1.reads.val.length ≤ ts.length * cost) ∧
      (∀ e, r.1 = .Err e → HaltOf look.ctx.program.exprs.nodes.val r.2.1
        (fun σ => ∃ t ∈ ts, KeyMiss gv R c.prog t σ) e) ∧
      (r.1 = .Ok () →
        ListRun look.ctx.program.exprs.nodes.val r.2.1 gv R c.prog top0 ts r.2.2.1)) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2.2 reason ⦄ := by
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hlen : ts.length ≤ stepRoom := asList_len_of_small hpe.2.2.2.2.1 hv hts
  generalize first : eval.query.astep.lists.keys_of_list Lemma.Link.Lists.directRows
        plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer directIds
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) directReps heap look v run () = direct
  unfold eval.query.astep.lists.keys_of_list at first
  unfold eval.query.astep.lists.keys_of_list
  obtain ⟨n, hne, hnl⟩ := spec_imp_exists (length_spec (nodes := nodes) (heap := heap) v hv hts)
  rw [hne, bind_ok] at first ⊢
  unfold eval.query.astep.lists.keys_of_list_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.astep.lists.KeyRun × M × Usize =>
      ts.length - x.2.2.2.val)
    (inv := fun x =>
      eval.query.astep.lists.keys_of_list_loop Lemma.Link.Lists.directRows
        plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer directIds
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) directReps x.1
        look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps
        v x.2.1 () n x.2.2.2 = direct ∧ x.2.2.2.val ≤ ts.length ∧ Kept nodes heap x.1 ∧
      x.1.cells.val.length ≤ heapRoom + 1 + 2 * x.2.2.2.val ∧
      live x.2.2.1 ∧ x.1.cells.val.length ≤ heap.cells.val.length + x.2.2.2.val * cost ∧
      (x.2.1.every = true → x.2.1.reads.val.length ≤ x.2.2.2.val * cost) ∧
      ListRun nodes x.1 gv R c.prog top0 (ts.take x.2.2.2.val) x.2.1)
  · rintro ⟨h, rn, mid, k⟩ ⟨same,hk, hg, hc, active, added, read, hrn⟩
    dsimp only at hk hg hc active added read hrn ⊢
    unfold eval.query.astep.lists.keys_of_list_loop at same
    rw [loop.eq_1] at same
    dsimp only [uncurry,eval.query.astep.lists.keys_of_list_loop.body] at same
    unfold eval.query.astep.lists.keys_of_list_loop.body
    rcases hrn with ⟨hev1, hrn, hall⟩ | ⟨hev1, t, ht, hlk, hno⟩
    · simp only [hev1, ↓reduceIte]
      by_cases hlt : k < n
      · have hlt' : k.val < ts.length := by scalar_tac
        obtain ⟨t, ht⟩ : ∃ t, ts[k.val]? = some t := ⟨_, List.getElem?_eq_getElem hlt'⟩
        simp only [hlt, ↓reduceIte]
        have hat : eval.query.astep.Look.mk (eval.context.Ctx.mk look.ctx.program
            look.ctx.annotations look.ctx.tables look.ctx.request) look.reps = look := rfl
        rw [hat]
        refine spec_bind (element_with_storage look hn (kept_pureEnv hpe hg)
          (readRepsRep_mono hg.1 hrr) (valueRep_mono (nodesMono_refl _) hg.1 hv) hts ht hrn
          (by omega) (hKP t (List.mem_of_getElem? ht))
          (calls k t h _ ht hg added (read hev1)) active) ?_
        rintro ⟨r, heap1, run1,next⟩ (⟨valid,ordinary,hg1,hc1,le,picked,herr,hok⟩ | ⟨reason,no,stop⟩)
        case inr =>
          dsimp only at no
          subst r
          simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
          exact .inr ⟨reason,rfl,stop⟩
        dsimp only at valid ordinary hg1 hc1 le picked herr hok
        simp only [Std.uncurry_apply_pair]
        have hg' := hg.trans hg1
        simp only [hev1,hlt,↓reduceIte,hat,ordinary,uncurry,bind_ok] at same
        cases r with
        | Err e =>
          simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
          simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err'] at same
          refine .inl ⟨valid,same.symm,hg',?_,(fun bad => by cases bad),(fun e' he' => ?_), fun h => by cases h⟩
          · intro two
            have step := Nat.mul_le_mul_right cost hlt'
            rw [Nat.succ_mul] at step
            rcases picked with early | given
            · omega
            have := bound t (List.mem_of_getElem? ht) given
            omega
          cases he'
          exact (herr e rfl).mono (heapExtends_refl _) fun σ hσ =>
            ⟨t, List.mem_of_getElem? ht, hσ⟩
        | Ok _ =>
          obtain ⟨hev2, hrn2, hlk2⟩ := hok rfl
          simp only [QueryWorld.branch_ok', bind_ok]
          obtain ⟨k1, hke, hk1⟩ := Cursor.usize_succ (k := k) (by scalar_tac)
          rw [hke, bind_ok, spec_ok]
          have pay := bound t (List.mem_of_getElem? ht) hlk2.1
          have row : t.reads.length ≤ 1 := by cases t <;> simp [Thunk.reads]
          simp only [QueryWorld.branch_ok',bind_ok,hke] at same
          refine ⟨⟨same,by dsimp only; omega, hg', by dsimp only; unfold CellsTo at hc1; omega, valid,
            by dsimp only; rw [hk1,Nat.succ_mul]; omega, ?_, ?_⟩,
            by dsimp only; omega⟩
          · intro _
            dsimp only
            have prev := read hev1
            rw [hrn.1.length_eq] at prev
            rw [hrn2.1.length_eq,List.length_append,elemReads,List.length_append,hk1,Nat.succ_mul]
            have := candidates_length c.prog (repOf R) (elemVals (repOf R) t)
            omega
          dsimp only
          rw [hk1, Lemma.Link.QueryGraph.take_succ_of ht]
          rw [hev1, Bool.true_and] at hev2
          cases hok2 : elemOk c.prog (repOf R) t with
          | true =>
            refine Or.inl ⟨by rw [hev2, hok2], ?_, fun t' ht' => ?_⟩
            · simpa [listReads] using hrn2
            · rcases List.mem_append.mp ht' with ht' | ht'
              · exact hall t' ht'
              · rw [List.mem_singleton.mp ht']
                exact ⟨hlk2, hok2⟩
          | false =>
            exact Or.inr ⟨by rw [hev2, hok2], t, by simp, hlk2, hok2⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hkn : k.val = ts.length := by scalar_tac
        rw [hkn, List.take_length] at hrn hall
        simp only [hev1,hlt,↓reduceIte,bind_ok] at same
        exact .inl ⟨active,same.symm,hg,(fun _ => by rwa [← hkn]),(fun _ e => by rw [← hkn]; exact ⟨added,read e⟩),
          fun e h => (by cases h), fun _ => Or.inl ⟨hev1, hrn, hall⟩⟩
    · simp only [hev1, Bool.false_eq_true, ↓reduceIte, spec_ok]
      simp only [hev1,Bool.false_eq_true,↓reduceIte,bind_ok] at same
      exact .inl ⟨active,same.symm,hg,(fun _ => added.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)),(fun _ bad => bad.elim),
        fun e h => (by cases h), fun _ => Or.inr ⟨hev1, t, List.mem_of_mem_take ht, hlk,
        hno⟩⟩
  · refine ⟨first,by simp, Kept.refl hpe.2.2.1 hpe.2.2.2.2.1, by dsimp only; omega, start, by simp, by simp [hrun.1.length_eq], Or.inl ⟨hev, ?_, ?_⟩⟩
    · simpa [listReads] using hrun
    · simp

/-- **`keys_of_lists`** over no list, or one. -/
theorem keys_of_lists_spec {M : Type} {rows : eval.cells.RowBuffer M}
    {frames : eval.cells.FrameBuffer M} {slots : plan.typing.Slot M eval.outcome.Place}
    {ids : eval.table.IndexBuffer M} {reps : plan.typing.Slot M eval.query.table.Rep} (state : M) (heap : eval.heap.Heap) (look : eval.query.astep.Look)
    (lists : Slice Usize) (run : eval.query.astep.lists.KeyRun)
    {Q : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap ×
      eval.query.astep.lists.KeyRun × M → Prop}
    (h : (lists.val = [] ∧ Q (.Ok (), heap, run,state)) ∨ ∃ vI, lists.val = [vI] ∧
      eval.query.astep.lists.keys_of_list rows frames ids slots reps heap look vI run state ⦃ Q ⦄) :
    eval.query.astep.lists.keys_of_lists rows frames ids slots reps heap look lists run state ⦃ Q ⦄ := by
  unfold eval.query.astep.lists.keys_of_lists eval.query.astep.lists.keys_of_lists_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.astep.lists.KeyRun × M × Usize => 1 - x.2.2.2.val)
    (inv := fun x => x = (heap, run, state, 0#usize) ∨
      (lists.val.length ≤ x.2.2.2.val ∧ Q (.Ok (), x.1, x.2.1,x.2.2.1)))
  · rintro ⟨heap1, run1, mid, k⟩ hI
    unfold eval.query.astep.lists.keys_of_lists_loop.body
    have hsl := Slice.len_val lists
    have fin : lists.val.length ≤ k.val → ¬ (k < Slice.len lists) := fun h1 => by scalar_tac
    rcases hI with hI | ⟨hk, hQ⟩
    · simp only [Prod.mk.injEq] at hI
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hI
      rcases h with ⟨h0, hQ⟩ | ⟨vI, h1, hP⟩
      · simp only [fin (by rw [h0]; simp), ↓reduceIte, spec_ok]
        exact hQ
      · have hlt : (0#usize : Usize) < Slice.len lists := by
          have : lists.val.length = 1 := by rw [h1]; rfl
          scalar_tac
        simp only [hlt, ↓reduceIte]
        rw [show Slice.index_usize lists 0#usize = ok vI by simp [Slice.index_usize, h1], bind_ok]
        refine spec_bind hP ?_
        rintro ⟨r, heap2, run2, last⟩ hQ
        simp only [Std.uncurry_apply_pair]
        cases r with
        | Err e =>
          simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
          exact hQ
        | Ok u =>
          simp only [QueryWorld.branch_ok', bind_ok]
          obtain ⟨k1, hke, hk1⟩ := Cursor.usize_succ (k := 0#usize) (by scalar_tac)
          rw [hke, bind_ok, spec_ok]
          have hk1' : k1.val = 1 := by simpa using hk1
          exact ⟨Or.inr ⟨by dsimp only; rw [h1, hk1']; simp, hQ⟩, by dsimp only; rw [hk1']; simp⟩
    · simp only [fin hk, ↓reduceIte, spec_ok]
      exact hQ
  · exact Or.inl rfl

end Lemma.Link.QueryLists
