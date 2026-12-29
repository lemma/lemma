module
public import Proofs.Query.KeyBatchQueue
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {place : eval.outcome.Place}
  {lI : Usize} {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec}
  {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {x l : Expr} {b : Bool}

open Classical Lemma.eval.query.astep Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {buf : SearchBuffer M} {frames : eval.cells.FrameBuffer M}
    {live : M → Prop} {denied : M → eval.storage.Stop → Prop} {state : M}
    {budget : Nat} {h : eval.heap.Heap} {π σ : Place}

abbrev batchLoop (h : eval.heap.Heap) (look : Look) (more : alloc.vec.Vec eval.outcome.Place)
    (span : eval.heap.Span) (g : Gathered) (left i : Usize) :=
  lists.request_row_keys_loop Lemma_irEvalCellsFrameBuffer directIds
    (Lemma_irPlanTypingSlot eval.outcome.Place) h look.ctx.program look.ctx.annotations
    look.ctx.tables look.ctx.request look.reps more () span.chunk span.start span.len g left i

set_option maxHeartbeats 1500000 in
theorem BatchCalls.scan (calls : BatchCalls buf frames live denied look heap more budget)
    (P : RepsAt w A look heap gv R) (active : live state)
    {g : Gathered} {ts : List Thunk} {span : eval.heap.Span}
    (inside : SpanIn heap.ids.val span)
    (rows : List.Forall₂ (ThunkRep look.ctx.program.exprs.nodes.val heap) (spanIds heap span) ts)
    (small : ts.length ≤ stepRoom) (hmore : more.val.length ≤ heapRoom)
    (fit : ts.length * (2 + w.ctx.prog.maxKey) ≤ budget)
    (kept : Kept look.ctx.program.exprs.nodes.val heap h)
    (growth : h.cells.val.length ≤ heap.cells.val.length + budget)
    (seen : GatheredRep look.ctx.program.exprs.nodes.val h g ARep.empty [σ] false)
    (miss : Asks w A gv π σ)
    (keys : ∀ j, Thunk.ready (.inst j) ∈ ts →
      ∃ ps, keyPlaces w.ctx.prog j = some ps ∧ ∀ ρ ∈ ps, Wanted w A π ρ) :
    lists.request_row_keys_loop frames buf.tableIndexBufferInst buf.plantypingSlotSelfPlaceInst
      h look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps more state
      span.chunk span.start span.len g span.len 0#usize ⦃ r =>
      (live r.2.2.2 ∧ batchLoop h look more span g span.len 0#usize = ok (r.1,r.2.1,r.2.2.1,()) ∧
        Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
        ∃ e, r.1 = .Err e ∧ AskErr look.ctx.program.exprs.nodes.val w A gv π r.2.1 more r.2.2.1 e) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2.2 reason ⦄ := by
  have big : 4294967295 ≤ Usize.max := by scalar_tac
  have len := rows.length_eq
  rw [spanIds_length inside] at len
  rw [Nat.mul_add] at fit
  generalize first : batchLoop h look more span g span.len 0#usize = direct
  unfold lists.request_row_keys_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × M × Gathered × Usize × Usize => span.len.val - x.2.2.2.2.val)
    (inv := fun x => batchLoop x.1 look more span x.2.2.1 x.2.2.2.1 x.2.2.2.2 = direct ∧
      live x.2.1 ∧ Kept look.ctx.program.exprs.nodes.val heap x.1 ∧
      x.1.cells.val.length ≤ h.cells.val.length + x.2.2.2.2.val * w.ctx.prog.maxKey ∧
      ∃ rs, GatheredRep look.ctx.program.exprs.nodes.val x.1 x.2.2.1 ARep.empty (σ :: rs) false ∧
        rs.length + x.2.2.2.1.val ≤ span.len.val ∧ ∀ ρ ∈ σ :: rs, Wanted w A π ρ)
  · rintro ⟨dst,s,g1,left,i⟩ ⟨same,valid,ext,size,rs,hg,space,asked⟩
    dsimp only at valid ext size hg space ⊢
    unfold batchLoop lists.request_row_keys_loop at same
    rw [loop.eq_1] at same
    dsimp only [uncurry,lists.request_row_keys_loop.body] at same
    unfold lists.request_row_keys_loop.body
    have finish := fun {z : eval.heap.Heap} {t : M} (e : Kept look.ctx.program.exprs.nodes.val heap z)
        (a : live t) (reads : GatheredRep look.ctx.program.exprs.nodes.val z g1 ARep.empty (σ :: rs) false) =>
      calls.enqueue (P.mono e) a reads miss.1 asked (by omega) (by simp; omega)
    by_cases lt : i < span.len
    · obtain ⟨sl,id,ids,get,pick⟩ := batch_pick inside rows ext.1 lt
      simp only [lt,↓reduceIte,ids,get,bind_ok] at same ⊢
      rcases pick with ⟨p,read⟩ | ⟨v,opt,read,inst,found⟩
      · simp only [read,bind_ok] at same ⊢
        refine spec_bind (finish ext valid hg) ?_
        rintro ⟨r,out,t⟩ (⟨alive,eq,post⟩ | refusal)
        · simp only [eq,uncurry,bind_ok] at same
          exact (spec_ok _).mpr (.inl ⟨alive,same.symm,ext,post⟩)
        · exact (spec_ok _).mpr (.inr refusal)
      simp only [read,inst,bind_ok] at same ⊢
      cases opt with
      | none =>
        refine spec_bind (finish ext valid hg) ?_
        rintro ⟨r,out,t⟩ (⟨alive,eq,post⟩ | refusal)
        · simp only [eq,uncurry,bind_ok] at same
          exact (spec_ok _).mpr (.inl ⟨alive,same.symm,ext,post⟩)
        · exact (spec_ok _).mpr (.inr refusal)
      | some k =>
        obtain ⟨j,hj,mem⟩ := found k rfl
        obtain ⟨ps,key,want⟩ := keys j mem
        have cap := fields_le_max key
        have step := Nat.mul_le_mul_right w.ctx.prog.maxKey (show i.val + 1 ≤ ts.length by scalar_tac)
        rw [Nat.succ_mul] at step
        refine spec_bind (key_places_with_storage (pureEnvR_of (P.mono ext)) hj key
          (calls.fields dst k _ (by omega) (by omega)) valid) ?_
        rintro ⟨r,out,t⟩ ⟨keep,_,grew,⟨alive,eq,err,okeys⟩ | ⟨reason,no,stop⟩⟩
        case inr =>
          dsimp only at no
          subst r
          simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
          exact .inr ⟨reason,rfl,stop⟩
        dsimp only at eq keep grew err okeys alive
        have ext' := ext.trans keep
        have ctx : eval.context.Ctx.mk look.ctx.program look.ctx.annotations look.ctx.tables
            look.ctx.request = look.ctx := rfl
        simp only [ctx,eq,uncurry,bind_ok] at same
        simp only [uncurry]
        cases r with
        | Err e =>
          have index := err e rfl
          subst e
          simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok] at same ⊢
          exact .inl ⟨alive,same.symm,ext',_,rfl,rfl⟩
        | Ok places =>
          simp only [QueryWorld.branch_ok',bind_ok] at same ⊢
          have hp := okeys places rfl
          have hg' := gatheredRep_mono keep.1 hg
          by_cases full : places.len > left
          · simp only [full,↓reduceIte] at same ⊢
            refine spec_bind (finish ext' alive hg') ?_
            rintro ⟨res,out',t'⟩ (⟨next,call,post⟩ | refusal)
            · simp only [call,uncurry,bind_ok] at same
              exact (spec_ok _).mpr (.inl ⟨next,same.symm,ext',post⟩)
            · exact (spec_ok _).mpr (.inr refusal)
          simp only [full,↓reduceIte] at same ⊢
          have plen := hp.length_eq
          have enough : ps.length ≤ left.val := by scalar_tac
          have few : (σ :: rs).length + ps.length + 2 ≤ Usize.max := by simp; omega
          have rel : List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val out)
              (alloc.vec.Vec.deref places).val ps := by rw [deref_val]; exact hp
          obtain ⟨left',sub,diff⟩ := usize_sub_ok (x := left) (y := places.len) (by scalar_tac)
          rw [sub,bind_ok] at same ⊢
          obtain ⟨next,⟨g2,save,ready,agree⟩ | ⟨reason,discard,no,stop⟩⟩ :=
            calls.add t out g1 _ _ _ alive keep.2.1 hg' rel (by simp; omega) few
          case inr =>
            simp only [no,uncurry,bind_ok,lists.allocated,QueryWorld.branch_err',
              QueryWorld.from_residual_err',spec_ok]
            exact .inr ⟨reason,rfl,stop⟩
          simp only [save,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok']
          obtain ⟨_,ordinary,g3,rfl,seen',_⟩ := spec_imp_exists
            (try_read_places_spec P.env.wf.1.1 keep.2.1 rel hg' few)
          simp only [directReadPlaces,ordinary,uncurry,bind_ok,plan.types.copied] at agree
          cases ok_injective agree
          obtain ⟨i',succ,inc⟩ := Cursor.usize_succ (k := i) (by scalar_tac)
          rw [succ,bind_ok,spec_ok]
          obtain ⟨tail,head⟩ := readsAdd_first σ rs ps
          have count := length_readsAdd (σ :: rs) ps
          rw [head] at seen' count
          refine ⟨⟨?_,ready,ext',?_,tail,seen',?_,?_⟩,by dsimp only; scalar_tac⟩
          · simp only [ordinary,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok',succ] at same
            exact same
          · dsimp only; rw [inc,Nat.succ_mul]; omega
          · dsimp only; simp only [List.length_cons] at count; scalar_tac
          · intro ρ m
            rw [← head,mem_readsAdd] at m
            exact m.elim (asked ρ) (want ρ)
    · simp only [lt,↓reduceIte] at same ⊢
      refine spec_bind (finish ext valid hg) ?_
      rintro ⟨r,out,t⟩ (⟨alive,eq,post⟩ | refusal)
      · simp only [eq,uncurry,bind_ok] at same
        exact (spec_ok _).mpr (.inl ⟨alive,same.symm,ext,post⟩)
      · exact (spec_ok _).mpr (.inr refusal)
  · exact ⟨first,active,kept,by simp,[],seen,by simp,by simpa using miss.2⟩

end Lemma.Link.QueryLists
