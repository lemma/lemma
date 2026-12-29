module
public import Proofs.Query.KeyFlow
public import Proofs.Query.DirectKeyed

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


open Lemma.plan.occurrences.Direct.Insts

theorem direct_first (P : RepsAt w A look heap gv R) (n : Nat) :
    FirstCalls Lemma_irEvalQueryAstepWitnessBuffer
      (Lemma_irPlanTypingSlot eval.outcome.Entry) (fun _ => True) (fun _ _ => False)
        w look heap R n := by
  refine ⟨?_,direct_store _⟩
  rintro ⟨⟩ h p π r k _ kept _ _ fit hp hr mem
  obtain ⟨ws,dst,run,ext,wf,small,le,rep⟩ := witnesses_spec (raiseEnv_of P) kept.2.1
    kept.2.2 fit (p := p) (ρ := π) hp.1 hr .Pass (by intro eq; cases eq)
    ((P.repLen r mem).trans (Nat.div_le_self _ _))
  unfold directWitnesses at run
  obtain ⟨⟨res,out,t⟩,yes,eq⟩ := (bind_eq_ok ..).mp run
  cases res with
  | Err => simp [uncurry,plan.types.copied] at eq
  | Ok value =>
    simp only [uncurry,plan.types.copied,bind_ok,ok.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rw [yes,spec_ok]
    exact .inl ⟨trivial,rfl,⟨ext,wf,small⟩,le,_,rfl,rep⟩

/-- **`first_outcomes`**: for each place, given and with an outcome, the first witness of its set. -/
theorem first_outcomes_spec (P : RepsAt w A look heap gv R) {v : Slice eval.outcome.Place}
    {πs : List Place}
    (hp : List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val heap) v.val πs)
    (hin : ∀ π ∈ πs, π ∈ gv ∧ ∃ o, Late.MayOut w π o) (hlen : πs.length + 1 ≤ Usize.max) :
    eval.query.astep.lists.first_outcomes Lemma_irEvalQueryAstepWitnessBuffer
      (Lemma_irPlanTypingSlot eval.outcome.Entry) heap look v () ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ e, r.1 = .Err e → e = .Stop .Index) ∧
      ∀ es, r.1 = .Ok es → ∃ F, List.Forall₂
        (EntryRep look.ctx.program.exprs.nodes.val r.2.1) es.val F ∧ F.map (·.place) = πs ∧
        ∀ e ∈ F, e.outcome ∈ witnesses w.ctx e.place (R e.place).rep .pass ⦄ := by
  refine spec_mono (first_with_storage P hp hin hlen (direct_first P _) trivial) ?_
  rintro r (⟨_,_,_,kept,post⟩ | ⟨_,_,fail⟩)
  · exact ⟨kept,post⟩
  · exact fail.elim

/-! ## The places that may be present -/

/-- **`top_reading`**: the rep of every violation, boolean and table, and the reads of the list and of
the places, each once. -/
theorem top_reading_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {list : eval.outcome.Place} {ρl : Place} (hl : PlaceRep nodes heap list ρl)
    {v : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) v.val πs) (hroom : πs.length + 3 ≤ Usize.max) :
    readTop list v ⦃ res => ∃ C rds, RepRep nodes heap res.rep C ∧
      List.Forall₂ (PlaceRep nodes heap) res.reads.val rds ∧ rds.Nodup ∧
      Exact (Clo (Union (fun _ => False) RV)) C ∧ ∀ ρ, ρ ∈ rds ↔ ρ = ρl ∨ ρ ∈ πs ⦄ := by
  unfold readTop
  obtain ⟨g0, hg0e, hg0⟩ := spec_imp_exists (gathered_new_spec nodes heap)
  obtain ⟨r, hre, hr⟩ := spec_imp_exists (top_rep_spec nodes heap)
  rw [hg0e, bind_ok, hre, bind_ok]
  have h0 : topR.size = 0 := rfl
  refine spec_bind (gathered_join_rep_spec hw hg0 hr (by rw [aRep_empty_size0, h0]; omega)
    exact_empty topR_exact) ?_
  rintro g1 ⟨C, hg1, hC, -⟩
  refine spec_bind (gathered_read_spec hn hw hg1 hl (by simp; omega)) ?_
  rintro g2 ⟨hg2, -⟩
  simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hg2
  refine spec_bind (read_places_spec hn hw hp hg2 (by simp; omega)) ?_
  rintro g3 ⟨hg3, -⟩
  refine spec_mono (gathered_into_result_spec g3) ?_
  rintro res ⟨hr1, hr2⟩
  refine ⟨C, _, by rw [hr1]; exact hg3.1, by rw [hr2]; exact hg3.2.1.1, hg3.2.1.2.1, hC, fun ρ => ?_⟩
  rw [mem_readsAdd, List.mem_singleton]


theorem direct_keys (P : RepsAt w A look heap gv R) (hcap : heap.cells.val.length ≤ heapRoom)
    (hmore : more.val.length ≤ heapRoom) (place : eval.outcome.Place) (Φ : Ir.Frame) (x l : Expr) :
    ∃ cost budget, KeyCalls Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep
      directRows Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot eval.query.table.Rep)
      (Lemma_irPlanTypingSlot eval.outcome.Entry) (fun _ => True) (fun _ _ => False)
      w A look heap gv R place Φ x l more cost budget := by
  classical
  have hn := P.env.wf.1.1
  have large : 4294967295 ≤ Usize.max := by scalar_tac
  let cost := 2 + (heap.cells.val.length + 1) * w.ctx.prog.maxKey
  have bound : ∀ (t : Thunk), (∀ ρ ∈ t.reads, ρ ∈ gv) →
      2 + (elemVals (repOf R) t).length * w.ctx.prog.maxKey ≤ cost := by
    intro t all
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    cases t with
    | ready => simp [elemVals]
    | pending e Ψ =>
      obtain ⟨_,_,hr⟩ := Lemma.Ir.FFold.forall₂_right_mem P.reps.2
        (all ⟨Ψ,e⟩ (by simp [Thunk.reads]))
      simp only [elemVals,List.length_map,repOf]
      exact (repRep_insts_le hr).trans (Nat.le_succ _)
  have size : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max := fun ρ h => by
    have := given_size P.reps ρ h
    omega
  refine ⟨cost,stepRoom * cost,?_,?_,bound,?_,?_,?_,?_,?_,?_⟩
  · constructor
    · exact fun _ _ _ _ _ => direct_fields _ _ _ _
    · rintro ⟨⟩ h g p π _ hw hg hp
      obtain ⟨dst,read,_⟩ := spec_imp_exists (gathered_read_spec hn hw hg hp (by simp; scalar_tac))
      refine ⟨(),.inl ⟨dst,?_,trivial,read⟩⟩
      change eval.query.astep.Gathered.try_read directIds (Lemma_irPlanTypingSlot eval.outcome.Place) g p () = _
      rw [direct_read,read,bind_ok]
    · rintro ⟨⟩ h g rs ps πs _ hw hg hp _ room
      obtain ⟨_,call,dst,rfl,_⟩ := spec_imp_exists (try_read_places_spec hn hw hp hg room)
      refine ⟨(),.inl ⟨dst,call,trivial,?_⟩⟩
      simp only [directReadPlaces,call,uncurry,bind_ok,plan.types.copied]
    · intro s ps active _ v p dst len push
      obtain ⟨t,⟨store,valid⟩ | ⟨_,_,_,bad⟩⟩ :=
        direct_store _ s active (keys := v) (p := p) (dst := dst) len push
      · exact ⟨t,.inl ⟨store,valid⟩⟩
      · exact bad.elim
  · intro v ts id _ _ _ hv ht
    exact Nat.mul_le_mul_right _ (asList_len_of_small P.env.small hv ht)
  · intro vI v ts k t h n _ _ _ _ _ _ kept _ _
    constructor
    · rintro ⟨⟩ _ th dst call
      exact ⟨(),.inl ⟨Lemma.Link.Lists.direct_element call,trivial⟩⟩
    · exact direct_store _
    · intro _ h' m ext _ _
      exact direct_instance_calls look w.ctx P.env.wf.1.1
        (readRepsRep_mono (kept.trans ext).1 P.reps) size m
  · rintro ⟨⟩ _
    obtain ⟨g,call,_⟩ := spec_imp_exists (gathered_new_spec look.ctx.program.exprs.nodes.val heap)
    exact ⟨(),.inl ⟨g,by rw [direct_gather,call,bind_ok],trivial,call⟩⟩
  · rintro ⟨⟩ h p π ps πs _ hw hr hp _ len
    obtain ⟨res,call,_⟩ := spec_imp_exists (top_reading_spec hn hw hr hp (by omega))
    rw [direct_read_top,call,bind_ok,spec_ok]
    exact .inl ⟨trivial,res,rfl,rfl⟩
  · rintro ⟨⟩ h ps πs _ hw hp _ len
    obtain ⟨ds,call,rep⟩ := spec_imp_exists (distinct_spec hn hw hp (by omega))
    rw [direct_distinct,call,bind_ok,spec_ok]
    exact .inl ⟨trivial,ds,rfl,rfl,rep⟩
  · intro h n kept _ _
    exact direct_first (P.mono kept) n
  · rintro ⟨⟩ h ds F _ _ _ _ q
    rw [direct_search]
    obtain ⟨⟨res,dst,out⟩,call,post⟩ := spec_imp_exists
      (q.search (alloc.vec.Vec.deref ds) (Lemma.Proofs.deref_val ds) more hmore)
    rw [call,bind_ok]
    exact (spec_ok _).mpr (.inl ⟨trivial,rfl,post⟩)

/-- **`keys_of_lists`** over the lists of the rep of the list place. -/
theorem keyed_collect_spec (F : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hx : x = .unique l ∨ x = .index l) (hρl : (⟨Φ, l⟩ : Place) ∈ gv)
    (hcap : heap.cells.val.length ≤ heapRoom) {s : Slice Usize}
    (hs : List.Forall₂ (fun (i : Usize) y =>
      ValueRep look.ctx.program.exprs.nodes.val heap i.val y) s.val (repLists (R ⟨Φ, l⟩).rep))
    (hnd : (repLists (R ⟨Φ, l⟩).rep).Nodup) {b : Bool} (hb : b = true ↔ ∃ p, (R ⟨Φ, l⟩).rep = .top p) :
    eval.query.astep.lists.keys_of_lists directRows Lemma_irEvalCellsFrameBuffer
      directIds (Lemma_irPlanTypingSlot eval.outcome.Place) directReps heap look s
      { reads := alloc.vec.Vec.new eval.outcome.Place, any_top := b, every := true } () ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ e, r.1 = .Err e →
        AskErr look.ctx.program.exprs.nodes.val w A gv ⟨Φ, x⟩ r.2.1 more more e) ∧
      (∀ u, r.1 = .Ok u → r.2.2.1.every = true → ∃ πs,
        List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val r.2.1) r.2.2.1.reads.val πs ∧
        KRun w gv R ⟨Φ, l⟩ πs r.2.2.1.every r.2.2.1.any_top) ∧
      (∀ u, r.1 = .Ok u → r.2.2.1.every = false → ∃ πs,
        KRun w gv R ⟨Φ, l⟩ πs r.2.2.1.every r.2.2.1.any_top) ⦄ := by
  obtain ⟨cost,budget,flow⟩ := direct_keys P hcap (more := alloc.vec.Vec.new _) (by simp) place Φ x l
  refine spec_mono (collect_with_storage (more := more) (live := fun _ => True)
    (denied := fun _ _ => False) F P Q hx hρl hcap hs hnd hb cost budget flow.fits
      flow.bound flow.row trivial) ?_
  rintro r (⟨_,_,kept,_,_,post⟩ | ⟨_,_,fail⟩)
  · exact ⟨kept,post⟩
  · exact fail.elim

end Lemma.Link.QueryLists
