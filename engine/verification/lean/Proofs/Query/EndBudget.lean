module
public import Proofs.Query.EndLoopWrites
public import Proofs.Query.RustLists1EndSpec
public import Proofs.Query.SearchBudget
public import Proofs.Query.SizeAStepAt

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution
open Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.eval eval.query.astep Lemma.Link.PlanRoom

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {ctx : context.Ctx} {rr : ReadReps} {h : heap.Heap} {gv : List Place}
    {R : Place → ARec} {loc : outcome.Place} {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    {word place dense witness stride : Usize} {more : alloc.vec.Vec outcome.Place}
    {N W L C U : Nat} {m : Lemma.Ir.Execution.Machine}

open Lemma.Link.HeapSpec Lemma.Link.Lists Lemma.Link.WorldEnsure Lemma.Ir.RecordJoin

/-- A completed search with an empty fixed memo only records supplied places.
Each was encountered at a successful leaf and is recorded once. -/
theorem search_reads_bound {π : Place} {mode : eval.query.astep.Mode}
    (P : SearchAt w A ⟨ctx,rr⟩ h gv R loc π mode [] [])
    {g : Gathered} {dst : heap.Heap} {ms : alloc.vec.Vec outcome.Place}
    (result : SearchPost P.loop more (.Ok g,dst,ms)) :
    g.reads.val.length ≤ gv.length := by
  obtain ⟨_,_,_,_,a,rs,any,rep,_,read,_⟩ := result
  rw [rep.2.1.1.length_eq]
  apply rep.2.1.2.1.length_le_of_subset
  intro ρ mem
  obtain ⟨fs,reads,o,⟨reach,_⟩,done,hit⟩ := (read ρ).mp mem
  obtain ⟨_,_,known,_⟩ := leaf_done_soundF (ps := gv) (F := []) (m := modeOf' mode)
    (c := w.ctx) (R := R) (π := π) reach done
  exact (known ρ hit rfl).1

theorem rep_lists_size (r : ARep) : (repLists r).length ≤ r.size := by
  cases r <;> simp [repLists,Record.listsOf,ARep.size,ARep.parts,AParts.size]
  omega

/-- The search and the scan over the returned lists use one host history.
A list contributes at most two new cells and two read places to the scan. -/
theorem StepAt.checked_end {M : Type} {host : storage.Storage M}
    {live : M → List Event → Prop} {state : M} {prior : List Event} {entry : Usize}
    {cell header lI : Usize} {first : Bool} {bound : Nat}
    (H : StepAt w w₀ A S ctx rr h gv R loc ⟨Φ,endX first t⟩ N W L C)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val t)
    (limits : SearchLimits w.ctx ⟨Φ,endX first t⟩ m.bits word place dense witness
      h.cells.val.length 0 more.val.length N L U)
    (room : bound + 2 ≤ Usize.max) (space : 6 * (U + 6 * h.cells.val.length) ≤ bound)
    (few : gv.length + 6 * h.cells.val.length ≤ bound)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (b : MergeHost host m live word entry)
    (rows : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (slots : SlotsAt outcome.Place host m live place)
    (choices : ChoiceHost host m live word place dense witness)
    (strict : StrictHost host m live) (entries : FreshHost outcome.Entry host m live dense)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hmore : more.val.length ≤ heapRoom)
    (physical : ∀ state prior, live state prior → StepBuffers host m state prior)
    (retains : ∀ state prior next n writes, live state prior →
      StepAction host m state prior next ⟨Φ,endX first t⟩ n writes none → Passed m (prior ++ writes) →
      live next (prior ++ writes)) :
    lists.try_end (SearchBuffer.Blanket host) (SearchStep.Blanket host)
        (eval.cells.RowBuffer.Blanket host) ctx h ⟨ctx,rr⟩ loc lI more state ⦃ r =>
      ∃ xs, Addressable m.bits xs ∧
        ((live r.2.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
          directEnd ctx h ⟨ctx,rr⟩ loc lI more = Result.ok (r.1,r.2.1,r.2.2.1) ∧
          Kept ctx.program.exprs.nodes.val h r.2.1 ∧
          (∀ e, r.1 = .Err e → AskErr ctx.program.exprs.nodes.val w A gv ⟨Φ,endX first t⟩
            r.2.1 more r.2.2.1 e) ∧
          (∀ res, r.1 = .Ok res → r.2.2.1.val = more.val ∧
            EndOk ctx.program.exprs.nodes.val w Φ t first r.2.1 res)) ∨
        ∃ reason, r.1 = .Err (.Stop reason) ∧ GrowthStop m (prior ++ xs) reason ∧
          reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
            m.grants (prior ++ before) bytes = false) ⦄ := by
  let active := fun s => ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)
  let denied := fun reason => ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason
  let fits := fun (dst : heap.Heap) (g : Gathered) =>
    dst.cells.val.length ≤ U ∧ g.reads.val.length ≤ gv.length
  have start : active state := ⟨[], by simp [Addressable], by simpa using here, by simpa using paid⟩
  have P := end_searchAt H.reps H.place
  have seen : Searched w w₀ A S ⟨Φ,endX first t⟩ (modeOf' .Pass) gv [] :=
    ⟨H.seen,(fun h => nomatch h),H.sets,by simp⟩
  refine spec_mono (end_with_storage (active := active) (denied := denied) (fits := fits)
    start H.reps.env.fam H.reps H.place hl ?_ ?_) ?_
  · refine spec_mono (choices.checked_search strict b entries width here paid P _ more rfl hmore
      (H.bounds.search_space P seen H.made limits) physical retains) ?_
    rintro ⟨res,dst,ms,next⟩ ⟨xs,ax,⟨current,grants,ordinary,growth,post⟩ | ⟨reason,eq,stop,_⟩⟩
    · refine .inl ⟨⟨xs,ax,current,grants⟩,?_,?_,post⟩
      · unfold directSearch
        change try_search _ _ h ⟨ctx,rr⟩ loc .Pass _ more () = _ at ordinary
        rw [ordinary,bind_ok]
        rfl
      intro g eq
      dsimp only at eq
      subst res
      obtain ⟨finite,cost⟩ := H.bounds.runs (seen.seen.made H.made) (fixed_trial P seen)
      have tree := (treeCost_le P seen finite).trans cost
      have size := (growth g rfl _ (node_grow P seen)).size
      change dst.cells.val.length ≤ h.cells.val.length + _ at size
      exact ⟨size.trans ((Nat.add_le_add_left tree _).trans
        ((Nat.le_add_right _ _).trans limits.capacity)),search_reads_bound P post⟩
    · exact .inr ⟨reason,eq,xs,ax,stop⟩
  · rintro dst g state1 input a rs ⟨xs,ax,current,grants⟩ ⟨size,reads⟩ mem hk values like hg exactA
    have length := (rep_lists_size _).trans (given_size H.reps.reps _ mem)
    rw [hg.2.1.1.length_eq] at reads
    have items : 65536 * 8 < 2 ^ (m.bits - 1) := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.le_max_left _ _) (by decide)) limits.items
    refine spec_mono (b.checked_ends rows slots width current grants H.reps.env.wf.1.1
      hk.2.1 hk.2.2 (a := ⟨ctx,⟨ctx,rr⟩,loc,{loc with expr := lI}⟩)
      (readRepsRep_mono hk.1 H.reps.reps) H.reps.recs (ρ := ⟨Φ,t⟩)
      (placeRep_mono (nodesMono_refl _) hk.1 ⟨H.place.rep.1,hl⟩) first values like hg exactA
      room (by omega) (by omega) cells items bytes) ?_
    intro r result
    obtain ⟨ys,ay,⟨live1,paid1,post⟩ | ⟨reason,eq,stop,_⟩⟩ := result.prepend ax paid
    · exact .inl ⟨⟨ys,ay,live1,paid1⟩,post⟩
    · exact .inr ⟨reason,eq,ys,ay,stop⟩
  · rintro r (⟨⟨xs,ax,current,grants⟩,post⟩ | ⟨reason,eq,xs,ax,stop⟩)
    · exact ⟨xs,ax,.inl ⟨current,grants,post⟩⟩
    · exact ⟨xs,ax,.inr ⟨reason,eq,stop,stop.denied paid ax⟩⟩

end Lemma.Size
