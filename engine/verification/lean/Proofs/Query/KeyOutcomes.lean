module

public import Proofs.Query.RustLists2KeyedAbs
public import Proofs.Query.RustSearchDistinct
public import Proofs.Query.RustSearchMiss
public import Proofs.Steps.WorldSideKeyed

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

/-! ## The entries fixed -/

theorem raiseEnv_of (P : RepsAt w A look heap gv R) : RaiseEnv look.ctx w.ctx :=
  ⟨P.env.ctxRep.1, P.env.wf.1, P.env.delta, P.env.wf.2.2.2.2⟩

theorem pureEnvR_of (P : RepsAt w A look heap gv R) : PureEnvR look.ctx heap w.ctx :=
  ⟨P.env.ctxRep.1, P.env.wf.1, P.env.wf.2.2.1, P.env.delta, P.env.small, P.env.wf.2.2.2.2⟩

/-- **`given`**: the rep of a place given, one of the reps given. -/
theorem given_mem_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (h : ReadRepsRep nodes heap look.reps gv R) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hin : π ∈ gv) :
    eval.query.astep.lists.given look p ⦃ r =>
      RepRep nodes heap r (R π).rep ∧ r ∈ look.reps.reps.val ⦄ := by
  unfold eval.query.astep.lists.given
  obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (readReps_rep_mem_spec hn hw h hp)
  rw [ho, bind_ok]
  cases o with
  | none => exact absurd hin (hon.1 rfl)
  | some r => simp only [spec_ok]; exact (hos r rfl).2

open Lemma.plan.occurrences.Direct.Insts

structure FirstCalls {M : Type} (buf : eval.query.astep.WitnessBuffer M)
    (entries : plan.typing.Slot M eval.outcome.Entry)
    (live : M → Prop) (denied : M → eval.storage.Stop → Prop) (w : Late.World)
    (look : eval.query.astep.Look) (heap : eval.heap.Heap) (R : Place → ARec) (count : Nat) : Prop where
  witness : ∀ s h p π r k, live s → Kept look.ctx.program.exprs.nodes.val heap h →
    h.cells.val.length ≤ heap.cells.val.length + 5*k → k < count →
    WitRoom h → PlaceRep look.ctx.program.exprs.nodes.val h p π →
    RepRep look.ctx.program.exprs.nodes.val h r (R π).rep → r ∈ look.reps.reps.val →
    eval.query.astep.try_witnesses buf look.ctx h p r .Pass s ⦃ ans =>
      (live ans.2.2 ∧
        eval.query.astep.try_witnesses Lemma_irEvalQueryAstepWitnessBuffer look.ctx h p r .Pass () =
          ok (ans.1,ans.2.1,()) ∧ Kept look.ctx.program.exprs.nodes.val h ans.2.1 ∧
        ans.2.1.cells.val.length ≤ h.cells.val.length + 5 ∧
        ∃ ws, ans.1 = .Ok ws ∧ List.Forall₂ (OutcomeRep look.ctx.program.exprs.nodes.val ans.2.1)
          ws.val (witnesses w.ctx π (R π).rep .pass)) ∨
      ∃ reason, ans.1 = .Err reason ∧ denied ans.2.2 reason ⦄
  store : KeyStore entries live denied count

/-- **`first_outcomes`**: for each place, given and with an outcome, the first witness of its set. -/
theorem first_with_storage {M : Type} {buf : eval.query.astep.WitnessBuffer M}
    {entries : plan.typing.Slot M eval.outcome.Entry} {live : M → Prop}
    {denied : M → eval.storage.Stop → Prop} {state : M}
    (P : RepsAt w A look heap gv R) {v : Slice eval.outcome.Place}
    {πs : List Place}
    (hp : List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val heap) v.val πs)
    (hin : ∀ π ∈ πs, π ∈ gv ∧ ∃ o, Late.MayOut w π o) (hlen : πs.length + 1 ≤ Usize.max)
    (calls : FirstCalls buf entries live denied w look heap R πs.length) (start : live state) :
    eval.query.astep.lists.first_outcomes buf entries heap look v state ⦃ r =>
      (live r.2.2 ∧ eval.query.astep.lists.first_outcomes Lemma_irEvalQueryAstepWitnessBuffer
        (Lemma_irPlanTypingSlot eval.outcome.Entry) heap look v () = ok (r.1,r.2.1,()) ∧
      r.2.1.cells.val.length ≤ heap.cells.val.length + 5 * πs.length ∧
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ e, r.1 = .Err e → e = .Stop .Index) ∧
      ∀ es, r.1 = .Ok es → ∃ F, List.Forall₂
        (EntryRep look.ctx.program.exprs.nodes.val r.2.1) es.val F ∧ F.map (·.place) = πs ∧
        ∀ e ∈ F, e.outcome ∈ witnesses w.ctx e.place (R e.place).rep .pass) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2 reason ⦄ := by
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hn : WfExprs nodes := P.env.wf.1.1
  have hlv : v.val.length = πs.length := hp.length_eq
  have hsl := Slice.len_val v
  generalize first : eval.query.astep.lists.first_outcomes Lemma_irEvalQueryAstepWitnessBuffer
        (Lemma_irPlanTypingSlot eval.outcome.Entry) heap look v () = direct
  unfold eval.query.astep.lists.first_outcomes at first
  unfold eval.query.astep.lists.first_outcomes eval.query.astep.lists.first_outcomes_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × M × alloc.vec.Vec eval.outcome.Entry × Usize =>
      πs.length - q.2.2.2.val)
    (inv := fun q =>
      eval.query.astep.lists.first_outcomes_loop Lemma_irEvalQueryAstepWitnessBuffer
        (Lemma_irPlanTypingSlot eval.outcome.Entry) q.1 look.ctx.program look.ctx.annotations
        look.ctx.tables look.ctx.request look.reps v () q.2.2.1 q.2.2.2 = direct ∧
      q.2.2.2.val ≤ πs.length ∧ Kept nodes heap q.1 ∧ live q.2.1 ∧
      q.1.cells.val.length ≤ heap.cells.val.length + 5 * q.2.2.2.val ∧ ∃ F,
      List.Forall₂ (EntryRep nodes q.1) q.2.2.1.val F ∧ F.map (·.place) = πs.take q.2.2.2.val ∧
        ∀ e ∈ F, e.outcome ∈ witnesses w.ctx e.place (R e.place).rep .pass)
  · rintro ⟨h, mid, es, k⟩ ⟨same, hk, hK, active, added, F, hF, hFp, hFw⟩
    dsimp only at hk hK active added hF hFp hFw ⊢
    unfold eval.query.astep.lists.first_outcomes_loop at same
    rw [loop.eq_1] at same
    dsimp only [uncurry,eval.query.astep.lists.first_outcomes_loop.body] at same
    unfold eval.query.astep.lists.first_outcomes_loop.body
    by_cases hlt : k < Slice.len v
    · have hlt' : k.val < πs.length := by scalar_tac
      obtain ⟨π, hπ⟩ : ∃ π, πs[k.val]? = some π := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hpe, hpr⟩ := Lemma.Link.forall₂_getElem?' hp hπ
      have hat : eval.query.astep.Look.mk (eval.context.Ctx.mk look.ctx.program
          look.ctx.annotations look.ctx.tables look.ctx.request) look.reps = look := rfl
      have hat' : eval.context.Ctx.mk look.ctx.program
          look.ctx.annotations look.ctx.tables look.ctx.request = look.ctx := rfl
      simp only [hlt, ↓reduceIte]
      obtain ⟨r1,room,hr1⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len h.cells))
      rw [room,bind_ok]
      simp only [hlt,↓reduceIte,room,bind_ok] at same
      cases r1 with
      | Err e =>
        subst hr1
        simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
        simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err'] at same
        exact .inl ⟨active,same.symm,by omega,hK, (fun e he => by cases he; rfl), fun es he => by cases he⟩
      | Ok u =>
        have hroom : h.cells.val.length ≤ heapRoom := by
          have h1 : (alloc.vec.Vec.len h.cells).val ≤ heapRoom := hr1
          rw [alloc.vec.Vec.len_val] at h1
          exact h1
        simp only [QueryWorld.branch_ok', bind_ok, Lemma.Link.typ_slice_index _ _ _ hpe]
        rw [hat, hat']
        have P' := P.mono hK
        have hpr' := placeRep_mono (nodesMono_refl _) hK.1 hpr
        obtain ⟨hπg, o0, ho0⟩ := hin π (List.mem_of_getElem? hπ)
        obtain ⟨r2,read,hr2,hmem⟩ := spec_imp_exists (given_mem_spec hn hK.2.1 P'.reps hpr' hπg)
        rw [read,bind_ok]
        have hbig : 4294967295 ≤ Usize.max := by scalar_tac
        refine spec_bind (calls.witness mid h p π r2 k.val active hK added hlt'
          (by unfold WitRoom; omega) hpr' hr2 hmem) ?_
        rintro ⟨r,h1,next⟩ (⟨paid,replay,⟨hx1,hw1,hcs1⟩,le,ws,yes,hwf⟩ | ⟨reason,no,stop⟩)
        case inr =>
          dsimp only at no
          subst r
          simp only [uncurry,eval.query.astep.lists.allocated,QueryWorld.branch_err',
            bind_ok,QueryWorld.from_residual_err',spec_ok]
          exact .inr ⟨reason,rfl,stop⟩
        dsimp only at paid replay hx1 hw1 hcs1 le yes hwf
        subst r
        simp only [uncurry,eval.query.astep.lists.allocated,QueryWorld.branch_ok',bind_ok]
        obtain ⟨y, hy, -⟩ := witness_cover (P.recs π hπg) ho0 .pass (fun h => by cases h) w.ctx
        obtain ⟨y0, hy0⟩ : ∃ y0, (witnesses w.ctx π (R π).rep .pass)[0]? = some y0 :=
          ⟨_, List.getElem?_eq_getElem (List.length_pos_of_mem hy)⟩
        obtain ⟨oR, hoe, hor⟩ := Lemma.Link.forall₂_getElem?' hwf hy0
        have hesl : es.val.length = k.val := by
          have h1 := hF.length_eq
          have h2 := congrArg List.length hFp
          simp only [List.length_map, List.length_take] at h2
          omega
        obtain ⟨es1, hes1, hes1v⟩ := spec_imp_exists
          (alloc.vec.Vec.push_spec es (⟨p, oR⟩ : eval.outcome.Entry) (by omega))
        obtain ⟨k1, hke, hk1⟩ := Cursor.usize_succ (k := k) (by omega)
        rw [HeapSpec.vec_index_ok (by simpa using hoe), bind_ok]
        obtain ⟨last,⟨write,done⟩ | ⟨reason,rest,no,stop⟩⟩ :=
          calls.store next paid (by omega) hes1
        case inr =>
          simp only [no,uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
          exact .inr ⟨reason,rfl,stop⟩
        simp only [write,uncurry,bind_ok,QueryWorld.branch_ok',hke,spec_ok]
        have hK1 : Kept nodes heap h1 := hK.trans ⟨hx1, hw1, hcs1⟩
        simp only [QueryWorld.branch_ok',bind_ok,Lemma.Link.typ_slice_index _ _ _ hpe,
          hat,hat',read,replay,uncurry,eval.query.astep.lists.allocated,
          HeapSpec.vec_index_ok (v := ws) (u := 0#usize) (x := oR) (by simpa using hoe),Lemma_irPlanTypingSlot.store,hes1,hke] at same
        refine ⟨⟨same,by omega, hK1, done, by omega, F ++ [⟨π, y0, []⟩], ?_, ?_, ?_⟩, by omega⟩
        · rw [hes1v]
          exact List.rel_append (hF.imp fun _ _ he => entryRep_mono (nodesMono_refl _) hx1 he)
            (.cons ⟨placeRep_mono (nodesMono_refl _) hx1 hpr', hor⟩ .nil)
        · rw [hk1, Lemma.Link.QueryGraph.take_succ_of hπ]
          simp [hFp]
        · intro e he
          rcases List.mem_append.mp he with he | he
          · exact hFw e he
          · cases List.mem_singleton.mp he
            exact List.mem_of_getElem? hy0
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : πs.length ≤ k.val := by scalar_tac
      rw [List.take_of_length_le hge] at hFp
      simp only [hlt,↓reduceIte,bind_ok] at same
      exact .inl ⟨active,same.symm,by omega,hK, fun e he => (by cases he), fun es' he => by cases he; exact ⟨F, hF, hFp, hFw⟩⟩
  · exact ⟨first,by simp, Kept.refl P.env.wf.2.2.1 P.env.small, start, by simp, [], by simp, by simp, by simp⟩

end Lemma.Link.QueryLists
