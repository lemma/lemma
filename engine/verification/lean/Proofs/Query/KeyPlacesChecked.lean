module
public import Proofs.Query.WalkRowStep
public import Proofs.ExecutionKeyRead
public import Proofs.Query.SizeRules
public import Proofs.Query.RuleKey
public import Proofs.Query.RuleReadWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open eval.query.astep plan.occurrences.Direct.Insts Lemma.Size RecordJoin

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family Record

open Lists
variable {cell item header stride : Usize} {dst : heap.Heap} {t e f : Usize}

set_option maxHeartbeats 1700000 in
/-- Each key component can intern its frame and one read ID. Repeated
fields still perform the lookup in the current world. -/
theorem RecordHost.key_places_loop (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    {state : M} {prior : List Event} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {j : Usize} {J : Instance} (hJ : InstanceRep nodes h j.val J) {qs : List Place}
    (hk : keyPlaces w.ctx.prog J = some qs)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    {n q : Usize} (len : n.val = qs.length)
    (space : held W h + 2 * (n.val - q.val) ≤ bound) :
    W.key_places_loop (RecordBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
        h j reads state W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request n q ⦃ r =>
      WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.key_places_loop Lemma_irEvalQueryWorldRecordBuffer
              Lemma_irEvalCellsFrameBuffer h j reads () W.ctx.program W.ctx.annotations
              W.ctx.tables W.ctx.request n q
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.key_places_loop
  conv in (loop _ (W,h,reads,(),q)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [eval.query.world.World.key_places_loop.body]
  by_cases lt : q < n
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have inside : q.val < n.val := lt
  have hN := A.known.core.nodesEq
  have hP : ProgramRep W.ctx.program w.ctx.prog := A.known.core.ctx.1
  have hT := A.known.core.wfCtx.2.2.2.2
  obtain ⟨result,test,room⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len h.cells))
  simp only [lt,↓reduceIte,test,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err err =>
    simp only [bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  have fit : WorldEnsure.Fit h 0 := by unfold WorldEnsure.Fit; simpa using room
  have hkp := key_place_grew (ctx := W.ctx) (heap := h) (i := j) (m := q) hP hT
    (hN.symm ▸ A.known.wf) (fit.room (by omega)) (hN.symm ▸ hJ) hk (by omega)
  obtain ⟨⟨kp,h1⟩,direct,hg,hp⟩ := spec_imp_exists hkp
  rw [hN] at hg hp
  unfold eval.keyed.key_place at direct
  obtain ⟨⟨r,after,⟨⟩⟩,run,res⟩ := (bind_eq_ok ..).mp direct
  cases r <;> simp only [uncurry,fail_not_ok,ok.injEq,Prod.mk.injEq] at res
  obtain ⟨rfl,rfl⟩ := res
  have small : h.cells.val.length ≤ bound := by unfold held at space; omega
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  obtain ⟨xs,bill,s1,result⟩ := strict.key_frame b.width here paid (fit.room (by omega)) small run
  have ax := bill.layout layout.cells items
  rcases result with ⟨made,live1,pass1⟩ | ⟨reason,failed,stop⟩
  case inr =>
    simp only [failed,lists.allocated,from_halt,uncurry,bind_ok,spec_ok]
    exact .stopped paid ax stop rfl
  simp only [made,run,lists.allocated,uncurry,bind_ok,Std.bind_assoc]
  obtain ⟨move,A1⟩ := A.grew hg
  have read := hr.mono move.step.places
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind (b.checked_insert_id live1 pass1 A1.known.core hp read few layout) ?_
  rintro ⟨result,W2,reads1,s2⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨live2,pass2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [bind_ok,from_halt,spec_ok]
    exact .stopped pass1 ay stop rfl
  obtain ⟨⟨r,t,d⟩,call,post⟩ := spec_imp_exists (insert_id_spec A1 hp read)
  simp only [try_insert_eq,call,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  simp only [try_insert_eq,call,bind_ok,uncurry]
  cases r with
  | Err err =>
    simp only [from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ay live2 pass2 rfl
  | Ok _ =>
  obtain ⟨ps2,n2,G2,K2,seen⟩ := post
  dsimp only at G2 K2 seen
  have cap2 := (Link_WorldStorage_directInsert (caps.mono hg.1.1) _ _).out call
  have cost2 := cap2.1.2.size
  have cap := cap2.1.2.caps
  dsimp only at cost2 cap
  have ctxEq := cap.same.trans caps.same.symm
  have grow := hg.2.2.1
  dsimp only at grow
  obtain ⟨q1,inc,atNext⟩ := usize_add_ok (x := q) (y := 1#usize) (by simp; scalar_tac)
  have succ : q1.val = q.val + 1 := by simpa using atNext
  simp only [inc,bind_ok]
  refine WorldEnded.after_writes ay pass1 ?_
  have step := b.key_places_loop strict live2 pass2 (A1.next G2 K2) layout items cap
    (gv_instanceRep_ext hg.1 hJ) hk seen len (q := q1) (by unfold held at space cost2 ⊢; omega)
  rw [ctxEq] at step
  exact step
termination_by n.val - q.val

theorem RecordHost.key_places (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {j : Usize} {J : Instance} (hJ : InstanceRep nodes h j.val J) {qs : List Place}
    (hk : keyPlaces w.ctx.prog J = some qs)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    (space : held W h + 2 * C.keys ≤ bound) :
    W.key_places (RecordBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
        h j reads state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.key_places Lemma_irEvalQueryWorldRecordBuffer
              Lemma_irEvalCellsFrameBuffer h j reads ()
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  have hN := A.known.core.nodesEq
  have hP : ProgramRep W.ctx.program w.ctx.prog := A.known.core.ctx.1
  obtain ⟨n,call,hn⟩ := spec_imp_exists (kd_key_len_spec W.ctx h _ hP j J (hN ▸ hJ)
    (by rw [Lemma.Ir.ListKeysProof.keyPlaces_length hk]; rfl))
  rw [Lemma.Ir.ListKeysProof.keyPlaces_length hk] at hn
  have count := (eval_keyed_key_len caps.cap h j).out call
  simp only [eval.query.world.World.key_places,call,bind_ok]
  exact b.key_places_loop strict here paid A layout items caps hJ hk hr (q := 0#usize)
    (Option.some.inj hn).symm (by omega)

end Lemma.Ir.Execution
