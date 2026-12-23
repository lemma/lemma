module
public import Proofs.Query.KeyReadsChecked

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

set_option maxHeartbeats 1300000 in
theorem RecordHost.key_rules_loop (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (slots : SlotsAt (Usize × Option outcome.Place) host m live stride)
    {state : M} {prior : List Event} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {s : IdSet} {ts : List Thunk}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes h i t) (s.items.val.map (·.val)) ts)
    (hb : ∀ e Ψ, Thunk.pending e Ψ ∈ ts → Below w c.ann π ⟨Ψ,e⟩)
    (hk : ∀ τ ∈ ts, ∀ J, Late.ForceOut w τ (.val (.inst J)) →
      ∃ qs, keyPlaces w.ctx.prog J = some qs)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    {k : Usize} (space : held W h + (s.items.val.length - k.val) * (Lemma.Size.keyReads C + 2) ≤ bound) :
    W.key_rules_loop0 (RunBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
        h reads state s k ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.key_rules_loop0 Lemma_irEvalQueryWorldRunBuffer
              Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
              h reads () s k
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.key_rules_loop0
  conv in (loop _ (W,h,reads,(),k)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [eval.query.world.World.key_rules_loop0.body]
  by_cases lt : k < alloc.vec.Vec.len s.items
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have inside : k.val < s.items.val.length := lt
  obtain ⟨i,hx⟩ : ∃ i, s.items.val[k.val]? = some i := ⟨_,List.getElem?_eq_getElem inside⟩
  have get : (s.items.val.map (·.val))[k.val]? = some i.val := by rw [List.getElem?_map,hx]; rfl
  obtain ⟨τ,hτ,hi⟩ := Lemma.Ir.forall₂_getElem? hts get
  have mem := List.mem_of_getElem? hτ
  have below : ∀ e Ψ, τ = .pending e Ψ → Below w c.ann π ⟨Ψ,e⟩ :=
    fun e Ψ eq => hb e Ψ (eq ▸ mem)
  obtain ⟨k1,inc,atNext⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
  have succ : k1.val = k.val + 1 := by simpa using atNext
  rw [show s.items.val.length - k.val = s.items.val.length - k1.val + 1 by omega,Nat.succ_mul] at space
  simp only [lt,↓reduceIte,vec_index_ok hx,uncurry,bind_ok,Std.bind_assoc]
  refine spec_bind (b.key_reads strict slots here paid A layout items bytes budget caps
    hi below (hk τ mem) hr (by omega)) ?_
  rintro ⟨result,t,g,d,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,t',g',d',⟨⟩⟩,call,post⟩ := spec_imp_exists (key_reads_spec A hi below (hk τ mem) hr)
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [call,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok _ =>
    obtain ⟨ps1,n,move,known,seen,-⟩ := post
    have cap := (eval_query_world_World_key_reads caps _ _).out call
    have size := cap.1.2.size
    dsimp only at size move known seen
    simp only [inc,bind_ok]
    refine WorldEnded.after_writes ax paid ?_
    exact b.key_rules_loop strict slots active pass (A.next move known) layout items bytes
      (budget.move A.known.core move) cap.1.2.caps
      (hts.imp fun _ _ th => heapExtends_thunk move.step.heap th) hb hk seen
      (k := k1) (by omega)
termination_by s.items.val.length - k.val

end Lemma.Ir.Execution
