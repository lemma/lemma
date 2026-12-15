module
public import Proofs.Query.RustCloseEnsure
public import Proofs.Query.RustMustGetL

/-! Route B, layer 6 (rd-run-20): **`record`, `follows` and `starts` of `close` in the ledger**.
The world of the run of `close` is that of `must` in the ledger (`MWorldL`, `MStepL`): no room
premise on the world, the ledger bounds it. `record_specL` (RustMustGetL) gives the record of a
place asked for; `record_finL` that of a finished place, with no place asked for (`ensure` does
nothing, `ensure_finished_spec`, then `recall_finished_slot`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {wid : Bool} {G : List Key → Prop}

/-- The actual ensures performed by a visit loop on its designated operands.
The predicate is interpreted at each intermediate physical vector and table. -/
def VisitCalls (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (wid : Bool)
    (G : List Key → Prop) (source : Place → Prop) (old : List Place) (T : List Key)
    (out : List Place) (final : List Key) : Prop :=
  ∀ H : List Key → List Place → Prop, H T old →
    (∀ before after t tf p id, T <+: t → G t → t <+: tf → before <+: after → source p →
      EnsureProduction nodes ctx w wid G before after t tf id p → H t before → H tf after) →
    H final out

theorem VisitCalls.advance {source : Place → Prop} {old T ps t out final π}
    (prior : VisitCalls nodes ctx w wid G source old T ps t)
    (pre : T <+: t) (run : G t) (tables : t <+: final) (kept : ps <+: out) (src : source π)
    (origin : (out = ps ∧ final = t) ∨ ∃ id, EnsureProduction nodes ctx w wid G ps out t final id π) :
    VisitCalls nodes ctx w wid G source old T out final := by
  rcases origin with ⟨rfl,rfl⟩ | ⟨id,made⟩
  · exact prior
  · exact fun H initial step => step _ _ _ _ _ id pre run tables kept src made (prior H initial step)

/-- **`Machine::follows`** of a read asked for, in the ledger: whether the closure follows it
(`Follows`), in a step of the world. -/
theorem follows_specL
    {Ask : List Key → Place → Prop} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} {M : eval.query.machine.Machine} {kind : ClosureKind}
    (hk : KindRep M.out.closure kind) {q : eval.outcome.Place} {ρ : Place} (hwe : WfExprs nodes)
    (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask ρ)
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (hp : PlaceRep nodes heap q ρ) (hA : Ask T ρ) :
    eval.query.machine.Machine.follows M W heap q ⦃ r => ∃ ps' T',
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧
      PrivateKeep W heap r.2.1 r.2.2 ∧ (r.1 = true ↔ Closure.Follows w kind ρ) ∧
      ((ps' = ps ∧ T' = T) ∨ ∃ id, EnsureProduction nodes ctx w wid G ps ps' T T' id ρ) ⦄ := by
  unfold eval.query.machine.Machine.follows
  cases hc : M.out.closure with
  | Reaches =>
    simp only [spec_ok]
    rw [hc] at hk
    cases kind <;> simp only [KindRep] at hk
    exact ⟨ps, T, MStepL.refl hM, PrivateKeep.refl W heap, by simp [Closure.Follows],.inl ⟨rfl,rfl⟩⟩
  | Pending =>
    simp only
    refine spec_bind (record_allocationsL hwe hens hM hp hA) ?_
    rintro ⟨rc, W1, heap1⟩ ⟨ps1, T1, a, id, hst, -, hra, har, -⟩
    show (do let b ← eval.query.table.Rep.is_top rc.rep; ok (b, W1, heap1)) ⦃ _ ⦄
    refine spec_bind (rep_is_top_spec hra.1) ?_
    intro b hb
    rw [spec_ok]
    refine ⟨ps1, T1, hst.toMStepL, hst.trail, ?_,.inr ⟨id,hM.hctx ▸ hst.allocations⟩⟩
    rw [hc] at hk
    exact follows_iff_kind hk har (fun _ => hb) (fun h => by cases h)

/-- **`starts`** of the entry, asked for, in the ledger: whether the closure has it (`Follows`),
in a step of the world. -/
theorem starts_specL
    {Ask : List Key → Place → Prop} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} {k : eval.query.machine.Closure} {kind : ClosureKind}
    (hk : KindRep k kind) {q : eval.outcome.Place} {ρ : Place} (hwe : WfExprs nodes)
    (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask ρ)
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (hp : PlaceRep nodes heap q ρ) (hA : Ask T ρ) :
    eval.query.machine.starts W heap q k ⦃ r => ∃ ps' T',
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧
      PrivateKeep W heap r.2.1 r.2.2 ∧ (r.1 = true ↔ Closure.Follows w kind ρ) ∧
      (match k with
       | .Pending => ∃ id, EnsuredStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' id ρ
       | .Reaches => ps' = ps ∧ T' = T) ⦄ := by
  unfold eval.query.machine.starts
  cases k with
  | Reaches =>
    simp only [spec_ok]
    cases kind <;> simp only [KindRep] at hk
    exact ⟨ps, T, MStepL.refl hM, PrivateKeep.refl W heap, by simp [Closure.Follows],rfl,rfl⟩
  | Pending =>
    simp only
    refine spec_bind (record_allocationsL hwe hens hM hp hA) ?_
    rintro ⟨rc, W1, heap1⟩ ⟨ps1, T1, a, id, hst, -, hra, har, -⟩
    show (do let b ← eval.query.table.Rep.is_top rc.rep; ok (b, W1, heap1)) ⦃ _ ⦄
    refine spec_bind (rep_is_top_spec hra.1) ?_
    intro b hb
    rw [spec_ok]
    exact ⟨ps1, T1, hst.toMStepL, hst.trail, follows_iff_kind hk har (fun _ => hb) (fun h => by cases h),id,hst⟩

/-- **`World::record` of a finished place**, in the ledger: in a step of the world, its record,
exact, with no place asked for (`ensure` does nothing). -/
theorem record_finL {account : SlotAccount} (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {p : eval.outcome.Place} {π : Place} (hM : MWorldL nodes Λ ctx w wid G W heap ps T account)
    (hp : PlaceRep nodes heap p π) {i : Nat} (hi : ps[i]? = some π)
    (hfin : W.finished.val[i]? = some true) :
    eval.query.world.World.record W heap p ⦃ r => ∃ ps' a,
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T account ∧ PrivateKeep W heap r.2.1 r.2.2 ∧ ps' = ps ∧ π ∈ ps' ∧
      RecordRep nodes r.2.2 ps' r.1 a ∧ ARec.Rep w π a ∧ FinRec nodes r.2.1 r.2.2 ps' π a ⦄ := by
  unfold eval.query.world.World.record
  have hil : i < ps.length := (List.getElem?_eq_some_iff.mp hi).1
  have hsm := hM.small_le
  refine spec_bind (with_call (ensure_finished_spec hwe hM.wf hM.rep hp hi hfin
    (cworld_waiting hM.toMWorld hil) (by omega))) ?_
  rintro ⟨id, W1, heap1⟩ ⟨ensure,hid, hW1, hh1, trace⟩
  dsimp only at hid hW1 hh1
  subst hW1 hh1
  refine spec_bind (with_call (recall_finished_slot hwe hM.wf hM.rep hp hi hfin (by omega))) ?_
  rintro q ⟨call,copy,a,rfl,rep,exactRecord,fin,stored⟩
  obtain ⟨⟨rs,ob,eg,state,-⟩,size⟩ := hM.physical.led
  have limit := hM.ok.fits.current hM.ok.bound T
  have cell := RoomLedger.ledger_cells state.ledger hM.wf
    (Dr := Λ.Dr) {limit.toStaticFits with}
  have run := trace (ledgerCheck Λ.P Λ.A Λ.N) ⟨nodes,hM.wf,hM.small,cell⟩
    ⟨List.nodup_singleton _,by simp; omega⟩ ⟨List.nodup_nil,Nat.zero_le _⟩
  exact (spec_ok _).mpr ⟨ps,a,MStepL.refl hM,
    ⟨.refl _,.trans (.call ensure ⟨Λ.P,Λ.A,Λ.N,hM.ok.plan,run⟩)
      (.copy call (hM.copySource rep stored))⟩,rfl,List.mem_of_getElem? hi,rep,exactRecord,fin⟩

/-- **`Machine::follows`** of a finished place, in the ledger: whether the closure follows it, in a
step of the world, with no place asked for. -/
theorem follows_finL {account : SlotAccount} (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {kind : ClosureKind} (hk : KindRep M.out.closure kind)
    {q : eval.outcome.Place} {ρ : Place} (hM : MWorldL nodes Λ ctx w wid G W heap ps T account)
    (hp : PlaceRep nodes heap q ρ) {i : Nat} (hi : ps[i]? = some ρ)
    (hfin : W.finished.val[i]? = some true) :
    eval.query.machine.Machine.follows M W heap q ⦃ r => ∃ ps',
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T account ∧
      (r.1 = true ↔ Closure.Follows w kind ρ) ⦄ := by
  unfold eval.query.machine.Machine.follows
  cases hc : M.out.closure with
  | Reaches =>
    simp only [spec_ok]
    rw [hc] at hk
    cases kind <;> simp only [KindRep] at hk
    exact ⟨ps, MStepL.refl hM, by simp [Closure.Follows]⟩
  | Pending =>
    simp only
    refine spec_bind (record_finL hwe hM hp hi hfin) ?_
    rintro ⟨rc, W1, heap1⟩ ⟨ps1, a, hst, -, -, -, hra, har, -⟩
    show (do let b ← eval.query.table.Rep.is_top rc.rep; ok (b, W1, heap1)) ⦃ _ ⦄
    refine spec_bind (rep_is_top_spec hra.1) ?_
    intro b hb
    rw [spec_ok]
    refine ⟨ps1, hst, ?_⟩
    rw [hc] at hk
    exact follows_iff_kind hk har (fun _ => hb) (fun h => by cases h)

end Lemma.Link.QueryClose
