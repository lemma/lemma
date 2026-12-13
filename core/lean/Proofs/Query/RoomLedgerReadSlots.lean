module
public import Proofs.Machine.History
public import Proofs.Query.RoomLedgerOperand
public import Proofs.Query.RoomLedgerStep
public import Proofs.Query.RustWorldRulesCompute

/-! Physical destinations of the ordinary reads of a translated compute call. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Link.RoomLedger Lemma.Link.QueryTable

/-- The operand and the destinations of its inverse record, in the world and
representative table of the allocating read. -/
def ReadDestination (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (T : List Key) (src p : Place) : Prop :=
  (p = src ∧ InternAt nodes ctx w wid T src) ∨ ∃ (W : eval.query.world.World), ∃ heap ps a, W.ctx = ctx ∧ WfHeap nodes heap ∧
    WorldRep nodes heap W w wid ps T ∧ FamInv nodes w W heap ps ∧
    InverseAt nodes w wid T W heap ps src p ∧ FinRec nodes W heap ps src a ∧ p ∈ a.reads ++ a.families

/-- Each new slot records which processed operand supplied it. The original
place (including its frame) and the table of its materialization stay together. -/
def ReadSlots (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (T : List Key) (sources : Place → Prop) (old out : List Place) : Prop :=
  ∀ p ∈ out, p ∈ old ∨ ∃ src, sources src ∧ ReadDestination nodes ctx w wid T src p

theorem ReadSlots.refl (nodes ctx w wid T sources ps) : ReadSlots nodes ctx w wid T sources ps ps :=
  fun _ mem => .inl mem

theorem ReadSlots.map {nodes ctx w wid T old out} {S R : Place → Prop}
    (slots : ReadSlots nodes ctx w wid T S old out) (src : ∀ p, S p → R p) :
    ReadSlots nodes ctx w wid T R old out :=
  fun p mem => (slots p mem).imp_right fun ⟨q,h,dest⟩ => ⟨q,src q h,dest⟩

theorem ReadSlots.trans {nodes ctx w wid T S old mid out}
    (a : ReadSlots nodes ctx w wid T S old mid) (b : ReadSlots nodes ctx w wid T S mid out) :
    ReadSlots nodes ctx w wid T S old out :=
  fun p mem => (b p mem).elim (a p) Or.inr

theorem ReadSlots.ofLookup {nodes w wid T W heap old raw src} {i : Usize} {V out}
    {S : Place → Prop} (source : S src) (world : WorldRep nodes heap W w wid old T)
    (place : PlaceRep nodes heap raw src) (call : W.id raw = ok (i,V))
    (change : out = old ∨ src ∉ old ∧ out = old ++ [src]) (slot : out[i.val]? = some src)
    (result : WorldRep nodes heap V w wid out T) : ReadSlots nodes W.ctx w wid T S old out := by
  intro q mem
  rcases change with rfl | ⟨absent,rfl⟩
  · exact .inl mem
  · rcases List.mem_append.mp mem with was | added
    · exact .inl was
    · obtain rfl := List.mem_singleton.mp added
      exact .inr ⟨_,source,.inl ⟨rfl,W,heap,old,raw,i,V,rfl,world,place,call,absent,slot,result⟩⟩

theorem RecallSlots.readSlots {nodes w wid T W V h old out src} {S : Place → Prop}
    (slots : RecallSlots nodes w wid T W V h old out src) (source : S src)
    (ctx : V.ctx = W.ctx) (wf : WfHeap nodes h) (world : WorldRep nodes h V w wid out T)
    (fam : FamInv nodes w V h out) : ReadSlots nodes W.ctx w wid T S old out := by
  intro p mem
  rcases slots.2 p mem with old | direct | ⟨a,alloc,record,image⟩
  · exact .inl old
  · exact .inr ⟨src,source,.inl direct⟩
  · exact .inr ⟨src,source,.inr ⟨V,h,out,a,ctx,wf,world,fam,alloc,record,image⟩⟩

/-- A slot allocated during one particular named unit's translated walk. The
    physical index identifies the same place before subsequent units are read. -/
def UnitWalkSlot (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (T : List Key) (R : Key) (out : List Place) (p : Place) : Prop :=
  ∃ (W : eval.query.world.World), ∃ heap before, ∃ (key : Usize), ∃ result V h after, ∃ (j : Nat),
    W.ctx = ctx ∧ WorldRep nodes heap W w wid before T ∧ PathRep heap key.val R ∧
    W.walk heap key true = ok (result,V,h) ∧ WorldRep nodes h V w wid after T ∧
    before <+: after ∧ after <+: out ∧ p ∉ before ∧ after[j]? = some p ∧
      (Demand.Sited w R → ∃ src, Demand.WalkDem w (Demand.ToUnit R) src ∧ ReadDestination nodes ctx w wid T src p)

/-- The state loop interns a size only after the walk has returned its
    reached instances. Earlier walk slots survive a later suspension. -/
def UnitSlot (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (T : List Key) (f : Key × Nat × Nat × Int) (out : List Place) (p : Place) : Prop :=
  UnitWalkSlot nodes ctx w wid T f.1 out p ∨
    InternAt nodes ctx w wid T p ∧ ∃ xs, UnitReads w f xs ∧ p ∈ xs

theorem UnitSlot.extend {nodes ctx w wid T f mid out p}
    (slot : UnitSlot nodes ctx w wid T f mid p) (keep : mid <+: out) :
    UnitSlot nodes ctx w wid T f out p := by
  rcases slot with ⟨W,heap,b,k,r,V,h,a,j,c,i,path,call,o,pre,kept,absent,atJ,origin⟩ | size
  · exact .inl ⟨W,heap,b,k,r,V,h,a,j,c,i,path,call,o,pre,kept.trans keep,absent,atJ,origin⟩
  · exact .inr size

/-- Destinations attributed to one returned or suspended rule call. -/
def RuleDestination (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (T : List Key) (π p : Place) : Prop :=
  ∃ src, DemE w π src ∧ OperandNeed w π src ∧ ReadDestination nodes ctx w wid T src p

def GivenGrowth (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (T : List Key) (π : Place) (old out : List Place) : Prop :=
  ∀ p ∈ out, p ∈ old ∨ RuleDestination nodes ctx w wid T π p ∨
    ∃ f, RoomCount.UnitKeyReq w π f ∧ UnitWalkSlot nodes ctx w wid T f.1 out p

/-- The first rules call consumes the recorded read IDs and a copy of the
abstract result. Its represented output identifies growth inside this call. -/
def GivenPass (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key) (π : Place)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (raw : eval.outcome.Place)
    (step : eval.query.table.Rep) (reads initial : eval.query.table.IdSet) (old out : List Place) : Prop :=
  ∃ copy result V h rep ids elems, step.copy = ok copy ∧
    W.given_rules heap raw step copy reads ⟨initial,initial⟩ = ok (result,V,h,rep,ids,elems) ∧
    WorldRep nodes h V w wid out T ∧ old <+: out ∧ GivenGrowth nodes W.ctx w wid T π old out ∧
    (out ≠ old → (∃ l fb, π.expr = .given l fb) ∧ ¬ LeafW w π)

/-- Physical receipts for every slot allocated after the given rules. -/
def RuleTail (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (wid : Bool)
    (T : List Key) (π : Place) (old out : List Place) : Prop :=
  ∀ p ∈ out, p ∈ old ∨ RuleDestination nodes ctx w wid T π p

theorem RuleTail.withReads {nodes ctx w wid T π old mid out}
    (prior : RuleTail nodes ctx w wid T π old mid)
    (reads : ReadSlots nodes ctx w wid T (fun q => DemE w π q ∧ OperandNeed w π q) mid out) :
    RuleTail nodes ctx w wid T π old out := by
  intro p mem
  rcases reads p mem with held | ⟨q,⟨dem,need⟩,dest⟩
  · exact prior p held
  · exact .inr ⟨q,dem,need,dest⟩

/-- The actual return of the abstract step and, on success, the table just
before the call to given rules. A suspended step has no later allocations. -/
inductive ComputeReadPrefix (nodes : List ir.program.Node) (w : World) (wid : Bool)
    (T : List Key) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (raw : eval.outcome.Place) (π : Place) (old : List Place) : List Place → Prop where
  | suspended {q W1 heap1 out}
      (call : W.astep heap raw = ok (.Err q,W1,heap1))
      (world : WorldRep nodes heap1 W1 w wid out T)
      (paid : ReadSlots nodes W.ctx w wid T (MayReadOwn w π) old out) :
      ComputeReadPrefix nodes w wid T W heap raw π old out
  | rules {res W1 heap1 initial W2 reads slots afterGiven out}
      (call : W.astep heap raw = ok (.Ok res,W1,heap1))
      (empty : IdSetRep initial [])
      (loop : W1.compute_loop res.reads initial 0#usize = ok (worldFields W2 reads))
      (world : WorldRep nodes heap1 W2 w wid slots T)
      (paid : ReadSlots nodes W.ctx w wid T (MayReadOwn w π) old slots)
      (context : W2.ctx = W.ctx)
      (rulesCall : GivenPass nodes w wid T π W2 heap1 raw res.rep reads initial slots afterGiven)
      (kept : afterGiven <+: out) (tail : RuleTail nodes W.ctx w wid T π afterGiven out) :
      ComputeReadPrefix nodes w wid T W heap raw π old out

section Rep

open Lemma.Ir.Room Lemma.Link.QueryCanon Lemma.Link.TableSpec

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool}

/-! ## `World::rep` with the ids it finishes -/

/-- **`World::rep` in the ledger** with the only id it finishes (`rep_L` with the last conjunct
of `recall_L`). -/
theorem rep_source_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {rs : Runs} (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) (h : WL nodes P A N U heapB w wid T rs W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.rep W heap p ⦃ q =>
      (∀ r, q.1 = .Ok r → ∃ rc : eval.query.table.Record,
        W.recall heap p = ok (.Ok rc,q.2) ∧ rc.rep = r ∧
        (P.queryRoom A N ≤ roomCap → ChildRecord q.2.1 q.2.2 rc)) ∧ CellsSmall q.2.2 ∧ ∃ ps',
      RecallSlots nodes w wid T W q.2.1 q.2.2 ps ps' π ∧
      ReadStep P A N nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
      WL nodes P A N U heapB w wid T rs q.2.1 q.2.2 ps' ∧
      (∀ r, q.1 = .Ok r → ∃ a, RepRep nodes q.2.2 r a.rep ∧ FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ∧
      (∀ i : Nat, W.finished.val[i]? = some false → q.2.1.finished.val[i]? = some true →
        ps'[i]? = some π) ⦄ := by
  unfold eval.query.world.World.rep
  step with with_call (recall_source_L E h64 hf hwe hw hcs h hp hπ hroom) as
    ⟨r, W1, heap1, call, source, hcs1, ps1, slots, hst, hmem, hl, hok, herr, hfin⟩
  cases r with
  | Ok v =>
    rw [branch_ok', bind_ok]
    obtain ⟨a, hra, -, haF⟩ := hok v rfl
    refine (spec_ok _).mpr ⟨?_, hcs1, ps1, slots, hst, hmem, hl, fun r e => ?_, fun e he => ?_, hfin⟩
    · intro r eq
      cases eq
      exact ⟨v,call,rfl,fun plan => source plan v rfl⟩
    · injection e with e
      subst e
      exact ⟨a, hra.1, haF⟩
    · cases he
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok]
    refine (spec_ok _).mpr ⟨?_, hcs1, ps1, slots, hst, hmem, hl, fun r e => ?_, fun e' he => ?_, hfin⟩
    · intro r eq; cases eq
    · cases e
    · injection he with he
      subst he
      exact herr e rfl

theorem rep_LF {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {rs : Runs} (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) (h : WL nodes P A N U heapB w wid T rs W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.rep W heap p ⦃ q => CellsSmall q.2.2 ∧ ∃ ps',
      RecallSlots nodes w wid T W q.2.1 q.2.2 ps ps' π ∧
      ReadStep P A N nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
      WL nodes P A N U heapB w wid T rs q.2.1 q.2.2 ps' ∧
      (∀ r, q.1 = .Ok r → ∃ a, RepRep nodes q.2.2 r a.rep ∧ FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ∧
      (∀ i : Nat, W.finished.val[i]? = some false → q.2.1.finished.val[i]? = some true →
        ps'[i]? = some π) ⦄ := by
  exact spec_mono (rep_source_L E h64 hf hwe hw hcs h hp hπ hroom) fun _ result => result.2

end Rep

end Lemma.Link.QueryWorld
