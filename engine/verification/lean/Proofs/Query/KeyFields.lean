module

public import Proofs.Query.RustLists2LookCopy
public import Proofs.Query.RustLists1Over
public import Proofs.Steps.KeyedPlaces
public import Proofs.Steps.KeyedRaiseAllR
public import Proofs.CommonRust

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists
open Lemma.Link.WorldEnsure (table_room_spec)

/-! ## What an element reads -/

/-- The value `u` is an instance whose key places all have an outcome. -/
def valOk (P : Program) (R : Place → ARep) : Value → Bool
  | .inst j => match keyPlaces P j with
    | some ps => ps.all (fun p => !(R p).isEmptyB)
    | none => false
  | _ => false

/-- The key places of the value `u`, an instance whose key places all have an outcome. -/
def valKeys (P : Program) (R : Place → ARep) (u : Value) : List Place :=
  match u with
  | .inst j => match keyPlaces P j with
    | some ps => if ps.all (fun p => !(R p).isEmptyB) then ps else []
    | none => []
  | _ => []

/-- The values whose instances `element_keys` takes for an element. -/
def elemVals (R : Place → ARep) : Thunk → List Value
  | .ready u => [u]
  | .pending e Ψ => (R ⟨Ψ, e⟩).parts.insts.map .inst

/-- An element may be keyed: it may be a violation, or an instance whose key places all have an
outcome. -/
def elemOk (P : Program) (R : Place → ARep) (t : Thunk) : Bool :=
  elemViolation R t || (elemVals R t).any (valOk P R)

/-- The places that an element reads: its own, and the key places of the instances it may be. -/
def elemReads (P : Program) (R : Place → ARep) (t : Thunk) : List Place :=
  t.reads ++ (elemVals R t).flatMap (valKeys P R)

/-- **The key places that `instance_keys` looks up are given**: all of them, or those up to and with
the first whose set is empty (`reps_in_order`). -/
def KeysLooked (gv : List Place) (R : Place → ARec) (ps : List Place) : Prop :=
  (∀ σ ∈ ps, σ ∈ gv) ∨
    ∃ d σ, ps[d]? = some σ ∧ (R σ).rep.isEmptyB = true ∧ ∀ σ' ∈ ps.take (d + 1), σ' ∈ gv

/-- The places that `element_keys` looks up are given. -/
def ElemLooked (gv : List Place) (R : Place → ARec) (P : Program) (t : Thunk) : Prop :=
  (∀ ρ ∈ t.reads, ρ ∈ gv) ∧ ∀ u ∈ elemVals (repOf R) t, ∀ j ps, u = .inst j →
    keyPlaces P j = some ps → KeysLooked gv R ps

/-- A place that `element_keys` needs and that is not given. -/
def KeyMiss (gv : List Place) (R : Place → ARec) (P : Program) (t : Thunk) (σ : Place) : Prop :=
  σ ∉ gv ∧ (σ ∈ t.reads ∨ (∀ ρ ∈ t.reads, ρ ∈ gv) ∧ ∃ j ps, Value.inst j ∈ elemVals (repOf R) t ∧
    keyPlaces P j = some ps ∧ σ ∈ ps)

/-- An error that is a stop for the indices or a need of a place of `S`. -/
def HaltOf (nodes : List ir.program.Node) (heap : eval.heap.Heap) (S : Place → Prop) :
    eval.query.table.Halt → Prop
  | .Stop s => s = .Index
  | .Need q => ∃ σ, PlaceRep nodes heap q σ ∧ S σ

theorem HaltOf.mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {S T : Place → Prop} {e : eval.query.table.Halt} (h : HaltOf nodes heap S e)
    (hx : HeapExtends heap heap') (hST : ∀ σ, S σ → T σ) : HaltOf nodes heap' T e := by
  cases e with
  | Stop s => exact h
  | Need q =>
    obtain ⟨σ, hq, hs⟩ := h
    exact ⟨σ, placeRep_mono (nodesMono_refl _) hx hq, hST σ hs⟩

/-- A `KeyRun` of the Rust holds the places `rds`; `top0` says whether a place read before may have
a `present` source. -/
def RunRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (R : Place → ARep) (top0 : Bool)
    (run : eval.query.astep.lists.KeyRun) (rds : List Place) : Prop :=
  List.Forall₂ (PlaceRep nodes heap) run.reads.val rds ∧
    run.any_top = (top0 || rds.any fun p => (R p).isTop)

theorem RunRep.mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {R : Place → ARep} {top0 : Bool} {run : eval.query.astep.lists.KeyRun} {rds : List Place}
    (h : RunRep nodes heap R top0 run rds) (hx : HeapExtends heap heap') :
    RunRep nodes heap' R top0 run rds :=
  ⟨h.1.imp fun _ _ hp => placeRep_mono (nodesMono_refl _) hx hp, h.2⟩

/-- The heap with `a` more cells, or up to the room checked. -/
def CellsTo (heap heap' : eval.heap.Heap) (a : Nat) : Prop :=
  heap'.cells.val.length ≤ heap.cells.val.length + a ∨ heap'.cells.val.length ≤ heapRoom + 1

theorem kept_pureEnv {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx}
    (h : PureEnvR ctx heap c) (hg : Kept ctx.program.exprs.nodes.val heap heap') :
    PureEnvR ctx heap' c :=
  ⟨h.1, h.2.1, hg.2.1, h.2.2.2.1, hg.2.2, h.2.2.2.2.2⟩

/-! ## `key_places` -/

theorem key_frame_result {ctx : eval.context.Ctx} {h out : eval.heap.Heap} {i j : Usize}
    {p : eval.outcome.Place} (call : eval.keyed.key_place ctx h i j = ok (p,out)) :
    eval.keyed.try_key_place plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer
      ctx h i j () = ok (.Ok p,out,()) := by
  unfold eval.keyed.key_place at call
  obtain ⟨⟨r,dst,⟨⟩⟩,create,answer⟩ := (bind_eq_ok ..).mp call
  cases r <;> simp only [uncurry] at answer
  · cases ok_injective answer
    exact create
  · simp at answer

open Lemma.plan.occurrences.Direct.Insts

structure KeyFieldCalls {M : Type} (frames : eval.cells.FrameBuffer M)
    (slots : plan.typing.Slot M eval.outcome.Place) (live : M → Prop)
    (denied : M → eval.storage.Stop → Prop) (ctx : eval.context.Ctx) (inst : Usize)
    (base count : Nat) : Prop where
  frame : ∀ s, live s → ∀ {h : eval.heap.Heap} {m p out}, h.cells.val.length ≤ heapRoom →
    h.cells.val.length < base + count → eval.keyed.key_place ctx h inst m = ok (p,out) → ∃ t,
      (eval.keyed.try_key_place frames ctx h inst m s = ok (.Ok p,out,t) ∧ live t) ∨
      ∃ reason, eval.keyed.try_key_place frames ctx h inst m s = ok (.Err reason,h,t) ∧
        denied t reason
  store : KeyStore slots live denied count

/-- **`key_places`**: the key places of an instance, or the stop for the room. -/
theorem key_places_with_storage {M : Type} {frames : eval.cells.FrameBuffer M}
    {slots : plan.typing.Slot M eval.outcome.Place} {state : M}
    {live : M → Prop} {denied : M → eval.storage.Stop → Prop} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hpe : PureEnvR ctx heap c) {inst : Usize} {I : Instance}
    (hI : InstanceRep ctx.program.exprs.nodes.val heap inst.val I) {ps : List Place}
    (hps : keyPlaces c.prog I = some ps)
    (calls : KeyFieldCalls frames slots live denied ctx inst heap.cells.val.length ps.length) (start : live state) :
    eval.query.astep.lists.key_places frames slots ctx heap inst state ⦃ r =>
      Kept ctx.program.exprs.nodes.val heap r.2.1 ∧ CellsTo heap r.2.1 0 ∧
      r.2.1.cells.val.length ≤ heap.cells.val.length + ps.length ∧
      ((live r.2.2 ∧ eval.query.astep.lists.key_places Lemma_irEvalCellsFrameBuffer
        (Lemma_irPlanTypingSlot eval.outcome.Place) ctx heap inst () = ok (r.1,r.2.1,()) ∧ (∀ e, r.1 = .Err e → e = .Stop .Index) ∧
        ∀ keys, r.1 = .Ok keys → List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) keys.val ps) ∨
       ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2 reason) ⦄ := by
  set nodes := ctx.program.exprs.nodes.val with hnodes
  have hkl := Lemma.Ir.ListKeysProof.keyPlaces_length hps
  generalize first : eval.query.astep.lists.key_places Lemma_irEvalCellsFrameBuffer
        (Lemma_irPlanTypingSlot eval.outcome.Place) ctx heap inst () = direct
  unfold eval.query.astep.lists.key_places
  obtain ⟨len, hlen, hlenv⟩ := spec_imp_exists
    (kd_key_len_spec ctx heap c.prog hpe.1 inst I hI (by rw [hkl]; rfl))
  rw [hlen, bind_ok]
  have hlen' : len.val = ps.length := by rw [hkl] at hlenv; simp at hlenv; omega
  unfold eval.query.astep.lists.key_places at first
  rw [hlen,bind_ok] at first
  unfold eval.query.astep.lists.key_places_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × M × alloc.vec.Vec eval.outcome.Place × Usize =>
      ps.length - x.2.2.2.val)
    (inv := fun x => live x.2.1 ∧
      eval.query.astep.lists.key_places_loop Lemma_irEvalCellsFrameBuffer
        (Lemma_irPlanTypingSlot eval.outcome.Place) ctx.program ctx.annotations ctx.tables
        ctx.request x.1 inst () len x.2.2.1 x.2.2.2 = direct ∧ x.1.cells.val.length ≤ heap.cells.val.length + x.2.2.2.val ∧
      x.2.2.2.val ≤ ps.length ∧ Kept nodes heap x.1 ∧ CellsTo heap x.1 0 ∧
      List.Forall₂ (PlaceRep nodes x.1) x.2.2.1.val (ps.take x.2.2.2.val))
  · rintro ⟨h, s, keys, m⟩ ⟨active,same,before,hm, hg, hc, hk⟩
    simp only at before hm hg hc hk ⊢
    unfold eval.query.astep.lists.key_places_loop at same
    rw [loop.eq_1] at same
    dsimp only [uncurry,eval.query.astep.lists.key_places_loop.body] at same
    unfold eval.query.astep.lists.key_places_loop.body
    by_cases hlt : m < len
    · have hlt' : m.val < ps.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨r1,room,hr1⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len h.cells))
      rw [room,bind_ok]
      simp only [hlt,↓reduceIte,room,bind_ok] at same
      cases r1 with
      | Err e =>
        simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
        simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err'] at same
        exact ⟨hg, hc, by omega, .inl ⟨active,same.symm, fun e' he' => by cases he'; exact hr1, fun _ h' => by cases h'⟩⟩
      | Ok u =>
      have hcap : h.cells.val.length ≤ heapRoom := by simpa using hr1
      simp only [QueryWorld.branch_ok', bind_ok]
      have hbig : 4294967295 ≤ Usize.max := by scalar_tac
      obtain ⟨p, h', hkp, hx, hw', hcs', hl', hp⟩ :=
        keyPlace_at (kept_pureEnv hpe hg) (by omega)
          (instanceRep_mono (nodesMono_refl _) hg.1 hI) hps hlt'
      obtain ⟨s1,⟨create,active1⟩ | ⟨reason,no,stop⟩⟩ :=
        calls.frame s active hcap (by omega) hkp
      case inr =>
        simp only [no,uncurry,bind_ok,eval.query.astep.lists.allocated,QueryWorld.branch_err',
          QueryWorld.from_residual_err',spec_ok]
        exact ⟨hg,hc,by omega,.inr ⟨reason,rfl,stop⟩⟩
      simp only [create,uncurry,bind_ok,eval.query.astep.lists.allocated,QueryWorld.branch_ok']
      have hkl : keys.val.length = m.val := by
        have := hk.length_eq
        simp only [List.length_take] at this
        omega
      obtain ⟨keys1, hke, hkeys1⟩ := Lemma.Link.gv_push_ok keys p (by scalar_tac)
      have hg' : Kept nodes heap h' := hg.trans ⟨hx,hw',hcs'⟩
      have hc' : CellsTo heap h' 0 := by unfold CellsTo; omega
      obtain ⟨s2,⟨store,active2⟩ | ⟨reason,dst,no,stop⟩⟩ :=
        calls.store s1 active1 (by rw [hkl]; exact hlt') hke
      case inr =>
        simp only [no,uncurry,bind_ok,QueryWorld.branch_err',
          QueryWorld.from_residual_err',spec_ok]
        exact ⟨hg',hc',by omega,.inr ⟨reason,rfl,stop⟩⟩
      simp only [store,uncurry,bind_ok,QueryWorld.branch_ok']
      obtain ⟨m1, hme, hm1⟩ := Cursor.usize_succ (k := m) (by scalar_tac)
      rw [hme, bind_ok, spec_ok]
      have ctxEq : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx := rfl
      simp only [QueryWorld.branch_ok',bind_ok,ctxEq,key_frame_result hkp,uncurry,
        eval.query.astep.lists.allocated,Lemma_irPlanTypingSlot.store,hke,hme] at same
      refine ⟨⟨active2,same,by dsimp only; omega,by dsimp only; omega, hg', hc', ?_⟩, by dsimp only; omega⟩
      · dsimp only
        rw [hkeys1, hm1, Lemma.Link.QueryGraph.take_succ_of (List.getElem?_eq_getElem hlt')]
        exact List.rel_append (hk.imp fun _ _ hq => placeRep_mono (nodesMono_refl _) hx hq)
          (.cons (hp _ (List.getElem?_eq_getElem hlt')) .nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : m.val = ps.length := by scalar_tac
      rw [hin, List.take_length] at hk
      simp only [hlt,↓reduceIte,bind_ok] at same
      exact ⟨hg, hc, by omega, .inl ⟨active,same.symm, fun _ h' => (by cases h'), fun ks h' => by cases h'; exact hk⟩⟩
  · exact ⟨start,first,by simp,by simp, Kept.refl hpe.2.2.1 hpe.2.2.2.2.1, by unfold CellsTo; dsimp only; omega,
      by simp [alloc.vec.Vec.new]⟩

theorem direct_fields (ctx : eval.context.Ctx) (inst : Usize) (base count : Nat) :
    KeyFieldCalls plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      (fun _ => True) (fun _ _ => False) ctx inst base count := by
  constructor
  · intro s _ h m p out _ _ call
    exact ⟨(),.inl ⟨key_frame_result call,trivial⟩⟩
  · exact direct_store count

end Lemma.Link.QueryLists
