module
public import Proofs.Query.CollectionStore
public import Proofs.Query.WalkDirect

public import Proofs.Query.WorldHeap
public import Proofs.Query.RustSearchMember

/-! **The instances that a rep holds and that an element of a list may force to**: `insts_of` and
`World::forced_insts` (`world.rs`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## `insts_of` -/

/-- Project the instance values in order. Each write starts from the state
returned by its predecessor, including the capacity of the output vector. -/
theorem insts_checked {M : Type} (slots : plan.typing.Slot M Usize)
    {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a)
    (active : M → Prop) (denied : M → eval.storage.Stop → Prop)
    (start : M) (initial : active start)
    (write : QueryLists.KeyStore slots active denied a.parts.insts.length) :
    eval.query.world.try_insts_of slots heap r start ⦃ z =>
      (∃ out, z.1 = .Ok out ∧ active z.2 ∧
        List.Forall₂ (fun x J => InstanceRep nodes heap x.val J) out.val a.parts.insts ∧
        out.val.length ≤ heap.cells.val.length) ∨
      ∃ reason, z.1 = .Err reason ∧ denied z.2 reason ⦄ := by
  obtain ⟨values,call,hf⟩ := QuerySearch.borrowed_instances h
  have hlen := hf.length_eq
  have hmax := QuerySearch.repRep_insts_le h
  unfold eval.query.world.try_insts_of
  rw [call, bind_ok]
  unfold eval.query.world.try_insts_of_loop
  apply loop.spec_decr_nat
    (measure := fun q : M × alloc.vec.Vec Usize × Usize => a.parts.insts.length - q.2.2.val)
    (inv := fun q => active q.1 ∧ q.2.2.val ≤ a.parts.insts.length ∧
      List.Forall₂ (fun x J => InstanceRep nodes heap x.val J) q.2.1.val (a.parts.insts.take q.2.2.val))
  · rintro ⟨t,out,i⟩ ⟨live,hi,ho⟩
    dsimp only at live hi ho ⊢
    unfold eval.query.world.try_insts_of_loop.body
    have length := Slice.len_val values
    by_cases hlt : i < Slice.len values
    · have hlt' : i.val < a.parts.insts.length := by rw [← hlen]; scalar_tac
      obtain ⟨J,hJ⟩ : ∃ J, a.parts.insts[i.val]? = some J := ⟨_,List.getElem?_eq_getElem hlt'⟩
      obtain ⟨x,hx,hv⟩ := Lemma.Link.forall₂_getElem?' hf hJ
      simp only [hlt, ↓reduceIte, Lemma.Link.typ_slice_index _ _ _ hx, bind_ok]
      obtain ⟨j,hj,j',rfl,hjr⟩ := spec_imp_exists (gv_instance_of_value hv)
      rw [hj, bind_ok]
      have hol : out.val.length = i.val := by rw [ho.length_eq,List.length_take]; omega
      refine spec_bind (write.append (hmax.trans (alloc.vec.Vec.len_ineq heap.cells)) t out j' live (by omega)) ?_
      rintro ⟨res,s,o⟩ (⟨rfl,push,live'⟩ | ⟨reason,rfl,stop⟩)
      · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have := alloc.vec.Vec.len_ineq heap.cells
        obtain ⟨i2,hi2,hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
        rw [hi2,bind_ok,spec_ok]
        have hi2' : i2.val = i.val + 1 := by simpa using hi2v
        refine ⟨⟨live',by dsimp only; omega,?_⟩,by dsimp only; omega⟩
        dsimp only
        rw [push,hi2',List.take_add_one,hJ]
        exact List.rel_append ho (List.Forall₂.cons hjr .nil)
      ·
        simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
        exact .inr ⟨reason,rfl,stop⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have he : i.val = a.parts.insts.length := by rw [← hlen] at hi ⊢; scalar_tac
      rw [he,List.take_length] at ho
      exact .inl ⟨out,rfl,live,ho,ho.length_eq.symm ▸ hmax⟩
  · exact ⟨initial,by simp,by simp⟩

/-- **`insts_of`**: the instances of the values of a rep, in order (none of a `Single`). -/
theorem insts_of_spec {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a) :
    Lemma.Link.WorldStorage.directInsts heap r ⦃ out =>
      List.Forall₂ (fun x J => InstanceRep nodes heap x.val J) out.val a.parts.insts ∧
        out.val.length ≤ heap.cells.val.length ⦄ := by
  unfold Lemma.Link.WorldStorage.directInsts
  refine spec_bind (insts_checked _ h _ _ () trivial (QueryLists.direct_store _)) ?_
  · rintro ⟨res,s⟩ (⟨out,rfl,-,rep,le⟩ | ⟨reason,-,bad⟩)
    · simp only [uncurry,plan.types.copied,spec_ok]; exact ⟨rep,le⟩
    · contradiction

/-! ## `forced_insts` -/

/-- The loop of `forced_insts`: every instance, with the place that forcing it reads. -/
theorem forced_loop_spec (W : eval.query.world.World) (f e : Usize) (js : alloc.vec.Vec Usize) :
    eval.query.world.World.try_forced_insts_loop (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _) W () (alloc.vec.Vec.new _) f e js 0#usize ⦃ r =>
      ∃ out : alloc.vec.Vec (Usize × Option eval.outcome.Place),
        r = (.Ok out, W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.table,
          W.finished, W.waiting, W.prev, W.changed, W.later, W.made, W.asked, W.wanted, W.runs,
          W.gives, W.stack, W.paths, W.named, W.met, W.ways, W.walk_index, W.walks, W.globals,
          W.global_sets, ()) ∧
        out.val = js.val.map
          (fun j => (j, some ({ frame := f, expr := e } : eval.outcome.Place))) ⦄ := by
  unfold eval.query.world.World.try_forced_insts_loop
  apply loop.spec_decr_nat
    (measure := fun q : plan.occurrences.Direct × alloc.vec.Vec (Usize × Option eval.outcome.Place) × Usize =>
      js.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ js.val.length ∧
      q.2.1.val = (js.val.take q.2.2.val).map
        (fun j => (j, some ({ frame := f, expr := e } : eval.outcome.Place))))
  · rintro ⟨⟨⟩, out, i⟩ ⟨hi, ho⟩
    dsimp only at hi ho ⊢
    unfold eval.query.world.World.try_forced_insts_loop.body
    by_cases hlt : i < alloc.vec.Vec.len js
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < js.val.length := by simpa using hlt
      obtain ⟨j, hj⟩ : ∃ j, js.val[i.val]? = some j := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hj, bind_ok]
      have hmax := alloc.vec.Vec.len_ineq js
      have hol : out.val.length = i.val := by rw [ho]; simp; omega
      obtain ⟨out1, ho1, ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out
        (j, some ({ frame := f, expr := e } : eval.outcome.Place)) (by omega))
      simp only [
        plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
        eval.query.astep.lists.allocated, core.result.Result.Insts.CoreOpsTry.branch, uncurry, bind_ok, ho1]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi2, bind_ok, spec_ok]
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      refine ⟨⟨show i2.val ≤ js.val.length by omega, ?_⟩,
        show js.val.length - i2.val < js.val.length - i.val by omega⟩
      show out1.val = _
      rw [ho1v, hi2', List.take_add_one, hj, ho]
      simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = js.val.length := by
        have : ¬ i.val < js.val.length := by simpa using hlt
        omega
      rw [this, List.take_length] at ho
      exact ⟨out, rfl, ho⟩
  · exact ⟨by simp, by simp [alloc.vec.Vec.new]⟩

/-- What `forced_insts` gives of an element `τ`: the instances that its record says it may force to,
each with the place that forcing it reads (none for a ready value), at most as many as the cells. -/
structure ForcedOk (nodes : List ir.program.Node) (R : Place → ARec) (heap : eval.heap.Heap)
    (τ : Thunk) (fs : List (Usize × Option eval.outcome.Place)) : Prop where
  insts : List.Forall₂ (fun x J => InstanceRep nodes heap x.1.val J) fs (forcedInsts R τ)
  ready : ∀ v, τ = .ready v → ∀ x ∈ fs, x.2 = none
  pending : ∀ e Ψ, τ = .pending e Ψ → ∀ x ∈ fs, ∃ p, x.2 = some p ∧ PlaceRep nodes heap p ⟨Ψ, e⟩
  len : fs.length ≤ heap.cells.val.length

/-- **`World::forced_insts`** of an element whose place, when it is pending, is below `π`. -/
theorem forced_insts_spec (A : At nodes c w R E id.val π pi W heap ps) {t : Usize} {τ : Thunk}
    (ht : ThunkRep nodes heap t.val τ)
    (hb : ∀ e Ψ, τ = .pending e Ψ → Below w c.ann π ⟨Ψ, e⟩) :
    Lemma.Link.WorldStorage.directForced W heap t ⦃ r => r.2.2 = heap ∧
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun fs _ =>
        ForcedOk nodes R heap τ fs.val ∧
        ∀ e Ψ, τ = .pending e Ψ → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) ⦄ := by
  unfold Lemma.Link.WorldStorage.directForced eval.query.world.World.try_forced_insts
  cases ht with
  | @ready _ v x hc hv =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    by_cases hx : ∃ I, x = .inst I
    · obtain ⟨I, rfl⟩ := hx
      obtain ⟨j, hj, j', rfl, hjr⟩ := spec_imp_exists (gv_instance_of_value hv)
      rw [hj, bind_ok]
      dsimp only
      obtain ⟨out, ho, hov⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
        (alloc.vec.Vec.new (Usize × Option eval.outcome.Place)) (j', none)
        (by have := usize_big; simp [alloc.vec.Vec.new]; omega))
      simp only [
        plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
        eval.query.astep.lists.allocated, core.result.Result.Insts.CoreOpsTry.branch, uncurry, bind_ok, ho, spec_ok]
      have hov' : out.val = [(j', none)] := by rw [hov]; simp [alloc.vec.Vec.new]
      refine ⟨trivial, A.ok ⟨?_, fun _ _ h => by cases h⟩⟩
      rw [hov']
      refine ⟨.cons hjr .nil, fun _ _ y hy => by simp at hy; rw [hy], fun _ _ h => (by cases h), ?_⟩
      have := (List.getElem?_eq_some_iff.mp hc).1
      simp; omega
    · have hn : eval.cells.instance_of_value heap v = ok none := by
        cases hv <;> first
          | exact absurd ⟨_, rfl⟩ hx
          | exact given_instance_of_value_other _ _ _ (by assumption) (by intro i h; cases h)
      simp only [hn, bind_ok, uncurry, spec_ok]
      refine ⟨trivial, A.ok ⟨⟨?_, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
        by simp [alloc.vec.Vec.new]⟩, fun _ _ h => by cases h⟩⟩
      have : forcedInsts R (.ready x) = [] := by
        cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ hx
      rw [this]
      simp [alloc.vec.Vec.new]
  | @pending _ e f x Φ hc hex hf =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    have hp : PlaceRep nodes heap { frame := f, expr := e } ⟨Φ, x⟩ := ⟨hf, hex⟩
    simp only [WorldStorage.try_recall_eq,Std.bind_assoc,uncurry,bind_ok]
    refine spec_bind (recall_spec A hp (hb x Φ rfl)) ?_
    rintro ⟨r,W1⟩ hr
    cases r with
    | Err h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, from_halt, spec_ok]
      exact ⟨trivial, hr.err⟩
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,Std.bind_assoc,uncurry]
      obtain ⟨ps1, n, M, K, hrecord⟩ := hr
      have hra := hrecord.1.1
      have hrec := hrecord.2.1
      refine spec_bind (insts_checked _ hra _ _ () trivial (QueryLists.direct_store _)) ?_
      rintro ⟨res,⟨⟩⟩ (⟨js,rfl,-,hjs,hjsl⟩ | ⟨reason,-,bad⟩)
      case inr => contradiction
      simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,Std.bind_assoc]
      refine spec_bind (forced_loop_spec W1 f e js) ?_
      rintro _ ⟨out, rfl, hov⟩
      refine (spec_ok _).mpr ⟨rfl, ps1, n, M, K, ?_, fun e' Ψ' h => by cases h; exact hrec⟩
      rw [hov]
      refine ⟨List.forall₂_map_left_iff.mpr hjs, fun _ h => (by cases h), fun e' Ψ' h y hy => ?_, by
        simpa using hjsl⟩
      cases h
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
      exact ⟨_, rfl, hp⟩


end Lemma.Link.WorldEnsure
