module
public import Proofs.Query.RustCloseRecord
public import Proofs.Query.RoomLedgerWorld
public import Proofs.Query.PrivateEnsure

/-! Part C10a of goal 5, run 3: **`World::ensure` of a place already finished**, and `record` and
`follows` of such a place, with no place asked for.

`ensure` of a place whose id is finished: `id` finds it (no padding), the loop runs once, `advance`
returns at once (`advance_finished`), the flag `waiting` of the place is set and reset, so the world
and the heap are those it started from. `record` of it is then `recall` alone (`RecallFSpec`).

`visit` records the canonical places met in the nodes. A canonical place is finished once a place
it is the canonical place of is finished: `advance` finishes a place either by `compute` (the place
is its own canonical place) or by `materialize` (its canonical place is finished). The post of
`EnsureAt` (C9a) does not say it; `EnsureFinCanon` is that conjunct, the named premise of
`canonical_of_specF` (requested of C9a in c9_split.md). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {wid : Bool} {G : List Key → Prop}

/-- Setting a flag to `true` and then back to its old value `false` gives the flags back. -/
theorem set_set_back {v : alloc.vec.Vec Bool} {i : Usize} (h : v.val[i.val]? = some false) :
    alloc.vec.Vec.set (alloc.vec.Vec.set v i true) i false = v := by
  apply alloc.vec.Vec.ext
  have hl : i.val < v.val.length := (List.getElem?_eq_some_iff.mp h).1
  simp only [alloc.vec.Vec.set_val_eq, List.set_set]
  apply List.ext_getElem?
  intro j
  by_cases hj : j = i.val
  · subst hj
    rw [List.getElem?_set_self hl, h]
  · rw [List.getElem?_set_ne (Ne.symm hj)]

/-- **`World::ensure` of a finished place**: its id, the world and the heap unchanged. -/
theorem ensure_finished_spec (hwe : WfExprs nodes) {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {W : eval.query.world.World} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) {i : Nat} (hi : ps[i]? = some π)
    (hfin : W.finished.val[i]? = some true) (hwt : W.waiting.val[i]? = some false)
    (hroom : ps.length + 2 ≤ Usize.max) :
    eval.query.world.World.ensure W heap p ⦃ r => r.1.val = i ∧ r.2.1 = W ∧ r.2.2 = heap ∧
      ∀ check : PrivateCheck, check.heap heap → check.stack [r.1] → check.stack [] →
        EnsureRun check W heap p r.1 W heap ⦄ := by
  unfold eval.query.world.World.ensure
  refine spec_bind (with_call (world_id_of_slot hwe hw h hp hi hroom)) ?_
  rintro ⟨id,W1⟩ ⟨lookup,hide,hW1⟩
  subst hW1 hide
  step with with_call (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) id (by simp; omega)) as ⟨stk, push, hstk⟩
  have hstk' : stk.val = [id] := by rw [hstk]; rfl
  unfold eval.query.world.World.ensure_loop0
  have hbodyS : eval.query.world.World.ensure_loop0.body W1 heap stk ⦃ y =>
      y = cont (W1, heap, alloc.vec.Vec.new Usize) ∧
      ∀ check : PrivateCheck, check.heap heap → check.stack [id] →
        EnsureTurn check (W1,heap,stk) y ⦄ := by
    unfold eval.query.world.World.ensure_loop0.body
    have hb : alloc.vec.Vec.is_empty stk = ok false := by
      simp [alloc.vec.Vec.is_empty, hstk']
    rw [hb, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hn : alloc.vec.Vec.len stk = 1#usize := by
      apply usize_ext; simp [alloc.vec.Vec.len, hstk']
    obtain ⟨z, hz, hzv⟩ := usize_sub_ok (x := alloc.vec.Vec.len stk) (y := 1#usize)
      (by simp [hn])
    have hz0 : z.val = 0 := by rw [hn] at hzv; simpa using hzv
    rw [hz, bind_ok]
    have htop : stk.val[z.val]? = some id := by rw [hstk', hz0]; rfl
    rw [vec_index_ok htop, bind_ok]
    step with index_mut_usize_spec' hwt as ⟨q0, hq0⟩
    subst hq0
    have hfin' : ({ W1 with waiting := alloc.vec.Vec.set W1.waiting id true } :
        eval.query.world.World).finished.val[id.val]? = some true := hfin
    rw [advance_finished hfin', bind_ok]
    have hwt1 : (alloc.vec.Vec.set W1.waiting id true).val[id.val]? = some true := by
      have hl : id.val < W1.waiting.val.length := (List.getElem?_eq_some_iff.mp hwt).1
      simp [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hl]
    step with index_mut_usize_spec' hwt1 as ⟨q1, hq1⟩
    subst hq1
    refine spec_bind (with_call (alloc.vec.Vec.resize_spec _ stk z 0#usize rfl)) ?_
    rintro s ⟨resize,hs⟩
    rw [spec_ok]
    have hs0 : s = alloc.vec.Vec.new Usize := by
      apply alloc.vec.Vec.ext
      rw [hs, hstk', hz0, resize_take _ _ _ (by simp)]
      rfl
    subst hs0
    rw [set_set_back hwt]
    refine ⟨rfl,fun check paid one => ⟨paid,?_,z,id,_,hz,htop,advance_finished hfin',.hit hfin',
      _,resize,?_,?_⟩⟩
    · change check.stack stk.val
      rw [hstk']
      exact one
    · rw [hz0]; rfl
    · simp only [set_set_back hwt]
  obtain ⟨y, hy, hyv, turn⟩ := spec_imp_exists hbodyS
  subst hyv
  have hy' : (fun x : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec Usize =>
      match x with
      | (a, b, c) => eval.query.world.World.ensure_loop0.body a b c) (W1, heap, stk) =
      ok (cont (W1, heap, alloc.vec.Vec.new Usize)) := hy
  rw [Lists.lc_loop_cont hy']
  have hbody2 : eval.query.world.World.ensure_loop0.body W1 heap (alloc.vec.Vec.new Usize) =
      ok (done (tup W1 heap)) := by
    unfold eval.query.world.World.ensure_loop0.body
    have hb : alloc.vec.Vec.is_empty (alloc.vec.Vec.new Usize) = ok true := by
      simp [alloc.vec.Vec.is_empty]
    rw [hb, bind_ok]
    rfl
  have hb2' : (fun x : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec Usize =>
      match x with
      | (a, b, c) => eval.query.world.World.ensure_loop0.body a b c)
      (W1, heap, alloc.vec.Vec.new Usize) = ok (done (tup W1 heap)) := hbody2
  rw [Lists.lc_loop_done hb2', bind_ok]
  exact (spec_ok _).mpr ⟨rfl,rfl,rfl,fun check paid one empty =>
    ⟨W1,stk,lookup,push,hstk',.more hy (turn check paid one)
      (.stop hbody2 ⟨paid,empty,rfl,rfl⟩)⟩⟩

/-- The flag `waiting` of a place of the world in the run of `close` is `false`. -/
theorem cworld_waiting {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hM : CWorld nodes ctx w wid G W heap ps T) {i : Nat} (hi : i < ps.length) :
    W.waiting.val[i]? = some false := by
  have hl : i < W.waiting.val.length := by rw [hM.rep.waitingLen]; exact hi
  have h := hM.idle i
  rw [List.getElem?_eq_getElem hl] at h ⊢
  cases hb : W.waiting.val[i] <;> simp_all

end Lemma.Link.QueryClose
