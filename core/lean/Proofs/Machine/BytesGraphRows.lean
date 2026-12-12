module
public import Proofs.Machine.BytesGraphSites
public import Proofs.Steps.GivenReadsListLoop

/-! Row-key traversal before filtering or sharing. Each occurrence of a
range endpoint, list item and factor spends its own request-value cost. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Closure
open Lemma.Link.QueryGraphKnown Lemma.Link.HeapSpec Lemma.Link.QueryClose Lemma.Link.QueryWorld
open Lemma.eval.query.graph

namespace Lemma.Machine

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}
  {W : eval.query.world.World} {w : World} {L : Limits} {ps : List Place}
  {a : AClosed} {rv : ReqVal} {vals : List eval.request.ReqVal}

/-- Both vectors of path_segments, even for the unfiltered key_rows
test. Each prefix intern hits an existing cell. -/
def PathCopy (heap : eval.heap.Heap) (id : Usize) (k : Key) : Prop :=
  ∃ back forward,
    eval.cells.path_segments_loop0 heap (alloc.vec.Vec.new eval.heap.Seg) id = ok back ∧
    eval.cells.path_segments heap id = ok forward ∧ forward.val = back.val.reverse ∧
    forward.val.length = k.length ∧ GraphRoom back.val.length segBytes ∧
    GraphRoom forward.val.length segBytes ∧
    ∀ n : Usize, n.val ≤ k.length → ∃ p,
      eval.cells.path_of_prefix heap forward.deref n = ok (p,heap) ∧
      PathRep heap p.val (k.take n.val)

theorem pathCopy {id : Usize} {k} (wf : WfHeap nodes heap) (bytes : HeapBytes heap)
    (path : PathRep heap id.val k) : PathCopy heap id k := by
  obtain ⟨back,first,rep,len⟩ := spec_imp_exists (Encode.path_loop0_spec heap wf id k path)
  have size := cells_le_of_bytes bytes
  have lt := path.lt
  obtain ⟨f,second,rev⟩ := spec_imp_exists (Encode.path_loop1_spec back (alloc.vec.Vec.new _)
    back.len (by simp) (by simp) (by have := heap.cells.property; omega))
  have rel : List.Forall₂ SegRep f.val k := by rwa [rev]
  have fit : GraphRoom back.val.length segBytes :=
    graphRoomOf (by unfold graphLimit; omega) (by decide)
  refine ⟨back,f,first,by unfold eval.cells.path_segments; rw [first,bind_ok]; exact second,
    rev,rel.length_eq,fit,by simpa [rev] using fit,?_⟩
  intro n hn
  obtain ⟨⟨p,h⟩,call,same,hp⟩ := spec_imp_exists
    (path_of_prefix_hit wf f.deref k (by simpa using rel) path n hn)
  dsimp only at same
  subst h
  exact ⟨p,call,hp⟩

theorem namedFactor {i f} (rep : ReqValRep vals heap i rv) (named : rv.Names f) :
    ∃ x, ReqFactorRep heap x f := by
  induction named generalizing i with
  | amount mem =>
    cases rep with
    | amount _ _ _ fs =>
      obtain ⟨x,-,hx⟩ := QueryWorld.forall₂_mem_right fs mem
      exact ⟨x,hx⟩
  | rangeLo _ ih => cases rep with | range _ lo _ => exact ih lo
  | rangeHi _ ih => cases rep with | range _ _ hi => exact ih hi
  | item mem _ ih =>
    cases rep with
    | list _ xs =>
      obtain ⟨j,-,hj⟩ := QueryWorld.forall₂_mem_right xs mem
      exact ih hj

/-- The factor and pair loops share the credit of the popped amount.
Each pair push consumes one segment, including a duplicate path id. -/
def FactorWork (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (out : alloc.vec.Vec Usize) (fs : List (Key × Nat × Nat × Int)) (budget : Nat) : Prop :=
  out.val.length + fln fs ≤ budget ∧
  ∀ q, FacInv nodes fs heap out q → q.1 = heap ∧ q.2.1.val.length ≤ budget ∧
    ∀ h : q.2.2.val < fs.length, ∀ r,
      PairInv nodes fs[q.2.2.val].1 heap q.2.1 0 r →
      r.1 = heap ∧ r.2.1.val.length ≤ budget

theorem factorWork {out : alloc.vec.Vec Usize} {fs budget} (bill : out.val.length + fln fs ≤ budget) :
    FactorWork nodes heap out fs budget := by
  refine ⟨bill,?_⟩
  rintro q ⟨-,-,-,eq,new,append,paid,-⟩
  rw [append,List.length_append]
  refine ⟨eq,by omega,?_⟩
  rintro h r ⟨-,-,-,-,same,extra,push,cost,-⟩
  rw [push,append,List.length_append,List.length_append]
  rw [fln_drop h] at paid
  exact ⟨same,by omega⟩

/-- Outstanding work is charged with multiplicity. For lists the high
water includes the full reverse push, for ranges it includes both ids. -/
structure RowWork (nodes : List ir.program.Node) (vals : List eval.request.ReqVal)
    (heap : eval.heap.Heap) (rv : ReqVal) : Prop where
  stack : GraphRoom (rv.cost / 4) idBytes
  output : GraphRoom rv.cost idBytes
  states : ∀ q, RkInv nodes vals heap rv q →
    q.2.1.val.length + 4 * q.2.2.val.length ≤ rv.cost ∧ q.1 = heap ∧
    ∀ rest x, q.2.2.val = rest ++ [x] → ∃ y, ReqValRep vals heap x.val y ∧
      (∀ items, y = .list items → 4 * (rest.length + items.length) ≤ rv.cost) ∧
      (∀ lo hi, y = .range lo hi → 4 * (rest.length + 2) ≤ rv.cost) ∧
      (∀ n fs, y = .amount n fs → FactorWork nodes heap q.2.1 fs rv.cost)

theorem rowWork (cap : rv.cost ≤ 2 ^ 29) : RowWork nodes vals heap rv := by
  refine ⟨graphRoomOf (by unfold graphLimit; omega) (by decide),
    graphRoomOf (by unfold graphLimit; omega) (by decide),?_⟩
  rintro q ⟨st,rel,-,-,eq,bill,-⟩
  have cost := gvr_costs_ge st
  rw [costs_eq] at cost
  have len := rel.length_eq
  refine ⟨by omega,eq,?_⟩
  intro rest x pop
  rw [pop] at rel
  obtain ⟨xs,y,rfl,parts,top⟩ := QueryWorld.forall₂_snoc rel
  have paid := gvr_costs_ge xs
  rw [costs_eq] at paid
  have hl := parts.length_eq
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,
    List.sum_nil] at bill
  refine ⟨y,top,?_,?_,?_⟩
  · rintro items rfl
    have := gvr_costs_ge items
    rw [ReqVal.cost] at bill
    omega
  · rintro lo hi rfl
    have := cost_pos lo
    have := cost_pos hi
    rw [ReqVal.cost] at bill
    omega
  · rintro n fs rfl
    have := fln_le_cost n fs
    exact factorWork (by omega)

/-- Every supplied value, even if the shape test would skip it. The
index into keys is an occurrence, not a member of the distinct pool. -/
def RowVisit (nodes : List ir.program.Node) (W : eval.query.world.World) (c : Ctx)
    (v : Consultation) : Prop :=
  ∀ id, v.x.supplied = some id → ∃ rv keys,
    v.givenAt.supplied = some rv ∧ rv.cost ≤ 2 ^ 29 ∧
    row_keys W.ctx v.heap id = ok (keys,v.heap) ∧ keys.val.length ≤ rv.cost ∧
    GraphRoom keys.val.length idBytes ∧ RowWork nodes W.ctx.request.values.val v.heap rv ∧
    (∀ f, rv.Names f → ∃ x, ReqFactorRep v.heap x f ∧ PathCopy v.heap x.path f.1) ∧
    ∀ (i : Nat) (key : Usize), keys.val[i]? = some key → ∃ k rows,
      PathRep v.heap key.val k ∧ rv.RowKey k ∧ PathCopy v.heap key k ∧
      eval.query.astep.key_rows v.heap key = ok rows ∧ rows.val = Key.rows k ∧
      (∀ D m, c.prog.definitions[v.givenAt.definition]? = some D →
        D.member v.givenAt.label = some m → Shape c v.givenAt.definition v.givenAt.label m.ty rv →
        rows.val ≤ W.rows_limit.val →
          k.length ≤ 2 ^ 19 ∧ ∃ flag, key_of_fallback W.ctx v.heap key = ok (flag,v.heap))

theorem rowVisit {v : Consultation} (word : Usize.max = 2 ^ 64 - 1)
    (env : CEnv nodes W w L v.heap ps) (limits : ConsultLimits w.ctx L a)
    (bytes : HeapBytes v.heap) (mem : v.givenAt ∈ a.givens)
    (sup : SuppliedRep W.ctx.request.values.val v.heap v.x.supplied v.givenAt.supplied)
    (source : ∀ x, v.givenAt.supplied = some x → ∃ k, w.ctx.req k = some x) :
    RowVisit nodes W w.ctx v := by
  intro id eq
  rw [eq] at sup
  cases h : v.givenAt.supplied with
  | none => rw [h] at sup; exact sup.elim
  | some value =>
    rw [h] at sup
    obtain ⟨p,req⟩ := source value h
    have cap := env.rep.2.2.2.2.2.2.2.2 p value req
    obtain ⟨⟨keys,last⟩,run,-,-,same,size,sound,-⟩ := spec_imp_exists
      (row_keys_spec W.ctx env.hw env.wh.wfReq sup (by omega)
        (by have := cells_le_of_bytes bytes; omega))
    dsimp only at same size sound
    subst last
    refine ⟨value,keys,rfl,cap,run,size,graphRoomOf (by unfold graphLimit; omega) (by decide),
      rowWork cap,?_,?_⟩
    · intro f named
      obtain ⟨x,hx⟩ := namedFactor sup named
      exact ⟨x,hx,pathCopy env.hw bytes hx.1⟩
    intro i key found
    obtain ⟨k,path,row⟩ := sound key (List.mem_of_getElem? found)
    obtain ⟨rows,call,count⟩ := spec_imp_exists (key_rows_spec v.heap env.hw key k path)
    refine ⟨k,rows,path,row,pathCopy env.hw bytes path,call,count,?_⟩
    intro D m hd hm shape depth
    rw [count,env.rows] at depth
    have held := zeroToOne_of_no_zero (no_zero_rowKey shape row)
    obtain ⟨⟨flag,last⟩,test,eq,-⟩ := spec_imp_exists (key_of_fallback_hit env.wc.agree
      v.heap env.hw key path ⟨key.val,by rwa [held]⟩)
    dsimp only at eq
    subst last
    have eligible := rowKey_reqPath row (c := w.ctx) ⟨p,value,req,.refl⟩
    exact ⟨limits.emitted k (Finset.mem_filter.mpr
      ⟨mem_rowPool env.rep.2.2 eligible (by have := (rowKey_len row).2; omega),
        v.givenAt,mem,D,m,value,hd,hm,h,shape,row,depth⟩),flag,test⟩

end Lemma.Machine
