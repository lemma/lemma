module
public import Proofs.Query.GraphNeighbors

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryGraph eval.query.graph HeapSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {stride : Usize} {bound : Nat}

/-- Unreachable ends are skipped without asking the host for space. -/
theorem SlotsAt.graph_ends (slots : SlotsAt Usize host m live stride)
    (width : m.bits = Usize.numBits) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (b : GraphBuilder) (few : b.ends.items.val.length ≤ bound)
    (ahead : Slice Bool) (behind : List Bool) (number : Slice (Option Usize))
    {kept : Nat} (ha : ahead.val.length = b.nodes.val)
    (ends : ∀ x ∈ b.ends.items.val, x.val < b.nodes.val ∧ behind[x.val]? = some true)
    (nums : NumInv ahead.val behind b.nodes.val number.val kept b.nodes.val) :
    ∀ k : Nat, ∀ (out : alloc.vec.Vec Usize) (i : Usize),
      i.val + k = b.ends.items.val.length → out.val.length ≤ i.val →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      GraphBuilder.try_kept_ends_loop (plan.typing.Slot.Blanket _ host) b ahead number state out i ⦃ r =>
        WorldEnded m live prior id
          (GraphBuilder.try_kept_ends_loop (Lemma_irPlanTypingSlot _) b ahead number () out i)
          (r.1,(),r.2) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro out i len lo state prior here paid
    have done : ¬ i < alloc.vec.Vec.len b.ends.items := by
      intro lt
      have := vec_len_lt _ _ lt
      omega
    unfold GraphBuilder.try_kept_ends_loop
    conv in (loop _ ((),out,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [GraphBuilder.try_kept_ends_loop.body,done,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ k ih =>
    intro out i len lo state prior here paid
    have lt : i < alloc.vec.Vec.len b.ends.items := by
      have := alloc.vec.Vec.len_val b.ends.items
      simp only [alloc.vec.Vec.length] at this
      scalar_tac
    obtain ⟨x,get⟩ : ∃ t, b.ends.items.val[i.val]? = some t :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hx,back⟩ := ends _ (List.mem_of_getElem? get)
    obtain ⟨yes,mark⟩ : ∃ y, ahead.val[x.val]? = some y :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨j,step,hj⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
    have jv : j.val = i.val + 1 := by simpa using hj
    unfold GraphBuilder.try_kept_ends_loop
    conv in (loop _ ((),out,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [GraphBuilder.try_kept_ends_loop.body,lt,↓reduceIte,vec_index_ok get,
      slice_index_ok mark,bind_ok]
    cases yes
    · simp only [Bool.false_eq_true,↓reduceIte,step,bind_ok]
      exact ih out j (by omega) (by omega) here paid
    obtain ⟨x',ren⟩ := nums.2.2.1 _ hx (Or.inr ⟨mark,back⟩)
    simp only [↓reduceIte,slice_index_ok ren,kept_number,bind_ok]
    obtain ⟨xs,a,next,⟨dst,save,push,h1,p1⟩ | ⟨reason,save,stop⟩⟩ :=
      slots.write_bounded width here paid (v := out) x' (by omega) room bytes
    case inr =>
      simp only [save,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    simp only [save,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      Lemma_irPlanTypingSlot.store,push,step]
    obtain ⟨v,e,w⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out x' (by omega))
    rw [push,ok.injEq] at e
    subst v
    refine WorldEnded.after_writes a paid ?_
    exact ih dst j (by omega) (by rw [w]; simp; omega) h1 p1

/-- Only edges whose two endpoints survive pruning enter the output vector. -/
theorem SlotsAt.graph_edges (slots : SlotsAt (Usize × eval.query.graph.SegPat × Usize) host m live stride)
    (width : m.bits = Usize.numBits) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (b : GraphBuilder) (few : b.edges.val.length ≤ bound)
    (ahead : Slice Bool) (behind : Slice Bool) (number : Slice (Option Usize))
    {kept : Nat} (ha : ahead.val.length = b.nodes.val)
    (hb : behind.val.length = b.nodes.val) (tables : GraphTables b)
    (nums : NumInv ahead.val behind.val b.nodes.val number.val kept b.nodes.val) :
    ∀ k : Nat, ∀ (out : alloc.vec.Vec (Usize × eval.query.graph.SegPat × Usize)) (i : Usize),
      i.val + k = b.edges.val.length → out.val.length ≤ i.val →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      GraphBuilder.try_kept_edges_loop (plan.typing.Slot.Blanket _ host) b ahead behind number state out i ⦃ r =>
        WorldEnded m live prior id
          (GraphBuilder.try_kept_edges_loop (Lemma_irPlanTypingSlot _) b ahead behind number () out i)
          (r.1,(),r.2) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro out i len lo state prior here paid
    have done : ¬ i < alloc.vec.Vec.len b.edges := by
      intro lt
      have := vec_len_lt _ _ lt
      omega
    unfold GraphBuilder.try_kept_edges_loop
    conv in (loop _ ((),out,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [GraphBuilder.try_kept_edges_loop.body,done,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ k ih =>
    intro out i len lo state prior here paid
    have lt : i < alloc.vec.Vec.len b.edges := by
      have := alloc.vec.Vec.len_val b.edges
      simp only [alloc.vec.Vec.length] at this
      scalar_tac
    obtain ⟨⟨x,p,y⟩,get⟩ : ∃ t, b.edges.val[i.val]? = some t :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hx,hp,hy⟩ := tables.edges_lt _ (List.mem_of_getElem? get)
    dsimp only at hx hp hy
    obtain ⟨ax,a⟩ : ∃ t, ahead.val[x.val]? = some t :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨bx,bxget⟩ : ∃ t, behind.val[x.val]? = some t :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨ay,c⟩ : ∃ t, ahead.val[y.val]? = some t :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨byy,d⟩ : ∃ t, behind.val[y.val]? = some t :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨j,step,hj⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
    have jv : j.val = i.val + 1 := by simpa using hj
    unfold GraphBuilder.try_kept_edges_loop
    conv in (loop _ ((),out,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [uncurry,GraphBuilder.try_kept_edges_loop.body,lt,↓reduceIte,vec_index_ok get,
      slice_index_ok a,slice_index_ok bxget,slice_index_ok c,slice_index_ok d,bind_ok]
    cases ax
    · simp only [Bool.false_eq_true,↓reduceIte,step,bind_ok]
      exact ih out j (by omega) (by omega) here paid
    simp only [↓reduceIte]
    cases bx
    · simp only [Bool.false_eq_true,↓reduceIte,step,bind_ok]
      exact ih out j (by omega) (by omega) here paid
    simp only [↓reduceIte]
    cases ay
    · simp only [Bool.false_eq_true,↓reduceIte,step,bind_ok]
      exact ih out j (by omega) (by omega) here paid
    simp only [↓reduceIte]
    cases byy
    · simp only [Bool.false_eq_true,↓reduceIte,step,bind_ok]
      exact ih out j (by omega) (by omega) here paid
    simp only [↓reduceIte]
    obtain ⟨x',ren⟩ := nums.2.2.1 _ hx (Or.inr ⟨a,bxget⟩)
    obtain ⟨y',renY⟩ := nums.2.2.1 _ hy (Or.inr ⟨c,d⟩)
    obtain ⟨pat,patget⟩ : ∃ pat, b.pats.val[p.val]? = some pat :=
      ⟨_,List.getElem?_eq_getElem hp⟩
    simp only [slice_index_ok ren,slice_index_ok renY,kept_number,vec_index_ok patget,bind_ok]
    obtain ⟨xs,a,next,⟨dst,save,push,h1,p1⟩ | ⟨reason,save,stop⟩⟩ :=
      slots.write_bounded width here paid (v := out) (x',pat,y') (by omega) room bytes
    case inr =>
      simp only [save,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    simp only [save,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      Lemma_irPlanTypingSlot.store,push,step]
    obtain ⟨v,e,w⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out (x',pat,y') (by omega))
    rw [push,ok.injEq] at e
    subst v
    refine WorldEnded.after_writes a paid ?_
    exact ih dst j (by omega) (by rw [w]; simp; omega) h1 p1

end Lemma.Ir.Execution
