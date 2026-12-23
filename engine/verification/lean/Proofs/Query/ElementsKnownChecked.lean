module
public import Proofs.Query.LateElementsChecked
public import Proofs.Query.RetryBuffers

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

def scanKnown (run : RunBuffer M) (W : eval.query.world.World)
    (h : heap.Heap) (s : IdSet) (state : M) (miss : alloc.vec.Vec outcome.Place) (i : Usize) :=
  eval.query.world.World.elements_known_loop run W.ctx.program W.ctx.annotations W.ctx.tables
    W.ctx.request W.kind W.table W.finished W.waiting W.prev W.changed W.later W.made W.asked
    W.wanted W.runs W.gives W.stack W.paths W.named W.met W.ways W.walk_index W.walks W.globals
    W.global_sets h s state miss i

set_option maxHeartbeats 2400000 in
/-- Each unfinished element contributes at most one place. Only the tail is
copied into the world's pending requests, after all place insertions. -/
theorem RecordHost.elements_known_loop (b : RecordHost host m live word entry place flag record row)
    (fresh : FreshHost outcome.Place host m live place)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E index π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    {C : Caps} {ctx : context.Ctx} (hw : Held C ctx W h)
    {s : IdSet} {D : Thunk → Prop} (hs : ThunksOf nodes h s D)
    {miss : alloc.vec.Vec outcome.Place} {i : Usize}
    (space : held W h + (s.items.val.length - i.val) ≤ bound)
    (length : s.items.val.length ≤ bound)
    (count : miss.val.length ≤ i.val) (pos : i.val ≤ s.items.val.length) :
    scanKnown (RunBuffer.Blanket host) W h s state miss i ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,t,_) ← scanKnown Lemma_irEvalQueryWorldRunBuffer W h s () miss i
          ok (out,t)) r ⦄ := by
  unfold scanKnown eval.query.world.World.elements_known_loop
  conv in (loop _ (_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,(),_,_)) =>
    rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [eval.query.world.World.elements_known_loop.body]
  by_cases lt : i < alloc.vec.Vec.len s.items
  case neg =>
    simp only [lt,↓reduceIte]
    cases hm : miss.val with
    | nil =>
      have he : alloc.vec.Vec.is_empty miss = ok true := by simp [alloc.vec.Vec.is_empty,hm]
      simp only [he,bind_ok,↓reduceIte,uncurry,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
        (by simpa using paid) rfl
    | cons q tail =>
      have he : alloc.vec.Vec.is_empty miss = ok false := by simp [alloc.vec.Vec.is_empty,hm]
      obtain ⟨sl,hsl,dst,copy,contents⟩ := rest_ok hm
      have slen : sl.val.length ≤ bound := by
        have eq := (spec_imp_exists (alloc.slice.Slice.to_vec_spec
          outcome.Place.Insts.CoreCloneClone sl (fun x _ => rfl)))
        obtain ⟨dst',copy',same⟩ := eq
        rw [copy] at copy'
        cases ok_injective copy'
        have e := congrArg Slice.val same
        change sl.val = dst.val at e
        rw [e,contents]
        rw [hm,List.length_cons] at count
        omega
      obtain ⟨xs,ax,next,result⟩ := checked_snapshot fresh b.width here paid sl
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ slen) layout.places)
      simp only [he,hsl,bind_ok,Bool.false_eq_true,↓reduceIte,
        Lemma_irEvalQueryWorldRunBuffer.snapshot]
      rcases result with ⟨v,run,active,pass,direct⟩ | ⟨reason,run,stop⟩
      · simp only [run,direct,uncurry,bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
          vec_index_ok (v := miss) (u := 0#usize) (x := q) (by simp [hm]),spec_ok]
        exact .granted ax active pass rfl
      · simp only [run,uncurry,bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
          from_halt,spec_ok]
        exact .stopped paid ax stop rfl
  have inside : i.val < s.items.val.length := lt
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  obtain ⟨i1,inc,atNext⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
  have succ : i1.val = i.val + 1 := by simpa using atNext
  obtain ⟨τ,thunk⟩ : ∃ t, ThunkRep nodes h s.items.val[i.val].val t := by
    obtain ⟨xs,hxs,hxt,-⟩ := hs
    apply hxt
    rw [← hxs.1]
    exact List.mem_map.mpr ⟨_,List.getElem_mem inside,rfl⟩
  obtain ⟨o,call,ready,pending⟩ := spec_imp_exists (pending_place_spec thunk)
  simp only [lt,↓reduceIte,vec_index_ok (List.getElem?_eq_getElem inside),bind_ok,call,inc]
  cases τ with
  | ready v =>
    simp only [ready v rfl,bind_ok]
    exact b.elements_known_loop fresh here paid A layout hw hs (miss := miss) (i := i1)
      (by omega) length (by omega) (by omega)
  | pending e Ψ =>
    obtain ⟨p,rfl,hp⟩ := pending e Ψ rfl
    simp only [Std.bind_assoc,uncurry]
    refine spec_bind (b.checked_rule_id here paid A.known.core hp few layout) ?_
    rintro ⟨result,t,u⟩ ⟨ys,ay,answer⟩
    dsimp only at answer ⊢
    rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
      exact .stopped paid ay stop rfl
    have cap := (eval_query_world_World_rule_id hw p).out same
    have cost := cap.2.size
    have ruled := WorldEnsure.rule_id_spec A hp
    rw [same,spec_ok] at ruled
    simp only [try_rule_eq,same,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases result with
    | Err reason =>
      simp only [from_halt,bind_ok,uncurry,spec_ok]
      exact .granted ay active pass rfl
    | Ok j =>
      obtain ⟨ps2,n,move,known,hj⟩ := ruled
      have valid : j.val < t.finished.val.length := by
        rw [known.core.finishedLen]; exact (List.getElem?_eq_some_iff.mp hj).1
      refine WorldEnded.after_writes ay paid ?_
      simp only [vec_index_ok (List.getElem?_eq_getElem valid),bind_ok]
      cases done : t.finished.val[j.val] with
      | true =>
        simp only [↓reduceIte,bind_ok]
        exact b.elements_known_loop fresh active pass (A.next move known) layout cap.2.caps hs
          (miss := miss) (i := i1) (by omega) length (by omega) (by omega)
      | false =>
        obtain ⟨zs,az,s1,stored⟩ := SlotsAt.write_bounded b.places b.width active pass (v := miss)
          p (by omega) layout.room layout.places
        rcases stored with ⟨dst,write,ordinary,alive,through⟩ | ⟨reason,write,stop⟩
        · obtain ⟨v,push,eq⟩ := spec_imp_exists
            (alloc.vec.Vec.push_spec miss p (by have := layout.room; omega))
          rw [ordinary] at push
          cases ok_injective push
          have len : dst.val.length ≤ i1.val := by rw [eq,List.length_append]; simp; omega
          simp only [Bool.false_eq_true,↓reduceIte,
            Lemma_irPlanTypingSlot.store,write,ordinary,lists.allocated,
            uncurry,bind_ok]
          refine WorldEnded.after_writes az pass ?_
          exact b.elements_known_loop fresh alive through (A.next move known) layout cap.2.caps hs
            (miss := dst) (i := i1) (by omega) length len (by omega)
        · simp only [Bool.false_eq_true,↓reduceIte,
            write,lists.allocated,
            from_halt,uncurry,bind_ok,spec_ok]
          exact .stopped pass az stop rfl
termination_by s.items.val.length - i.val

end Lemma.Ir.Execution
