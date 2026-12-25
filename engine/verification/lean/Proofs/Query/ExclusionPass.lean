module
public import Proofs.Query.ExclusionSpace

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness PatternWitness.Work PlanRoom

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {parent : Usize} {bound : Nat}
  {users : Rows} {v : Votes} {row : outcome.Entry}
  {put : plan.typing.Slot M Usize} {frame : cells.FrameBuffer M}
  {cut : Cut} {facts : Facts} {has : Place → Bool} {Φ : Frame}
  [DecidableEq Place]

structure ExclusionFlags (es : List Entry) (cut : Cut) (facts : Facts) (g : Place)
    (has : Place → Bool) : Prop where
  free : FlagsFor (es.map Entry.place) cut.free.val (fun q => !has q)
  aligned : FlagsFor (es.map Entry.place) cut.same.val (facts.aligned g)
  blocked : ∀ {i : Usize} {y}, (es.map Entry.place)[i.val]? = some y →
    ∃ n, cut.blocked.val[i.val]? = some n ∧ (n = 0#usize ↔ facts.blocked g cut.value y = true)

set_option maxHeartbeats 650000 in
theorem VoteWrites.exclude_loop_rows {i : Usize} {v : Votes} {prior : List Event} {state : M}
    {outBuf : plan.premises.TableBuffer M Usize} {target : Place → Prop}
    (ops : VoteWrites put frame m live bound)
    (input : QueryInputs ctx h c memo es root π)
    (flags : ExclusionFlags es cut facts g has)
    (small : ∀ (j : Usize) (y : Place), (es.map Entry.place)[j.val]? = some y →
      early facts g cut.value has y = false → ∀ q,
      (indexAt (gate c.prog (early facts g cut.value has) (facts.aligned g) cut.value)
        (es.map Entry.place) j.val q).length + allowance y ≤ bound)
    (endPass : ∀ {dst : Votes} {s : M} {history : List Event},
      Prefix (es.map Entry.place) (exclusionGate facts c.prog g cut.value has)
        (es.map Entry.place).length dst → live s history → Passed m history →
      Votes.finish outBuf dst s ⦃ r => Returned m live history h es target (r.1,h,r.2) ⦄)
    (index : i.val ≤ es.length)
    (built : Prefix (es.map Entry.place) (exclusionGate facts c.prog g cut.value has) i.val v)
    (active : live state prior) (paid : Passed m prior) :
    exclude_loop frame outBuf put ctx.program ctx.annotations ctx.tables ctx.request h
      memo.entries memo.slots cut.free cut.blocked cut.same cut.value state v i ⦃ r =>
        Returned m live prior h es target r ⦄ := by
  have count : memo.entries.val.length = es.length := input.memo.1.length_eq
  have entries := memo.entries.property
  have size := alloc.vec.Vec.len_val memo.entries
  simp only [alloc.vec.Vec.length] at size
  unfold exclude_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < memo.entries.len
  case neg =>
    have eq : i.val = (es.map Entry.place).length := by rw [List.length_map]; scalar_tac
    rw [eq] at built
    obtain ⟨⟨r,s⟩,call,post⟩ := spec_imp_exists (endPass built active paid)
    simp only [exclude_loop.body,lt,↓reduceIte,call,uncurry,bind_ok,spec_ok]
    exact post
  have inside : i.val < es.length := by scalar_tac
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  obtain ⟨e,get⟩ : ∃ e, es[i.val]? = some e := ⟨_,List.getElem?_eq_getElem inside⟩
  have key : (es.map Entry.place)[i.val]? = some e.place := by simp [get]
  obtain ⟨n,look,zero⟩ := flags.blocked key
  simp only [exclude_loop.body,lt,↓reduceIte,slice_index_ok (flags.free _ _ key),bind_ok]
  by_cases seed : early facts g cut.value has e.place = true
  · have cap : i.val < v.left.val.length := by rw [built.size,List.length_map]; exact inside
    have cont : Prefix (es.map Entry.place) (exclusionGate facts c.prog g cut.value has)
        (i.val+1) {v with left := v.left.set i 0#usize} := by
      unfold early at seed
      refine built.advance key ?_ (.inr ⟨0#usize,rfl,?_⟩)
      · simp only [Facts.requires,seed,↓reduceIte]
        exact built.rows
      · simp only [exclusionGate,Facts.requires,seed,↓reduceIte]; rfl
    rw [← succ] at cont
    have tail := ops.exclude_loop_rows input flags small endPass (by omega) cont active paid
    cases free : (!has e.place)
    · have yes : n = 0#usize := zero.mpr (by simpa [early,free] using seed)
      simp only [Bool.false_eq_true,↓reduceIte,slice_index_ok look,yes,
        vec_index_mut_ok (List.getElem?_eq_getElem cap),uncurry,add,bind_ok]
      exact tail
    · simp only [↓reduceIte,vec_index_mut_ok (List.getElem?_eq_getElem cap),uncurry,add,bind_ok]
      exact tail
  have off := Bool.eq_false_iff.mpr seed
  have few := fun q => (Nat.add_le_add_right
    (exclusion_index c.prog facts g cut.value has input.total.1.1 i.val q) _).trans (small i _ key off q)
  obtain ⟨⟨r,dst,h1,s⟩,call,eq,⟨writes,fit,status⟩,post⟩ := spec_imp_exists
    (ops.exclude_at (cut := cut) input get off flags.free flags.aligned built.rows built.size few active paid)
  dsimp only at eq post status
  subst h1
  have no := Bool.or_eq_false_iff.mp off
  have nonzero : n ≠ 0#usize := fun eq => by have yes := zero.mp eq; simp [no.2] at yes
  simp only [no.1,Bool.false_eq_true,↓reduceIte,slice_index_ok look,nonzero,call,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases status with ⟨here,pass,sameResult⟩ | ⟨reason,bad,stop,denied,_⟩
  · simp only [ok.injEq,Prod.mk.injEq] at sameResult
    have success := sameResult.1.symm
    have cont := built.advance key (post success).1 (post success).2
    rw [← succ] at cont
    simp only [success,bind_ok,add]
    refine Returned.prepend fit ?_
    exact ops.exclude_loop_rows input flags small endPass (by omega) cont here pass
  · subst reason
    simp only [bad,id,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,fit,.inr ⟨rfl,stop⟩⟩
termination_by es.length - i.val
decreasing_by all_goals omega

end Lemma.Ir.Execution.Conditions
