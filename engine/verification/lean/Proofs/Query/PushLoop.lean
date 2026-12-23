module
public import Proofs.Query.PushChecked
public import Proofs.Query.WorldEnsure
public import Proofs.Query.RetryAccess

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world eval.query.ways
open WorldStorage WorldId WorldEnsure NeedStackSpec plan.occurrences.Direct.Insts
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row stride : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {C : Place → Prop}
    {h : heap.Heap} {τ : Place}

/-- Each push adds at most one place. A later push may move an existing link.
    Both use the host state returned by the preceding push. -/
theorem RecordHost.push_loop (b : RecordHost host m live word entry place flag record row)
    (links : SlotsAt (Option Link) host m live stride)
    (layout : RecordLayout m place flag record row bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    {W : eval.query.world.World} {ps : List Place} {st : List Nat}
    (R : RoundRep nodes c w C W h ps st)
    (low : ∀ (j : Nat) π, W.waiting.val[j]? = some true → ps[j]? = some π →
      ν w c.ann τ ≤ ν w c.ann π)
    (all : alloc.vec.Vec outcome.Place) (k : Usize)
    (small : ps.length + k.val ≤ bound) (valid : k.val ≤ all.val.length)
    (needs : ∀ p ∈ all.val.take k.val, NeedOf nodes c w W h ps τ p)
    (asked : Asked nodes W h ps st (all.val.take k.val)) :
    W.push_needs_loop (RoundBuffer.Blanket host) state all k ⦃ r =>
      WorldEnded m live prior id (do
        let (a,t,_) ← W.push_needs_loop Lemma_irEvalQueryWorldRoundBuffer () all k
        ok (a,t)) r ⦄ := by
  unfold eval.query.world.World.push_needs_loop
  conv in (loop _ (W,(),k)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  conv in (eval.query.world.World.push_needs_loop.body _ all W () k) =>
    unfold eval.query.world.World.push_needs_loop.body
  conv in (eval.query.world.World.push_needs_loop.body _ all W state k) =>
    unfold eval.query.world.World.push_needs_loop.body
  by_cases more : k > 0#usize
  case neg =>
    simp only [more,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have pos : 0 < k.val := by scalar_tac
  obtain ⟨j,sub,diff⟩ := usize_sub_ok (x := k) (y := 1#usize) (by simp; omega)
  have succ : j.val + 1 = k.val := by simp at diff; omega
  have lt : j.val < all.val.length := by omega
  have cut : all.val.take k.val = all.val.take j.val ++ [all.val[j.val]] := by
    rw [← List.take_succ_eq_append_getElem lt, succ]
  rw [cut] at needs asked
  obtain ⟨ρ,hp,hg,less,hf,-⟩ := needs _ (List.mem_append_right _ List.mem_cons_self)
  simp only [more,↓reduceIte,sub,bind_ok,vec_index_ok (List.getElem?_eq_getElem lt),Std.bind_assoc]
  refine spec_bind (b.push_need links here paid R.core hp (by omega) layout bytes R.stack
    (fun i hi wait => (less.trans_le (low i ρ wait hi)).false)) ?_
  rintro ⟨res,t,s⟩ ⟨xs,fit,ans⟩
  dsimp only at ans ⊢
  rcases ans with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_err,spec_ok]
    exact .stopped paid fit stop rfl
  have run := restore_pair (W.push_need Lemma_irEvalQueryWorldRoundBuffer all.val[j.val] ())
  rw [same,bind_ok] at run
  change W.push_need Lemma_irEvalQueryWorldRoundBuffer all.val[j.val] () = ok (res,t,()) at run
  have post := push_need_spec R hp hg hf (fun i π hi hπ => less.trans_le (low i π hi hπ)) asked
  rw [run,spec_ok] at post
  simp only [run,uncurry,bind_ok]
  cases res with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,uncurry,bind_ok,spec_ok]
    exact .granted fit active pass rfl
  | Ok u =>
    obtain ⟨qs,n,i,R1,_,pad,ask,one⟩ := post
    have old := R.core.waitingLen
    have len := pad.len
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    refine WorldEnded.after_writes fit paid ?_
    refine b.push_loop links layout bytes active pass R1 ?_ all j
      (by omega) (by omega) ?_ ask
    · intro a π ha hπ
      rw [pad.waiting] at ha
      obtain ⟨hl,wait⟩ := getElem?_rep_false ha
      exact low _ _ wait (pad.back (by omega) hπ)
    · intro p mem
      obtain ⟨σ,rep,good,lt,missing,within⟩ := needs p (List.mem_append_left _ mem)
      exact ⟨σ,rep,good,lt,fun a ha => pad.unfinished R.core.finishedLen missing ha,within⟩
termination_by k.val
decreasing_by omega

/-- The requesting operand comes first. The remaining operands are copied
    into that same vector before processing them in reverse order. -/
theorem push_needs_checked {rep : Usize} (b : Lemma.Size.RetryHost host m live word entry place flag record row rep)
    (links : SlotsAt (Option Link) host m live stride)
    (layout : RecordLayout m place flag record row bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    {W : eval.query.world.World} {ps : List Place} {st : List Nat}
    (R : RoundRep nodes c w C { W with wanted := alloc.vec.Vec.new outcome.Place } h ps st)
    (low : ∀ (j : Nat) π, W.waiting.val[j]? = some true → ps[j]? = some π →
      ν w c.ann τ ≤ ν w c.ann π)
    (q : outcome.Place) (small : ps.length + W.wanted.val.length + 1 ≤ bound)
    (needs : ∀ p ∈ q :: W.wanted.val, NeedOf nodes c w W h ps τ p)
    (asked : Asked nodes W h ps st (q :: W.wanted.val)) :
    W.push_needs (RoundBuffer.Blanket host) q state ⦃ r =>
      WorldEnded m live prior id (do
        let (a,t,_) ← W.push_needs Lemma_irEvalQueryWorldRoundBuffer q ()
        ok (a,t)) r ⦄ := by
  unfold eval.query.world.World.push_needs
  simp only [RoundBuffer.Blanket,ProjectionBuffer.Blanket,RunBuffer.Blanket,ReadBuffer.Blanket,
    plan.typing.Slot.Blanket,Lemma_irEvalQueryWorldRoundBuffer,Lemma_irEvalQueryWorldProjectionBuffer,
    Lemma_irEvalQueryWorldRunBuffer,Lemma_irEvalQueryWorldReadBuffer,Lemma_irPlanTypingSlot]
  obtain ⟨xs,ax,s,⟨dst,write,push,active,pass⟩ | ⟨reason,write,stop⟩⟩ :=
    SlotsAt.write_bounded b.records.places b.records.width here paid (v := alloc.vec.Vec.new _)
      q (by simp [alloc.vec.Vec.new]; omega) layout.room layout.places
  case inr =>
    rw [write]
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_err,spec_ok]
    exact .stopped paid ax stop rfl
  have one := alloc.vec.Vec.push_spec (alloc.vec.Vec.new outcome.Place) q (by
    simp [alloc.vec.Vec.new]; have := layout.room; omega)
  rw [push,spec_ok] at one
  have count : dst.val.length + (alloc.vec.Vec.deref W.wanted).val.length ≤ bound := by
    rw [one,deref_val]
    simp [alloc.vec.Vec.new]
    omega
  have room := count.trans ((Nat.le_add_right _ _).trans layout.room)
  obtain ⟨cap,space⟩ := b.batch active dst (alloc.vec.Vec.deref W.wanted)
  obtain ⟨ys,ay,t,⟨all,extend,ready,through,copy⟩ | ⟨reason,extend,stop⟩⟩ :=
    checked_extend_places b.records.width active pass dst (alloc.vec.Vec.deref W.wanted) space room
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ count) layout.places)
  case inr =>
    rw [write]
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    rw [extend]
    simp only [uncurry,bind_ok,from_err,spec_ok]
    exact WorldEnded.prepend (.stopped pass ay stop rfl) ax paid
  have items := extend_places_spec dst (alloc.vec.Vec.deref W.wanted) room
  rw [copy,spec_ok,one,deref_val] at items
  rw [write]
  simp only [Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rw [extend]
  simp only [Lemma_irEvalQueryWorldRunBuffer.extend_places,copy,uncurry,bind_ok]
  refine WorldEnded.after_writes ax paid ?_
  refine WorldEnded.after_writes ay pass ?_
  refine b.records.push_loop links layout bytes ready through R low all (alloc.vec.Vec.len all)
    ?_ (by simp) ?_ ?_
  · simp [items,alloc.vec.Vec.new]; omega
  · simpa [items,alloc.vec.Vec.new] using! needs
  · simpa [items,alloc.vec.Vec.new] using! asked

end Lemma.Ir.Execution
