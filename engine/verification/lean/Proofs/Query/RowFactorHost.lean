module
public import Proofs.Query.RowPathHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.table plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}

/-- Every factor continues from the index left by the preceding path.
The size argument counts distinct heap prefixes, even for repeated factors. -/
theorem GraphHost.row_factors (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length ≤ heapRoom) (space : heap.cells.val.length < bound)
    (fs : Slice request.ReqFactor) {Fs : List (Key × Nat × Nat × Int)}
    (hF : List.Forall₂ (ReqFactorRep heap) fs.val Fs) :
    ∀ n : Nat, ∀ (ix : paths.PathIndex) (keys : List (Usize × Usize))
      (v : alloc.vec.Vec Usize) (i : Usize), i.val + n = fs.val.length →
      IxMap ix keys → (∀ q ∈ keys, ∃ k, PathRep heap q.1.val k) → v.val.length ≤ keys.length →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      query.graph.try_factor_row_keys_loop (paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) heap fs ix v state i ⦃ r =>
        WorldEnded m live prior id
          (do let (a,t,w,_) ← query.graph.try_factor_row_keys_loop Lemma_irEvalPathsPathBuffer
                (Lemma_irPlanTypingSlot _) heap fs ix v () i
              ok (a,t,w)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ix keys v i len index held size state prior here paid
    unfold query.graph.try_factor_row_keys_loop
    conv in (loop _ (ix,v,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have stop : ¬ i < fs.len := by simpa using (show ¬ i.val < fs.val.length by omega)
    simp only [uncurry,query.graph.try_factor_row_keys_loop.body,stop,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ n ih =>
    intro ix keys v i len index held size state prior here paid
    unfold query.graph.try_factor_row_keys_loop
    conv in (loop _ (ix,v,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have lt : i.val < fs.val.length := by omega
    have more : i < fs.len := by simpa using lt
    obtain ⟨j,inc,js⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have jv : j.val = i.val + 1 := by simpa using js
    have hlen := hF.length_eq
    have hf : ReqFactorRep heap (fs.val[i.val]) (Fs[i.val]'(by omega)) := (List.forall₂_iff_get.mp hF).2 i.val lt (by omega)
    obtain ⟨rf,get⟩ : ∃ f, fs.val[i.val]? = some f := ⟨_,List.getElem?_eq_getElem lt⟩
    have hrf : ReqFactorRep heap rf (Fs[i.val]'(by omega)) := by
      rw [← (List.getElem?_eq_some_iff.mp get).2]; exact hf
    simp only [query.graph.try_factor_row_keys_loop.body,more,↓reduceIte,
      HeapSpec.slice_index_ok get,bind_ok]
    obtain ⟨⟨r,s,o,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.row_path cache cells hw hroom space index held v size rf.path hrf.1 here paid)
    case inr =>
      change r = .Err reason at eq
      subst r
      rw [run]
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨⟨z,sn,out,⟨⟩⟩,direct,hz,extra,hix,paths,add,ho,hlen',_⟩ :=
      spec_imp_exists (push_row_keys_spec hw index held v size rf.path hrf.1 hroom)
    change z = .Ok () at hz
    subst z
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    rw [run,direct]
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
    refine WorldEnded.after_writes a paid ?_
    dsimp only at ho
    refine ih sn (keys ++ extra) out j (by omega) hix ?_ (by rw [ho]; simp; omega) h1 p1
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact held q hq
    · obtain ⟨k,rep,-⟩ := paths q hq
      exact ⟨k,rep⟩

end Lemma.Ir.Execution
