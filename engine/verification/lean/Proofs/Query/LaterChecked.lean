module
public import Proofs.Query.RoundStartChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world eval.query.ways
open WorldStorage WorldId WorldEnsure NeedStackSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row stride rep : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {C : Place → Prop}
    {W : eval.query.world.World} {h : heap.Heap} {ps : List Place} {i : Usize}
    {τ : Place} {state : M} {prior : List Event}

/-- The list of late places can grow during its own traversal. Each new
    position is interpreted in the world returned by the preceding call. -/
inductive LaterPrefix (W : eval.query.world.World) (h : heap.Heap) :
    eval.query.world.World → heap.Heap → Nat → Prop where
  | start : LaterPrefix W h W h 0
  | visit {t g k key u j} : LaterPrefix W h t g k →
      t.later.items.val[k]? = some key →
      t.round_place Lemma_irEvalQueryWorldRoundBuffer g key () = ok (.Ok (),u,j,()) →
      LaterPrefix W h u j (k + 1)

def LaterWork (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (W : eval.query.world.World) (h : heap.Heap) : Prop :=
  ∀ t g k, LaterPrefix W h t g k → ∀ key, t.later.items.val[k]? = some key →
    t.finished.val[key.val]? = some false →
      key.val < bound ∧ RoundWork host m live bound t g key

theorem later_checked (b : Lemma.Size.RetryHost host m live word entry place flag record row rep)
    (links : SlotsAt (Option Link) host m live stride)
    (layout : RecordLayout m place flag record row bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (stage : Stage c w) (fits : c.Fits) (precision : c.δ = δRust) (again : Again w)
    (work : LaterWork host m live bound W h)
    {t : eval.query.world.World} {g : heap.Heap} {k : Usize} {ps : List Place} {state : M} {prior : List Event}
    (seen : LaterPrefix W h t g k.val)
    (R : RoundRep nodes c w C t g ps []) (asked : Asked nodes t g ps [] [])
    (wf : WfHeap nodes g) (here : live state prior) (paid : Passed m prior) :
    t.round_places_loop (RoundBuffer.Blanket host) g state k ⦃ r =>
      RoundEnded m live prior (t.round_places_loop Lemma_irEvalQueryWorldRoundBuffer g () k) r ⦄ := by
  unfold RoundEnded eval.query.world.World.round_places_loop
  conv in (loop _ (t,g,(),k)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  unfold eval.query.world.World.round_places_loop.body
  by_cases lt : k < alloc.vec.Vec.len t.later.items
  swap
  · simp only [lt,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  have valid : k.val < t.later.items.val.length := lt
  obtain ⟨key,get⟩ : ∃ key, t.later.items.val[k.val]? = some key := ⟨_,List.getElem?_eq_getElem valid⟩
  obtain ⟨xs,ids,keys⟩ := R.core.later
  obtain ⟨π,atKey,good⟩ := keys key.val (by
    rw [← ids.1]
    exact List.mem_map.mpr ⟨key,List.mem_of_getElem? get,rfl⟩)
  have ix : key.val < t.finished.val.length := by
    rw [R.core.finishedLen]; exact (List.getElem?_eq_some_iff.mp atKey).1
  have visit : t.round_place (RoundBuffer.Blanket host) g key state ⦃ r =>
      RoundEnded m live prior (t.round_place Lemma_irEvalQueryWorldRoundBuffer g key ()) r ⦄ := by
    unfold RoundEnded eval.query.world.World.round_place
    simp only [vec_index_ok (List.getElem?_eq_getElem ix),bind_ok]
    cases flag : t.finished.val[key.val] with
    | true =>
      simp only [↓reduceIte,bind_ok,uncurry,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
    | false =>
      have off : t.finished.val[key.val]? = some false := by rw [List.getElem?_eq_getElem ix,flag]
      obtain ⟨small,run⟩ := work _ _ _ seen key get off
      simp only [Bool.false_eq_true,↓reduceIte]
      exact round_checked b links layout bytes stage fits precision again R asked wf atKey good off
        small run here paid
  simp only [lt,↓reduceIte,vec_index_ok get,bind_ok,Std.bind_assoc]
  refine spec_bind visit ?_
  rintro ⟨r,u,j,s⟩ ⟨xs',ax,ans⟩
  dsimp only [uncurry] at ans ⊢
  rcases ans with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,bind_ok,spec_ok,id]
    exact .stopped paid ax stop rfl
  have run := restore_three (t.round_place Lemma_irEvalQueryWorldRoundBuffer g key ())
  rw [same,bind_ok] at run
  change t.round_place Lemma_irEvalQueryWorldRoundBuffer g key () = ok (r,u,j,()) at run
  have spec := round_place_spec stage fits precision again R asked wf atKey good
  rw [run,spec_ok] at spec
  simp only [run,bind_ok]
  cases r with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | Ok val =>
    obtain ⟨qs,R1,ask1,move,-⟩ := spec
    dsimp only at R1 ask1 move
    obtain ⟨next,add,inc⟩ := usize_add_ok (x := k) (y := 1#usize) (by scalar_tac)
    have succ : next.val = k.val + 1 := by simpa using inc
    have dec : Usize.max - next.val < Usize.max - k.val := by
      have cap : k.val + 1 ≤ Usize.max := (usize_add_eq_ok.mp add).1
      rw [succ]
      omega
    have hist : LaterPrefix W h u j next.val := by rw [succ]; exact .visit seen get run
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,add]
    refine WorldEnded.after_writes ax paid ?_
    exact later_checked b links layout bytes stage fits precision again work hist R1 ask1 move.wf active pass
termination_by Usize.max - k.val
decreasing_by exact dec

end Lemma.Ir.Execution
