module
public import Proofs.Query.MustRulesChecked
public import Proofs.Query.MustStepChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable MustLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.MustRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Musts} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists WorldEnsure


variable {wanted : alloc.vec.Vec eval.outcome.Place}


open Classical
variable {z : Sizes}

variable {origin : SolveStart} {collect : Bool} {S0 : Place → Set Key}


variable {π₀ : Place} {stack : alloc.vec.Vec Usize}

abbrev RawRound (M : Type) := core.result.Result Unit storage.Stop × Musts × eval.query.world.World ×
  eval.heap.Heap × M

abbrev MustRoundEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (RawRound Unit)) (r : RawRound M) :=
  WorldEnded m live prior id
    (do let (a,t,w,g,_) ← direct; ok (a,t,w,g))
    (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2)

/-- A round may use the accepting or the widening accounting. The budget
    invariant must be preserved by each successful direct step. -/
structure RoundCalls (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat)
    (z : Sizes) (collect : Bool)
    (safe : Musts → eval.query.world.World → eval.heap.Heap → List Place → List Place →
      alloc.vec.Vec Usize → Prop) : Prop where
  step : ∀ {N : Place → Prop} {S0 S : Place → Set Key} {π₀ : Place}
      {origin : SolveStart} {ms : Musts} {W : eval.query.world.World} {heap : eval.heap.Heap}
      {ps st act : List Place} {stack : alloc.vec.Vec Usize},
    MustLoop.RInv origin collect (more (some z) N) nodes c dp π₀ S0 S ms W heap ps stack st act →
    st ≠ [] → safe ms W heap ps st stack →
    StepCalls host m live bound nodes c dp (z.add N) W heap ps stack collect ∧
    ∀ {N' : Place → Prop} {S' : Place → Set Key} {t : Musts} {w : eval.query.world.World}
      {g : eval.heap.Heap} {ps' st' act' : List Place} {dst : alloc.vec.Vec Usize} {u : Unit},
      try_must_step Lemma_irEvalQueryMachineMustBuffer ms W heap stack () = ok (.Ok u,t,w,g,dst,()) →
      MustLoop.RInv origin collect (more (more (some z) N) N') nodes c dp π₀ S0 S' t w g ps' dst st' act' →
      (prog ms < prog t ∨ (prog ms ≤ prog t ∧ rk t ps' st' < rk ms ps st)) →
      charged ms ps st + activeCost ms ps st ≤ charged t ps' st' →
      safe t w g ps' st' dst

variable {safe : Musts → eval.query.world.World → eval.heap.Heap → List Place → List Place →
  alloc.vec.Vec Usize → Prop}

set_option maxHeartbeats 1700000 in
theorem MustHost.round_loop (b : MustHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hZ : SzEnv (some z) nodes c dp)
    (parts : Lemma.Size.NodesWithin nodes c.prog Lemma.Size.needLen bound)
    (calls : RoundCalls host m live bound nodes c dp z collect safe)
    {N : Place → Prop} {S : Place → Set Key} {ms : Musts} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps st act : List Place} {stack : alloc.vec.Vec Usize}
    {state : M} {prior : List Event}
    (I : MustLoop.RInv origin collect (more (some z) N) nodes c dp π₀ S0 S ms W heap ps stack st act)
    (space : safe ms W heap ps st stack)
    (active : live state prior) (pass : Passed m prior) :
    try_must_round_loop (MustBuffer.Blanket host) ms W heap state stack ⦃ MustRoundEnded m live prior
      (try_must_round_loop Lemma_irEvalQueryMachineMustBuffer ms W heap () stack) ⦄ := by
  unfold MustRoundEnded try_must_round_loop
  conv in (loop _ (ms,W,heap,(),stack)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [try_must_round_loop.body,
    show alloc.vec.Vec.is_empty stack = ok (decide (stack.length = 0)) from rfl,bind_ok]
  have len := I.ids.length_eq
  rw [List.length_reverse] at len
  by_cases ne : st = []
  · have hb : decide (stack.length = 0) = true := by simp [alloc.vec.Vec.length,len,ne]
    simp only [hb,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  have hb : decide (stack.length = 0) = false := by simp [alloc.vec.Vec.length,len,ne]
  simp only [hb,Bool.false_eq_true,↓reduceIte,Std.bind_assoc]
  obtain ⟨step,next⟩ := calls.step I ne space
  refine spec_bind (b.step_run runtime items fresh hrep hδ (hZ.more N) I ne step parts active pass) ?_
  rintro ⟨r,t,w,g,v,s⟩ ⟨xs,ax,ans⟩
  dsimp only at ans ⊢
  rcases ans with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped pass ax stop rfl
  obtain ⟨⟨r',t',w',g',v',⟨⟩⟩,direct,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  simp only [uncurry,Result.ok.injEq,Prod.mk.injEq] at endCall
  obtain ⟨er,et,ew,eg,ev⟩ := endCall
  subst r' t' w' g' v'
  simp only [direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r
  case Err h =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted ax here paid rfl
  case Ok u =>
  obtain ⟨N',S',ps',st',act',I',-,progress,cost⟩ :=
    (post_spec (must_step_work_spec hrep hδ (hZ.more N) I ne)).out direct
  dsimp only at I' progress cost
  have safe' := next direct I' progress cost
  rw [more_more] at I'
  simp only [bind_ok]
  refine WorldEnded.after_writes ax pass ?_
  exact b.round_loop runtime items fresh hrep hδ hZ parts calls I' safe' here paid
termination_by (3 * (heapRoom + 1) - prog ms,rk ms ps st)
decreasing_by
  have le := prog_le I'.rnd.st.musts I'.rnd.st.world.room
  dsimp only at le progress ⊢
  rcases progress with h | ⟨h1,h2⟩
  · exact Prod.Lex.left _ _ (by omega)
  · rcases h1.lt_or_eq with h | h
    · exact Prod.Lex.left _ _ (by omega)
    · rw [h]; exact Prod.Lex.right _ h2

theorem MustHost.round_run (b : MustHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hZ : SzEnv (some z) nodes c dp)
    (parts : Lemma.Size.NodesWithin nodes c.prog Lemma.Size.needLen bound)
    (calls : RoundCalls host m live bound nodes c dp z collect safe)
    (I : Rnd origin collect (some z) nodes c dp S0 S ms W heap ps)
    (hw : ∀ σ, ¬ Wait ms ps σ) (hf : ∀ σ, ¬ Fin ms ps σ)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) (hSm : ∀ σ, S σ ≠ Set.univ → z.G σ)
    (positive : 0 < bound) (start : ∀ stack : alloc.vec.Vec Usize, stack.val = [id0] → safe ms W heap ps [π₀] stack)
    (active : live state prior) (pass : Passed m prior) :
    try_must_round (MustBuffer.Blanket host) ms W heap id0 state ⦃ MustRoundEnded m live prior
      (try_must_round Lemma_irEvalQueryMachineMustBuffer ms W heap id0 ()) ⦄ := by
  have bytes := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ bound)
    (b.records.merge.wordSize.trans (by decide : 8 ≤ 96))) b.layout.cells
  obtain ⟨xs,ax,s,ans⟩ := SlotsAt.write_bounded b.records.merge.ids b.records.width active pass
    (v := alloc.vec.Vec.new _) id0 (by simpa) b.layout.room bytes
  unfold try_must_round MustRoundEnded
  rcases ans with ⟨stack,write,push,here,paid⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped pass ax stop rfl
  simp only [write,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  have hstack : stack.val = [id0] := by
    simpa using (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push _ _).out push
  refine WorldEnded.after_writes ax pass ?_
  refine b.round_loop runtime items fresh hrep hδ hZ parts calls (N := fun _ => False)
    (S := S) (S0 := S0) (origin := origin) (π₀ := π₀) (st := [π₀]) (act := []) (ps := ps)
    ?_ (start stack hstack) here paid
  rw [more_none]
  exact ⟨I, by unfold Ids; rw [hstack]; exact .cons hi .nil, fun σ h => by
    rw [List.mem_singleton.mp h]; exact ⟨hg, hs, fun _ h => by cases h; exact hm⟩, .skip .nil (by simp) (by simp),
    fun σ => ⟨fun h => absurd h (hw σ), by simp⟩, by simp, Or.inl (by simp), fun σ h => h.elim
      (fun h => h.elim (fun h => absurd h (hf σ)) fun h => absurd h (hw σ))
      fun h => by intro _ h'; cases h'; exact hSm σ h⟩

end Lemma.Ir.Execution
