module
public import Proofs.Query.RequiredRulesChecked
public import Proofs.Query.RequiredAdvanceChecked
public import Proofs.Query.RequiredPushChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists WorldEnsure


variable {wanted : alloc.vec.Vec eval.outcome.Place}


open Classical
variable {z : Sizes}

variable {origin : SolveStart} {collect : Bool} {S0 : Place → Set Key}


variable {π₀ : Place} {stack : alloc.vec.Vec Usize}

def StepCalls (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat)
    (z : Sizes) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (stack : alloc.vec.Vec Usize) (collect : Bool) : Prop :=
  ps.length < bound ∧ 2 * heap.cells.val.length + 2 ≤ bound ∧
  ∀ {π : Place} {origin : SolveStart} {S0 S : Place → Set Key} {ms : Requireds} {i : Usize},
    Rnd origin collect (some z) nodes c dp S0 S ms W heap ps →
    heap.cells.val.length ≤ heapRoom → ps[i.val]? = some π →
    Gd c dp π → z.G π → Sorted π.frame →
    (∀ σ, NG c dp π σ → Wait ms ps σ ∨ σ = π → AtRow σ) →
    FormCalls host m live bound nodes c dp z W heap ps π collect ∧
    Post (ms.try_advance Lemma_irEvalQueryMachineRequiredBuffer W heap i (alloc.vec.Vec.new _) ()) fun r =>
      ∀ q, r.1 = .Err (.Need q) →
        r.2.2.1.table.places.val.length + r.2.2.2.2.1.val.length < bound ∧
        stack.val.length + r.2.2.2.2.1.val.length < bound

abbrev RawRequiredStep (M : Type) := core.result.Result Unit storage.Stop × Requireds × eval.query.world.World ×
  eval.heap.Heap × alloc.vec.Vec Usize × M

abbrev RequiredStepEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (RawRequiredStep Unit)) (r : RawRequiredStep M) :=
  WorldEnded m live prior id
    (do let (a,t,w,g,v,_) ← direct; ok (a,t,w,g,v))
    (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1),r.2.2.2.2.2)

set_option maxHeartbeats 2400000 in
theorem RequiredHost.step_run (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hZ : SzEnv (some z) nodes c dp)
    {st act : List Place}
    (I : RequiredLoop.RInv origin collect (some z) nodes c dp π₀ S0 S ms W heap ps stack st act) (hne : st ≠ [])
    (calls : StepCalls host m live bound nodes c dp z W heap ps stack collect)
    (parts : Lemma.Size.NodesWithin nodes c.prog Lemma.Size.needLen bound)
    (active : live state prior) (pass : Passed m prior) :
    try_required_step (RequiredBuffer.Blanket host) ms W heap stack state ⦃ RequiredStepEnded m live prior
      (try_required_step Lemma_irEvalQueryMachineRequiredBuffer ms W heap stack ()) ⦄ := by
  obtain ⟨π,st,rfl⟩ := List.exists_cons_of_ne_nil hne
  have hsl : stack.val.length = st.length + 1 := by simpa using I.ids.length_eq
  unfold try_required_step RequiredStepEnded
  obtain ⟨r,test,hr⟩ := spec_imp_exists (Lemma.Machine.room_spec (alloc.vec.Vec.len heap.cells))
  simp only [test,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r
  case Err h =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  case Ok u =>
  have hcells : heap.cells.val.length ≤ heapRoom := by simpa using hr
  obtain ⟨n,len,-⟩ := spec_imp_exists (placeTable_len_spec I.rnd.st.world.table)
  obtain ⟨r1,test1,-⟩ := spec_imp_exists (Lemma.Machine.room_spec n)
  simp only [len,test1,bind_ok]
  cases r1
  case Err h =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  case Ok u1 =>
  obtain ⟨r2,test2,-⟩ := spec_imp_exists (Lemma.Machine.room_spec (alloc.vec.Vec.len stack))
  simp only [test2,bind_ok]
  cases r2
  case Err h =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  case Ok u2 =>
  simp only [bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := spec_imp_exists (Usize.sub_spec (x := alloc.vec.Vec.len stack)
    (y := 1#usize) (by scalar_tac))
  have hi3' : i3.val = st.length := by
    have := hi3v.1
    simp at this
    omega
  simp only [hi3,bind_ok]
  obtain ⟨top, htop, htopπ⟩ : ∃ top, stack.val[i3.val]? = some top ∧ ps[top.val]? = some π := by
    have h := I.ids
    unfold Ids at h
    cases hl : stack.val.reverse with
    | nil => rw [hl] at h; cases h
    | cons a l =>
      rw [hl] at h
      cases h with
      | cons h1 h2 =>
        refine ⟨a, ?_, h1⟩
        have h3 : stack.val = l.reverse ++ [a] := by
          rw [← List.reverse_reverse stack.val, hl, List.reverse_cons]
        have h4 : l.length = st.length := h2.length_eq
        rw [h3, hi3', ← h4]
        simp
  simp only [vec_index_ok htop,bind_ok]
  obtain ⟨places,cells,step⟩ := calls
  obtain ⟨xs,ax,ms1,s,ans⟩ := b.pad I.rnd.st (List.getElem?_eq_some_iff.mp htopπ).1 places.le active pass
  rcases ans with ⟨run1,call1,here,paid,M1,hpad,hlt⟩ | ⟨reason,run1,stop⟩
  case inr =>
    simp only [run1,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped pass ax stop rfl
  simp only [run1,call1,uncurry,bind_ok]
  refine WorldEnded.after_writes ax pass ?_
  have hs1 : Stp nodes ms W heap ps ms1 W heap ps := ⟨hstep_refl I.rnd.st.world.wf, hpad⟩
  have I1 : Rnd origin collect (some z) nodes c dp S0 S ms1 W heap ps := I.rnd.step ⟨I.rnd.st.world, M1⟩ hs1
  have hnd := I1.nodup
  obtain ⟨finished, hb⟩ : ∃ b, ms1.finished.val[top.val]? = some b :=
    ⟨_, List.getElem?_eq_getElem (by rw [M1.finishedLen]; exact hlt)⟩
  obtain ⟨short,pop,-⟩ := spec_imp_exists
    (alloc.vec.Vec.resize_spec core.clone.CloneUsize stack i3 0#usize (by rfl))
  simp only [vec_index_ok hb,bind_ok]
  cases finished
  case true =>
    simp only [↓reduceIte,pop,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  simp only [Bool.false_eq_true,↓reduceIte]
  have hnf1 : ¬ Fin ms1 ps π := fun h => by
    rw [(flag_at hnd htopπ).mp h] at hb
    cases hb
  obtain ⟨hgd, hsrt, hmd⟩ := I.good π (by simp)
  have hwt : ∀ σ, Wait ms1 ps σ ↔ σ ∈ act := fun σ => (hs1.wait I.rnd.st σ).trans (I.wait σ)
  -- the places under way with `π` on top
  obtain ⟨act1, hact1, hlay1, hhead, hn1⟩ : ∃ act1, (∀ σ, σ ∈ act ∨ σ = π ↔ σ = π ∨ σ ∈ act1) ∧
      Lay (μ (base c dp) c.ann) st act1 ∧ (∀ σ ∈ act1.head?, Under (μ (base c dp) c.ann) σ π) ∧ π ∉ act1 := by
    by_cases h : π ∈ act
    · obtain ⟨act1, rfl, h1, h2, h3⟩ := I.lay.top h
      exact ⟨act1, fun σ => by simp; tauto, h1, h2, h3⟩
    · obtain ⟨h1, h2⟩ := I.lay.fresh h
      exact ⟨act, fun σ => or_comm, h1, h2, h⟩
  have wait : ∀ σ, NG c dp π σ → Wait ms1 ps σ ∨ σ = π → AtRow σ := by
    intro σ hσ hwσ
    rw [hwt σ, hact1 σ] at hwσ
    rcases hwσ with rfl | hm
    · exact hσ.under.1.resolve_right (lt_irrefl _)
    · have h1 := hlay1.under hhead σ hm
      rcases hσ.under.1 with h | h
      · exact h
      · exact hσ.under.2 (h1.1.resolve_right fun h' => lt_asymm h h')
  obtain ⟨form,budget⟩ := step I1 hcells htopπ hgd (hmd z rfl) hsrt wait
  obtain ⟨⟨r,t,w,g,v,s2⟩,run2,ys,ay,ans2⟩ := spec_imp_exists
    (b.advance_run runtime items fresh hrep hδ hZ I1 hcells htopπ hgd (hmd z rfl) hsrt wait
      (wanted := alloc.vec.Vec.new _) (by simp) places cells form parts here paid)
  dsimp only at ans2
  rcases ans2 with ⟨here2,paid2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [run2,uncurry,bind_ok,spec_ok]
    exact .stopped paid ay stop rfl
  obtain ⟨⟨r',t',w',g',v',⟨⟩⟩,direct,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  simp only [uncurry,Result.ok.injEq,Prod.mk.injEq] at endCall
  obtain ⟨er,et,ew,eg,ev⟩ := endCall
  subst r' t' w' g' v'
  simp only [run2,direct,uncurry,bind_ok]
  refine WorldEnded.after_writes ay paid ?_
  cases r
  case Ok u3 =>
    simp only [pop,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here2) (by simpa using paid2) rfl
  case Err h =>
  cases h
  case Stop reason =>
    simp only [bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here2) (by simpa using paid2) rfl
  case Need q =>
  obtain ⟨r3,test3,-⟩ := spec_imp_exists (Lemma.Machine.room_spec (alloc.vec.Vec.len v))
  simp only [test3,bind_ok]
  cases r3
  case Err h =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here2) (by simpa using paid2) rfl
  case Ok u4 =>
  simp only [bind_ok]
  have hr := (post_spec (advance_spec hrep hδ hZ I1 hcells htopπ hgd hmd hsrt hnf1 wait
    (wanted := alloc.vec.Vec.new _) (by simp))).out direct
  obtain ⟨ps2,I2,-,-,-,-,-,hq⟩ := hr
  dsimp only at I2 hq
  obtain ⟨w2,-,-,rep,-⟩ := I2.st.world.ex
  obtain ⟨few,space⟩ := budget.out direct q rfl
  dsimp only at few space
  obtain ⟨σs0,hσs0⟩ := Lemma.Link.WorldEnsure.forall₂_choose hq
  cases hσs0 with
  | @cons _ σ _ σs hσ hσs =>
  refine spec_bind (b.records.push_needs b.layout hσ.1 (more := alloc.vec.Vec.deref v) (σs := σs)
    (by rw [deref_val]; exact hσs.imp fun _ _ h => h.1) rep.toWorldCore
    (by rw [deref_val,← rep.table.1.length_eq]; exact few)
    (by rw [deref_val]; exact space) here2 paid2) ?_
  rintro ⟨status,w3,stack3,s3⟩ ⟨zs,az,ans3⟩
  dsimp only at ans3 ⊢
  rcases ans3 with ⟨here3,paid3,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid2 az stop rfl
  obtain ⟨⟨r',w',v',⟨⟩⟩,call,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  simp only [uncurry,Result.ok.injEq,Prod.mk.injEq] at endCall
  obtain ⟨er,ew,ev⟩ := endCall
  subst r' w' v'
  cases status <;> simp only [call,uncurry,bind_ok,WorldId.from_err,spec_ok] <;> exact .granted az here3 paid3 rfl

end Lemma.Ir.Execution
