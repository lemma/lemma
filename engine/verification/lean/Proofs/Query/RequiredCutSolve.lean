module
public import Proofs.Query.RequiredCutLoop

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

open Lemma.Size

variable {P fee k : Nat} {rt : Rate}
variable {e : Nat}
theorem RequiredHost.cut_solve (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (fits : (requestContext c dp).Fits) (precision : (requestContext c dp).δ = δRust)
    (E : CutEnv nodes c dp z P k)
    (visit : CutVisits host m live bound nodes c dp z P k)
    (he : NodesWithin nodes c.prog needLen e)
    (hW : WState (some z) nodes c dp W heap ps) (hk : collect = true → W.kind = .Accepting)
    {p : eval.outcome.Place} (hp : PlaceRep nodes heap p π₀) (hg : Gd c dp π₀)
    (hs : Sorted π₀.frame) (hm : z.G π₀)
    (room : 18 * (owedCut P k W heap + requiredAdds P e z.C.insts + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    SolverRun host m live W heap p collect state prior := by
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P,k,E⟩
  have hInG : InG (some z) π₀ := fun _ h => by cases h; exact hm
  obtain ⟨w,_,_,inv,_,hz⟩ := hW.ex
  have hheld := (hz z rfl).1.held
  have few : ps.length < bound := by
    have := held_le_owedCut (P := P) (b := k) W heap
    unfold held at this
    have length := inv.table.1.length_eq
    omega
  unfold SolverRun try_solve
  have guard : (if collect then do
      let b ← core.cmp.PartialEq.ne.trait_default
        eval.query.world.Kind.Insts.CoreCmpPartialEqKind W.kind eval.query.world.Kind.Accepting
      massert (¬ b)
    else ok ()) = ok () := by
    cases collect with
    | false => rfl
    | true =>
      rw [hk rfl]
      have eq : eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq .Accepting .Accepting ⦃ b => b ↔ (eval.query.world.Kind.Accepting = .Accepting) ⦄ := by
        simp [eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq, eval.query.world.Kind.read_discriminant]
      obtain ⟨b,run,hb⟩ := spec_imp_exists (core.cmp.PartialEq.ne.trait_default.spec
        eval.query.world.Kind.Insts.CoreCmpPartialEqKind .Accepting .Accepting eq)
      obtain rfl : b = false := by simpa using hb
      simp only [↓reduceIte,run,bind_ok,massert,Bool.false_eq_true,not_false_eq_true]
  simp only [guard,bind_ok]
  refine spec_bind (b.records.checked_id active pass inv.toWorldCore hp few b.layout) ?_
  rintro ⟨r,W1,state1⟩ ⟨xs1,ax1,a1⟩
  dsimp only at a1 ⊢
  rcases a1 with ⟨here1,paid1,call1⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped pass ax1 stop rfl
  simp only [try_id_eq,call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r
  case Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted ax1 here1 paid1 rfl
  case Ok id =>
  refine WorldEnded.after_writes ax1 pass ?_
  obtain ⟨ps1,hW1,step,hr⟩ := (post_spec (id_spec hW hp)).out call1
  obtain ⟨-,h2⟩ := (eval_query_world_World_id hheld p).out call1
  have h3 := (id_count W p).out call1
  dsimp only at hW1 hr h2 h3
  have s1 : owedCut P k W1 heap ≤ owedCut P k W heap + 1 := owedCut_le h2.size h3.ge
  unfold requiredAdds at room
  rw [Nat.succ_mul P] at room
  simp only [bind_ok, eval.query.machine.Requireds.new]
  have none : ∀ v : alloc.vec.Vec Bool, v.val = [] → ∀ σ, ¬ Flag v ps1 σ := fun v hv σ ⟨i, _, h⟩ => by
    simp [hv] at h
  have I : Rnd ⟨W,heap,ps⟩ collect (some z) nodes c dp (fun _ => Set.univ) (fun _ => Set.univ)
      { collect_keys := collect, sets := alloc.vec.Vec.new eval.query.machine.KeySet, finished := alloc.vec.Vec.new Bool
        waiting := alloc.vec.Vec.new Bool, possible := alloc.vec.Vec.new Bool
        relied := alloc.vec.Vec.new Bool, changed := false, made := alloc.vec.Vec.new Usize }
      W1 heap ps1 := by
    refine ⟨⟨hW1, ⟨rfl, rfl, rfl, rfl, by simp, fun i σ ks _ h => by simp at h, fun _ _ _ _ => rfl,
      fun _ _ => rfl, fun i σ _ h => by simp at h,fun i σ _ h => by simp at h⟩⟩, ?_, ⟨rfl, fun i h => by simp at h,
      fun x h => by simp at h⟩, fun _ h => h, (fun h => by cases h), rfl, step⟩
    exact (Round.start c (Rc c dp) _ _ _ _).mono (fun σ => iff_of_false (none _ rfl σ) fun h => h)
      (fun _ h => h) fun _ h => h
  refine spec_bind (b.cut_round runtime items fresh fits precision E visit he I (none _ rfl)
    (none _ rfl) hr hg hs hm (fun _ h => absurd rfl h) (by omega) here1 paid1) ?_
  rintro ⟨r2,ms2,W2,heap2,state2⟩ ⟨xs2,ax2,a2⟩
  dsimp only at a2 ⊢
  rcases a2 with ⟨here2,paid2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid1 ax2 stop rfl
  obtain ⟨⟨r',t',w',g',⟨⟩⟩,direct,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  simp only [uncurry,Result.ok.injEq,Prod.mk.injEq] at endCall
  obtain ⟨er,et,ew,eg⟩ := endCall
  subst r' t' w' g'
  simp only [direct,uncurry,bind_ok]
  cases r2
  case Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted ax2 here2 paid2 rfl
  case Ok u =>
  obtain ⟨N,S2,ps2,I2,hi2⟩ := (post_spec (required_round_spec fits precision hZ I
    (none _ rfl) (none _ rfl) hr hg hs hInG (fun _ h => absurd rfl h))).out direct
  dsimp only at I2 hi2
  have cost := ((required_round_size E fits precision I (none _ rfl) (none _ rfl) hr hg hs hm
    (fun _ h => absurd rfl h) he).out direct).2 u rfl
  dsimp only at cost
  simp only [bind_ok]
  refine WorldEnded.after_writes ax2 paid1 ?_
  refine b.cut_loop runtime items fresh fits precision (cut_add E N) visit he I2 hi2 hg hs
    (Or.inl hm) P ?_ (by dsimp only [Sizes.add]; omega) here2 paid2
  split
  · rename_i changed
    obtain ⟨σ, -, -, proper⟩ := I2.rnd.shrank changed
    have := (Set.ncard_pos (known_le I2.rnd.st.requireds).1).mpr ⟨σ, proper⟩
    have upper := round_known (cut_add E N) I2
    omega
  · omega

end Lemma.Ir.Execution
