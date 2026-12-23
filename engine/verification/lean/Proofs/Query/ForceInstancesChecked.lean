module
public import Proofs.Query.WalkRowStep
public import Proofs.Query.ForcedInstancesChecked
public import Proofs.Query.SizeRules
public import Proofs.Query.RuleKey
public import Proofs.Query.RuleReadWrites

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

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family Record

open Lists
variable {cell item header stride : Usize} {dst : heap.Heap} {t e f : Usize}

set_option maxHeartbeats 1650000 in
/-- Ready elements can contribute one instance. Pending elements recall
the record and pair every candidate with the same originating place. -/
theorem RecordHost.force_instances (b : RecordHost host m live word entry place flag record row)
    (slots : SlotsAt (Usize × Option outcome.Place) host m live stride)
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    (few : ps.length < bound) (space : h.cells.val.length ≤ bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    {τ : Thunk} (ht : ThunkRep nodes h t.val τ)
    (hb : ∀ e Ψ, τ = .pending e Ψ → Below w c.ann π ⟨Ψ,e⟩) :
    W.try_forced_insts (RecordBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) h t state
      ⦃ r => WorldEnded m live prior Halt.Stop (do let v ← directForced W h t; ok (v.1,v.2.1)) r ⦄ := by
  cases τ with
  | ready v =>
    exact SlotsAt.walk_ready slots b.width here paid ht W
      (by have := Nat.mul_le_mul_right stride.val (show 1 ≤ bound by omega); simpa using lt_of_le_of_lt this bytes)
  | pending x Φ =>
  cases ht with
  | pending hc hex hf =>
  rename_i e f
  unfold directForced eval.query.world.World.try_forced_insts
  have hp : PlaceRep nodes h { frame := f, expr := e } ⟨Φ,x⟩ := ⟨hf,hex⟩
  simp only [given_index_cell h t _ hc,bind_ok,Std.bind_assoc,uncurry]
  refine spec_bind (b.checked_recall here paid A.known.toOpen hp few layout
    (fun i => budget i _)) ?_
  rintro ⟨result,out,next⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  simp only [try_recall_eq,same,uncurry,bind_ok]
  cases result with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok src =>
  have P := recall_spec A hp (hb x Φ rfl)
  rw [same,spec_ok] at P
  obtain ⟨ps1,n,G,K,hlr⟩ := P
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind (b.merge.walk_instances b.width active pass A.known.wf hlr.1.1 space
    layout.cells) ?_
  rintro ⟨r,s1⟩ (⟨js,rfl,⟨ys,ay,live1,pass1⟩,direct,-,count⟩ | ⟨reason,rfl,⟨ys,ay,stop⟩⟩)
  case inr =>
    simp only [uncurry,lists.allocated,bind_ok,from_halt,spec_ok]
    exact .stopped pass ay stop rfl
  simp only [direct,uncurry,lists.allocated,bind_ok]
  refine WorldEnded.after_writes ay pass ?_
  obtain ⟨_,run,dst,rfl,eq⟩ := spec_imp_exists (forced_loop_spec out f e js)
  refine spec_bind (SlotsAt.forced_instances slots b.width live1 pass1 out f e js count
    layout.room bytes) ?_
  rintro z ⟨result,last,rfl,⟨v,rfl,⟨zs,az,alive,through⟩,contents⟩ | ⟨reason,rfl,⟨zs,az,stop⟩⟩⟩
  · have same := alloc.vec.Vec.ext _ _ (contents.trans eq.symm)
    subst v
    simp only [run,uncurry,bind_ok,spec_ok]
    exact .granted az alive through rfl
  · simp only [uncurry,spec_ok]
    exact .stopped pass1 az stop rfl

end Lemma.Ir.Execution
