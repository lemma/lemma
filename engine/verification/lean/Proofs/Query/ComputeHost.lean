module
public import Proofs.Query.ComputeCallChecked
public import Proofs.Query.RuleInputs
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

open Record

open RecordJoin QueryDepthW.Family
variable {cell item header size stride : Usize}

open Lemma.Ir.AbsStep

open Lemma.Ir.QuerySimGiven


open PathsSpec

set_option maxHeartbeats 3200000 in
theorem compute_checked
    {slot pair way lane factor : Usize}
    (walk : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (slots : SlotsAt eval.query.world.Walk host m live lane)
    (size : lane.val ≤ 96) (factors : SlotsAt NamedUnit host m live factor) (unit : factor.val ≤ 96)
    (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (hrep : c.Fits) (hδ : c.δ = δRust)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (K0 : WorldEnsure.Known nodes c w R E id.val W h ps) (hπ : ps[id.val]? = some π)
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {w₀ : Lemma.Ir.World} {S : Start} {P I N width L K : Nat}
    (seen : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N width L K)
    (hm : Late.MadeP w c.ann S π)
    (paths : w = wide c → PathStorage host m live (wide c) c.ann bound P)
    (small : held W h ≤ bound)
    (space : w = wide c → held W h + 2 + 3 * c.requestPaths +
      (P + 1 - W.met.entries.val.length) * metLen width K + unitWays C ≤ bound)
    (weight : w = wide c → width * (c.prog.maxKey + 1) ≤ bound)
    (supply : ∀ k rv, c.req k = some rv → rv.cost ≤ bound)
    (resume : ∀ {pi : outcome.Place} {t g qs n followed ways},
      WorldEnsure.At nodes c w R E id.val π pi W h ps →
      WorldEnsure.Fit h 0 →
      directNamed W h pi = ok (.Ok (followed,ways),t,g) →
      Move nodes c w id.val W h ps t g qs n →
      WorldEnsure.At nodes c w R E id.val π pi t g qs →
      WorldEnsure.Fit g 0 → KnownOk nodes g w π followed →
      ∀ {s xs}, live s xs → Passed m xs →
        stepAndRecord (RoundBuffer.Blanket host) t g id pi followed ways s ⦃ r =>
          ReadEnded m live xs
            (stepAndRecord Lemma_irEvalQueryWorldRoundBuffer t g id pi followed ways ()) r ⦄) :
    computeCall (RoundBuffer.Blanket host) W h id state ⦃ r =>
      WorldEnded m live prior Halt.Stop (directCompute W h id)
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  rw [compute_prefix_eq,direct_prefix_eq]
  unfold computePrefix
  obtain ⟨test,roomCall,room⟩ := spec_imp_exists (world_room_spec K0.core)
  simp only [roomCall,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases test with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok,uncurry]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  | Ok _ =>
  obtain ⟨pi,placeCall,hpi,-⟩ := spec_imp_exists (placeTable_place_spec K0.core.table hπ)
  have A : WorldEnsure.At nodes c w R E id.val π pi W h ps := ⟨K0,hπ,hm.1,hpi⟩
  simp only [bind_ok,placeCall]
  refine spec_bind (named_by_checked walk layout slots size factors unit cells paths hS hrep hδ
    seen B A room.1 caps small space weight supply budget here paid) ?_
  rintro ⟨result,t,g,s⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  have post := named_by_spec hS hrep hδ A room.1
  rw [same,spec_ok] at post
  simp only [try_named_eq,same,uncurry,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok val =>
  obtain ⟨followed,ways⟩ := val
  obtain ⟨qs,n,move,known,hk,-⟩ := post
  have initial := room.1
  obtain ⟨test,roomCall,room⟩ := spec_imp_exists (world_room_spec known.core)
  simp only [roomCall,bind_ok]
  cases test with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok _ =>
    simp only [bind_ok]
    refine WorldEnded.after_writes ax paid ?_
    exact resume A initial same move (A.next move known) room.1 hk active pass

end Lemma.Ir.Execution
