module
public import Proofs.Query.ShareGuard
public import Proofs.Query.AllElementsChecked
public import Proofs.Query.SealComputedChecked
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

def assembleRecord (buf : RoundBuffer M) (W : eval.query.world.World) (h : heap.Heap)
    (id : Usize) (pi : outcome.Place) (rep : eval.query.table.Rep)
    (el : Elems) (reads ways : IdSet) (global : Bool) (state : M) :
    Result (core.result.Result eval.query.table.Record Halt × eval.query.world.World × heap.Heap × M) := do
  let shared ← W.share_elements pi rep reads
  if shared then sealComputed buf W h id pi rep el reads ways global shared state
  else
    let (r,t,g,d,s) ← W.elements buf.ProjectionBufferInst buf.steps_listsMapBufferInst
      buf.plantypingSlotSelfUsizeInst buf.plantypingSlotSelfRepInst h pi rep reads el state
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      sealComputed buf t g id pi rep d reads ways global shared s
    | core.ops.control_flow.ControlFlow.Break residual =>
      let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.table.Record (core.convert.FromSame Halt) residual
      ok (failed,t,g,s)

theorem RecordHost.assemble (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (slots : SlotsAt eval.query.table.Rep host m live stride)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 0) (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1)) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    (previous : w.cut → LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {rep : eval.query.table.Rep} {D : ARep} (meaning : RepOf nodes h rep D)
    (exactRep : Exact (Late.MayOut w π) D)
    (limit : RepCap C h.cells.val rep)
    {reads : IdSet} {rd : List Place} (hr : PlacesOf ps reads (· ∈ rd))
    (hrd : ∀ ρ ∈ rd, Late.MayRead' w π ρ)
    (hpick : ¬ w.cut → ∀ l, π.expr.picksFrom? = some l → Late.MayBePresent w ⟨π.frame,l⟩ →
      ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨π.frame,l⟩).elems → Late.ARec.Rep w ⟨Ψ,e⟩ (R ⟨Ψ,e⟩))
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 6 * (held W h + elementRules C reads.items.val.length + 1) ≤ bound)
    (ways : IdSet) (global : Bool) :
    assembleRecord (RoundBuffer.Blanket host) W h id pi rep el reads ways global state ⦃ r =>
      ReadEnded m live prior
        (assembleRecord Lemma_irEvalQueryWorldRoundBuffer W h id pi rep el reads ways global ()) r ⦄ := by
  obtain ⟨B,hB,sameB⟩ := show RepOf nodes h rep D from meaning
  unfold assembleRecord ReadEnded
  obtain ⟨shared,call,share⟩ := spec_imp_exists (share_spec A rep hr)
  rw [call,bind_ok,bind_ok]
  cases shared
  case true =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,plain,_⟩ := share rfl
    have nt : rep.is_top = ok false := by rw [plain]; rfl
    obtain ⟨test,checked,-⟩ := spec_imp_exists (world_room_spec A.known.core)
    cases test <;>
      simp only [↓reduceIte,sealComputed,eval.query.world.World.add_family,nt,bind_ok,uncurry,
        Bool.false_eq_true,checked,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok] <;>
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
        (by simpa using paid) rfl
  simp only [Bool.false_eq_true,↓reduceIte]
  refine spec_bind (b.elements strict rows slots here paid hS A fit layout items bytes budget previous
    caps hB limit hr hrd hpick hel space) ?_
  rintro ⟨result,t,g,d,s⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨out,t',g',d',⟨⟩⟩,call,post⟩ := spec_imp_exists
    (elements_spec hS A fit meaning exactRep hr hrd hpick hel)
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok _ =>
    simp only [bind_ok]
    obtain ⟨qs,n,move,known,fit1,collected,-⟩ := post
    dsimp only at move known fit1 collected
    have cost := ((eval_query_world_World_elements caps pi rep limit reads el).out call).2.size
    dsimp only at cost
    refine WorldEnded.after_writes ax paid ?_
    exact b.seal_computed strict active pass hS (A.next move known) fit1 layout items
      (WorldMono.repRep_mono move.step.heap hB) collected.2 (by omega) reads ways global false

end Lemma.Ir.Execution
