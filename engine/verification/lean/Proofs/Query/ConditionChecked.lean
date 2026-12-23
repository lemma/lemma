module
public import Proofs.Query.WalkRowStep
public import Proofs.Query.ConditionTailChecked
public import Proofs.Query.BodyFrameChecked
public import Proofs.ExecutionRow
public import Proofs.Query.RuleFind
public import Proofs.Query.SizeWorld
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

variable {cell item header size : Usize}

set_option maxHeartbeats 1500000 in
theorem RecordHost.condition (b : RecordHost host m live word entry place flag record row)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) {Φ : Frame} {l e : Expr}
    (A : WorldEnsure.At nodes c w R E id.val ⟨Φ,.find l e⟩ pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {i : Usize} {v : Value} {ts : List Thunk}
    (hnp : ¬ Late.MayBePresent w ⟨Φ,l⟩) (hm : Late.MayOut w ⟨Φ,l⟩ (.val v))
    (hv : ValueRep nodes h i.val v) (hts : v.asList? = some ts)
    {ue : Usize} (hue : ExprRep nodes ue.val e) {k : Usize} (hk : k.val < ts.length)
    (space : held W h + 5 ≤ bound) :
    W.condition (RecordBuffer.Blanket host) (steps_lists.MapBuffer.Blanket host)
        h pi i ue k state ⦃ r => ReadEnded m live prior
        (W.condition Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalSteps_listsMapBuffer
          h pi i ue k ()) r ⦄ := by
  unfold ReadEnded eval.query.world.World.condition
  obtain ⟨r0,check,room⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len h.cells))
  simp only [check,bind_ok]
  cases r0 with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok,uncurry]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  have fit : h.cells.val.length ≤ heapRoom := by simpa using room
  have big := usize_big
  unfold held at space
  obtain ⟨⟨t,g⟩,read,grow,rep⟩ := spec_imp_exists
    (element_spec h i k v ts A.known.wf (by omega) hv hts hk)
  dsimp only at grow rep
  obtain ⟨xs,charge,mid,run⟩ := rows.element (length := 0) b.width here paid A.known.wf (by omega)
    (show h.cells.val.length + 1 ≤ bound by omega) hv hts hk read
  have ax := charge.layout layout.cells items
  have direct := Lists.direct_element read
  unfold Lists.directRows at direct
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,direct,
    uncurry,eval.query.astep.lists.allocated]
  rcases run with ⟨got,active,pass⟩ | ⟨reason,part,got,_,_,stop⟩
  case inr =>
    simp only [got,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨move,A1⟩ := A.grow grow.1 grow.2.1 (grow.2.2.2 A.known.core.small)
  have size1 := grow.2.2.1
  obtain ⟨n,-,len⟩ := list_len_some hv hts
  obtain ⟨k1,inc,atNext⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
  have succ : k1.val = k.val + 1 := by simpa using atNext
  obtain ⟨⟨cp,dst⟩,call,g2,hcp⟩ := spec_imp_exists
    (element_place_spec g pi.expr pi.frame t k1 ue Φ (.find l e) _ (k.val + 1) e
      grow.2.1 A.exprs (by omega) A1.rep.1 A.rep.2 rep (succ ▸ WordRep.of_val k1) hue)
  obtain ⟨bind,heq⟩ := direct_frame (p := pi) call
  unfold eval.reads.element_place at call
  obtain ⟨⟨idx,d⟩,extend,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
  cases ok_injective eq
  dsimp only at g2 hcp
  have size2 := g2.2.2.1
  obtain ⟨move2,A2⟩ := A1.grow g2.1 g2.2.1 (g2.2.2.2 A1.known.core.small)
  refine WorldEnded.after_writes ax paid ?_
  obtain ⟨ys,ay,next,second⟩ := rows.body_frame b.width active pass layout.room layout.cells
    items (by omega) (pi := pi) A1.rep.1 extend
  simp only [got,uncurry,inc,bind_ok,bind]
  rcases second with ⟨made,live2,pass2⟩ | ⟨reason,failed,stop⟩
  case inr =>
    simp only [failed,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass ay stop rfl
  simp only [made,uncurry,bind_ok]
  refine WorldEnded.after_writes ay pass ?_
  refine b.condition_tail live2 pass2 A2 layout (budget.move A.known.core (move.trans move2))
    (caps.mono (move.trans move2).step.heap.1) hcp
    (below_cond hS A.good hnp hm hts (List.getElem?_eq_getElem hk))
    (heapExtends_thunk g2.1 rep) ?_ (by unfold held; omega)
  intro x Ψ eq
  exact below_listed hS.fam.ranked A.good (x := .find l e) rfl
    (fun _ hc => hnp (hS.fam.changes _ hc)) hm hts (eq ▸ List.getElem_mem hk)

end Lemma.Ir.Execution
