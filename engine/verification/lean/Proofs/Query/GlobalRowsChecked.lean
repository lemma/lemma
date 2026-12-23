module
public import Proofs.Query.WalkRowStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec

/-- The state of the instance walk has two mutable destinations besides the
    world. Project only the direct host out of the reference execution. -/
def VisitEnded {α β : Type} (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (core.result.Result α Halt × eval.query.world.World × eval.heap.Heap × β × Unit))
    (r : core.result.Result α Halt × eval.query.world.World × eval.heap.Heap × β × M) : Prop :=
  WorldEnded m live prior Halt.Stop
    (do let (out,t,h,buf,_) ← direct; ok (out,t,h,buf))
    (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2)

/-- The list itself is read before visiting its rows. A denied child
    allocation therefore includes the list lookup and its fresh read set. -/
theorem WalkHost.lead_rows (b : WalkHost host m live word entry place flag record slot stride pair way)
    (here : live state prior) (paid : Passed m prior)
    (hS : Setup c c.ann) (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hfit : WorldEnsure.Fit heap 32) (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key} {I : Instance}
    {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs)
    {i : Usize} (hI : InstanceRep nodes heap i.val I)
    {l : Usize} {ln : Nat} (hl : NatRep l ln)
    (hT : ∀ D member, c.prog.definitions[I.definition]? = some D → D.member ln = some member →
      (c.widening c.ann).RowsRead I ln member → ∃ dd,
        member.ty = .list (.inst {dd}) ∨ member.ty = .list (.row dd))
    {p : outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    {mine : IdSet} {T : Place → Prop} (hm : PlacesOf ps mine T)
    {C : Caps} {ctx : context.Ctx} (hw : Held C ctx W heap)
    (space : held W heap + 4 ≤ bound) (budget : ReadBudget W ps R bound)
    (layout : WalkLayout m place flag record slot stride pair way bound) :
    W.lead_rows (RoundBuffer.Blanket host) heap i l p mine state ⦃ r =>
      VisitEnded m live prior (W.lead_rows Lemma_irEvalQueryWorldRoundBuffer heap i l p mine ()) r ⦄ := by
  have len := A.known.core.table.1.length_eq
  unfold held at space
  unfold VisitEnded eval.query.world.World.lead_rows
  refine spec_bind (b.records.checked_insert_id here paid A.known.core hp hm
    (by omega) layout.arrays) ?_
  rintro ⟨res,W2,own,u⟩ ⟨xs,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  obtain ⟨⟨r,w2,ids,⟨⟩⟩,run,last⟩ := (bind_eq_ok ..).mp same
  cases ok_injective last
  simp only [run,uncurry,bind_ok]
  cases res with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,spec_ok]
    exact WorldEnded.granted ax active pass rfl
  | Ok val =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine WorldEnded.after_writes ax paid ?_
  have ins : directInsert W p mine = ok (.Ok val,W2,own) := by
    simp only [directInsert,run,uncurry,bind_ok]
  have sem := insert_id_spec A hp hm
  rw [ins,spec_ok] at sem
  obtain ⟨ps2,n2,M2,K2,_⟩ := sem
  dsimp only at M2 K2
  have grow : held W2 heap ≤ held W heap + 1 :=
    (post_iff.mp (Link_WorldStorage_directInsert hw p mine) _ ins).1.2.size
  have len2 := K2.core.table.1.length_eq
  unfold held at grow
  have alloc := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout
    layout.arrays.cells layout.arrays.start
  obtain ⟨u2,⟨empty,new,active2,pass2,direct⟩ | ⟨reason,new,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width active pass
  case inr =>
    simp only [new,uncurry,bind_ok,query.astep.lists.allocated,from_halt,spec_ok]
    exact WorldEnded.stopped pass alloc stop rfl
  refine WorldEnded.after_writes alloc pass ?_
  have init := idSet_new_spec
  rw [direct,spec_ok] at init
  simp only [new,direct_new_ids,direct,uncurry,bind_ok,query.astep.lists.allocated]
  refine spec_bind (b.records.walk_row_children b.runtime b.reached b.pairs active2 pass2 hS
    (A.next M2 K2) hfit hnl hi (s := ⟨i,empty⟩) hI (PlacesOf.empty init) hl hT none
    (by omega) (by omega) layout.arrays (budget.move A.known.core M2) layout.items
    layout.reached layout.pairBytes) ?_
  rintro ⟨res3,W3,h3,u3⟩ ⟨xs3,a3,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active3,pass3,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,spec_ok]
    exact WorldEnded.stopped pass2 a3 stop rfl
  obtain ⟨⟨r,w3,h0,⟨⟩⟩,run3,last⟩ := (bind_eq_ok ..).mp same
  cases ok_injective last
  simp only [run3,uncurry,bind_ok,spec_ok]
  exact WorldEnded.granted a3 active3 pass3 rfl

end Lemma.Ir.Execution
