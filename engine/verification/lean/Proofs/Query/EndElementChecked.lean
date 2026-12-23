module
public import Proofs.Query.EndAtChecked
public import Proofs.ExecutionRow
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

theorem RecordHost.end_element (b : RecordHost host m live word entry place flag record row)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {i : Usize} {v : Value} {ts : List Thunk} (hv : ValueRep nodes h i.val v) (hts : v.asList? = some ts)
    (hb : ∀ e Ψ, Thunk.pending e Ψ ∈ ts → Below w c.ann π ⟨Ψ,e⟩)
    (first : Bool) {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + 3) ≤ bound) :
    W.end_element (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (cells.RowBuffer.Blanket host) h i first el state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.end_element Lemma_irEvalQueryWorldRecordBuffer directIds directRows
              h i first el ()
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.end_element
  obtain ⟨r0,check,room⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len h.cells))
  simp only [check,bind_ok]
  cases r0 with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok,uncurry]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  have fit : WorldEnsure.Fit h 0 := by unfold WorldEnsure.Fit; simpa using room
  have big := usize_big
  have enough : h.cells.val.length + 2 < Usize.max := by unfold WorldEnsure.Fit at fit; omega
  obtain ⟨n,hn,hnl⟩ := list_len_some hv hts
  simp only [core.result.Result.Insts.CoreOpsTry.branch,hn,bind_ok,core.option.Option.expect,ofOption]
  by_cases pos : n > 0#usize
  case neg =>
    simp only [pos,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hpos : 0 < n.val := by simpa using pos
  cases first
  · obtain ⟨j,prev,hj⟩ := spec_imp_exists (Usize.sub_spec (x := n) (y := 1#usize) (by simp; omega))
    have hj' : j.val = n.val - 1 := by simp at hj; omega
    simp only [pos,Bool.false_eq_true,↓reduceIte,prev,bind_ok]
    exact b.end_at rows here paid A layout items budget caps hv hts hb hel space enough
      (k := j) (by omega)
  · simp only [pos,↓reduceIte]
    exact b.end_at rows here paid A layout items budget caps hv hts hb hel space enough
      (k := 0#usize) (by simp; omega)

end Lemma.Ir.Execution
