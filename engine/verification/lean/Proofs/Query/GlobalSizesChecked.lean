module

public import Proofs.Query.GlobalChildren
public import Proofs.Query.UnitSizeChecked
public import Proofs.Query.GlobalRowsChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size Globals
open Lemma.Link.QueryWorld (slice_index_usize_ok)
open Lemma.Link.RoomUnit (vals3)
open Lemma.Ir.QueryDepthW Lemma.Ir.Hnf

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record slot : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {C : Caps} {ctx : eval.context.Ctx}

/-- An instance only allocates size places for its own definition. Each visited unit
    uses the storage retained by the preceding units, including duplicate reads. -/
theorem RecordHost.site_sizes {state : M} {prior : List Event}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (b : RecordHost host m live word entry place flag record slot)
    (runtime : StrictHost host m live)
    (here : live state prior) (paid : Passed m prior)
    (hS : Setup c c.ann) (hrep : c.Fits)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hw : Held C ctx W heap)
    {i sd : Usize} {I : Instance} (hI : InstanceRep nodes heap i.val I)
    {d l : Nat} {units : Slice (Usize × Usize × Usize)} (hu : UnitsOk c d l units.val)
    {mine : IdSet} {T : Place → Prop} (hm : PlacesOf ps mine T)
    (layout : RecordLayout m place flag record slot bound) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (j : Usize) (space : held W heap + 2 * (units.val.length - j.val) ≤ bound) :
    W.site_sizes_loop (RoundBuffer.Blanket host) heap i sd units mine state j ⦃ r =>
      VisitEnded m live prior (W.site_sizes_loop Lemma_irEvalQueryWorldRoundBuffer
        heap i sd units mine () j) r ⦄ := by
  unfold VisitEnded eval.query.world.World.site_sizes_loop
  rw [loop.eq_1]
  conv in (loop _ (W,heap,mine,(),j)) => rw [loop.eq_1]
  simp only [eval.query.world.World.site_sizes_loop.body]
  by_cases lt : j < Slice.len units
  case neg =>
    simp only [lt,ite_false,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hj : j.val < units.val.length := by simpa using lt
  obtain ⟨⟨a,u,v⟩,pick⟩ : ∃ t, units.val[j.val]? = some t :=
    ⟨_,List.getElem?_eq_getElem hj⟩
  have max := units.property
  obtain ⟨k,inc,step⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
  have hk : k.val = j.val + 1 := by simpa using step
  simp only [lt,ite_true,slice_index_usize_ok _ _ pick,uncurry,bind_ok]
  by_cases eq : a = sd
  case neg =>
    simp only [eq,ite_false,inc,bind_ok]
    exact b.site_sizes runtime here paid hS hrep A hw (sd := sd) hI hu hm layout items k (by omega)
  have member : vals3 (a,u,v) ∈ nameableUnits c.prog c.ann d l := by
    rw [← hu]
    exact List.mem_map_of_mem (List.mem_of_getElem? pick)
  obtain ⟨ex,get,hex⟩ := spec_imp_exists (site_size_expr hS hrep A member)
  simp only [eq,ite_true,get,bind_ok,Std.bind_assoc,uncurry]
  have len := A.known.core.table.1.length_eq
  have before := space
  unfold held at before
  refine spec_bind (b.checked_size_read runtime here paid A hI hex hm (by omega) (by omega)
    layout items) ?_
  rintro ⟨out,t,g,s,last⟩ ⟨xs,cx,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact .stopped paid cx stop rfl
  have read := size_read_spec A hI hex hm
  rw [same,spec_ok] at read
  have grow := (post_iff.mp (Link_WorldStorage_directSize hw i ex mine) _ same).1.2
  simp only [try_size_eq,same,uncurry,bind_ok]
  cases out
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .granted cx active pass rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,inc]
  obtain ⟨ps',n,move,known,_,kept⟩ := read
  have add := grow.size
  refine spec_mono (b.site_sizes runtime active pass hS hrep (A.next move known) grow.caps
    (sd := sd) (heapExtends_instance move.step.heap hI) hu kept layout items k (by omega)) ?_
  exact fun _ h => WorldEnded.prepend h cx paid
termination_by units.val.length - j.val
decreasing_by all_goals omega

end Lemma.Ir.Execution
