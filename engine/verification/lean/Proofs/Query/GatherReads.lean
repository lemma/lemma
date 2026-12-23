module
public import Proofs.Query.GatherWrites
public import Proofs.Query.RustLists2Small
public import Proofs.Memo.Denial

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QuerySearch eval.query.astep eval.query.astep.lists
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place : Usize} {bound : Nat} {nodes : List ir.program.Node} {h : heap.Heap}
    {a : ARep} {rs πs : List Place} {any : Bool} {v : Slice outcome.Place}

/-- One pass over ordered places, retaining the physical index and read
capacity at every successful prefix, including duplicates. -/
theorem MergeHost.gather_prefix {state : M} {prior : List Event} (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    (g : Gathered) (i : Usize)
    (hg : GatheredRep nodes h g a (readsAdd rs (πs.take i.val)) any)
    (few : ∀ i < πs.length, (readsAdd rs (πs.take i)).length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, try_read_places_loop (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) g v state i = ok (.Ok (),dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        try_read_places_loop directIds
          (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place) g v () i =
            ok (.Ok (),dst,())) ∨
      ∃ reason discarded, try_read_places_loop (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) g v state i =
        ok (.Err reason,discarded,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold try_read_places_loop
  rw [loop.eq_1]
  simp only [try_read_places_loop.body]
  by_cases done : i ≥ Slice.len v
  · refine ⟨[],by simp [Addressable],state,.inl ⟨g,by simp [done],by simpa using here,
      by simpa using paid,?_⟩⟩
    rw [loop.eq_1]
    simp [done]
  have len := hp.length_eq
  have lt : i.val < πs.length := by scalar_tac
  obtain ⟨π,hπ⟩ : ∃ π, πs[i.val]? = some π := ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨p,hpp,hpr⟩ := Lemma.Link.forall₂_getElem?' hp hπ
  have pick : Slice.index_usize v i = ok p := by simp [Slice.index_usize,hpp]
  have count := few i.val lt
  obtain ⟨writes,charge,mid,⟨t,call,active,pass,insert⟩ | ⟨reason,t,call,stop⟩⟩ :=
    b.gather_read slots width here paid hn hw hg hpr (by omega) room cells start bytes
  case inr =>
    refine ⟨_,charge,mid,.inr ⟨reason,t,?_,stop⟩⟩
    simp [done,pick,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have kept := gathered_read_spec hn hw hg hpr (by omega)
  rw [insert,spec_ok] at kept
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using eq
  have nextRep : GatheredRep nodes h t a (readsAdd rs (πs.take j.val)) any := by
    rw [hj,Lemma.Link.QueryGraph.take_succ_of hπ,readsAdd_append]
    exact kept.1
  obtain ⟨later,bill,next,run⟩ :=
    b.gather_prefix slots width active pass hn hw hp t j nextRep few room cells start bytes
  refine ⟨_,charge.append bill,next,?_⟩
  rw [← List.append_assoc]
  simp only [done,ite_false,pick,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
  rcases run with ⟨dst,checked,alive,passed,ordinary⟩ | failed
  · refine .inl ⟨dst,checked,alive,passed,?_⟩
    rw [loop.eq_1]
    simpa only [try_read_places_loop,try_read_places_loop.body,done,ite_false,
      pick,direct_read,insert,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
      using ordinary
  · exact .inr failed
termination_by πs.length - i.val
decreasing_by omega

theorem MergeHost.gather_loop {state : M} {prior : List Event} (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    (g : Gathered) (i : Usize)
    (hg : GatheredRep nodes h g a (readsAdd rs (πs.take i.val)) any)
    (few : rs.length + πs.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, try_read_places_loop (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) g v state i = ok (.Ok (),dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        try_read_places_loop directIds
          (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place) g v () i =
            ok (.Ok (),dst,())) ∨
      ∃ reason discarded, try_read_places_loop (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) g v state i =
        ok (.Err reason,discarded,next) ∧ GrowthStop m (prior ++ writes) reason := by
  refine b.gather_prefix slots width here paid hn hw hp g i hg ?_ room cells start bytes
  intro k lt
  have count := length_readsAdd rs (πs.take k)
  rw [List.length_take] at count
  omega

theorem MergeHost.gather_reads {state : M} {prior : List Event} (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    {g : Gathered} (hg : GatheredRep nodes h g a rs any)
    (few : rs.length + πs.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      try_read_places (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) g v state ⦃ r =>
        r.2.2 = next ∧ match r.1 with
        | .Ok _ => live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
            GatheredRep nodes h r.2.1 a (readsAdd rs πs) any ∧ r.2.1.rep = g.rep
        | .Err reason => reason = .Refused ∧ GrowthStop m (prior ++ writes) reason ∧
            ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
              m.grants (prior ++ before) bytes = false ⦄ := by
  obtain ⟨writes,space,next,run⟩ :=
    b.gather_loop (rs := rs) (a := a) (any := any) slots width here paid hn hw hp g 0#usize
      (by simpa [readsAdd] using hg) few room cells start bytes
  refine ⟨_,space,next,?_⟩
  unfold try_read_places
  rcases run with ⟨dst,checked,active,paid',ordinary⟩ | ⟨reason,discarded,checked,stop⟩
  · have post := QueryLists.try_read_places_spec hn hw hp hg (by omega)
    rw [try_read_places,ordinary,spec_ok] at post
    obtain ⟨_,eq,rep,kept⟩ := post
    cases eq
    rw [checked,spec_ok]
    exact ⟨rfl,active,paid',rep,kept⟩
  · obtain ⟨refused,witness⟩ := stop.denied paid space
    rw [checked,spec_ok]
    exact ⟨rfl,refused,stop,witness⟩

end Lemma.Ir.Execution
