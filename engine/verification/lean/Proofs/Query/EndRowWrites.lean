module
public import Proofs.Query.ListPayment

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists Lemma.Link.WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry cell header stride : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {a : lists.At} {w : Late.World}
    {seen rs : List Place} {R : Place → ARec} {v : Usize} {x : Value} {ρ : Place}
    {g : Gathered} {C : ARep} {any : Bool} {S : Outcome → Prop}

set_option maxHeartbeats 1400000 in
theorem MergeHost.checked_end_row (b : MergeHost host m live word entry)
    (rows : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    (given : ReadRepsRep nodes h a.look.reps seen R)
    (valid : ∀ π ∈ seen, Late.ARec.Rep w π (R π))
    (list : PlaceRep nodes h a.rho ρ) (value : ValueRep nodes h v.val x)
    (like : x.IsListLike) (hg : GatheredRep nodes h g C rs any) (hc : Exact (Clo S) C)
    (room : bound + 2 ≤ Usize.max) (space : 6 * (h.cells.val.length + 2) ≤ bound)
    (few : rs.length + 2 ≤ bound) (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 8 < 2 ^ (m.bits - 1)) (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (first : Bool) :
    lists.end_of (Lemma.eval.cells.RowBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) h a v first g state ⦃
      ListEnded m live prior (fun r => endRow h a v first g = ok r) ⦄ := by
  classical
  obtain ⟨ts,hts⟩ := like
  obtain ⟨n,len,hnv⟩ := spec_imp_exists (length_spec (nodes := nodes) v value hts)
  unfold lists.end_of endRow
  simp only [len,bind_ok]
  by_cases zero : n = 0#usize
  · simp only [zero,↓reduceIte,spec_ok]
    exact ListEnded.now here paid rfl
  have pos : 0 < ts.length := by
    by_contra! h0
    exact zero (UScalar.eq_of_val_eq (by simp; omega))
  obtain ⟨last,sub,hlast⟩ := usize_sub_ok (x := n) (y := 1#usize) (by simp; omega)
  let k := if first then 0#usize else last
  have lt : k.val < ts.length := by
    simp at hlast
    unfold k
    split
    · simpa using pos
    · omega
  obtain ⟨⟨t,h1⟩,pick,grow,thunk⟩ := spec_imp_exists
    (element_spec h v k x ts hw (by omega) value hts lt)
  dsimp only at grow thunk
  have held : h1.cells.val.length ≤ h.cells.val.length + 2 := grow.2.2.1
  have start : 16 * 8 < 2 ^ (m.bits - 1) := Nat.lt_of_le_of_lt (by decide) items
  obtain ⟨xs,events,next,run⟩ := rows.element (length := 0) (bound := bound)
    width here paid hw (by omega) (by omega) value hts lt pick
  have ax := events.layout cells (by rw [Nat.max_zero]; exact items)
  have picked : (if first then 0#usize else last) = k := rfl
  rcases run with ⟨call,active,grants⟩ | ⟨reason,partialHeap,failed,_,_,stop⟩
  case inr =>
    cases first <;> simp only [Bool.false_eq_true,↓reduceIte] at picked <;>
      simp only [zero,↓reduceIte,Bool.false_eq_true,sub,bind_ok] <;> simp only [bind_ok,picked,failed,uncurry,
        lists.allocated,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok] <;>
      exact ListEnded.refused ax paid stop
  have given1 := readRepsRep_mono grow.1 given
  have hg1 := gatheredRep_mono grow.1 hg
  have rho := placeRep_mono (nodesMono_refl _) grow.1 list
  obtain ⟨ys,record,s,action⟩ := b.checked_force width active grants hn grow.2.1
    (look := a.look) given1 (fun π hp => Nat.le_trans (given_size given1 π hp) (by omega))
    (by omega) (by omega) room (t := t) thunk
  have ay := record.layout cells start
  cases first <;> simp only [Bool.false_eq_true,↓reduceIte] at picked <;>
    simp only [zero,↓reduceIte,Bool.false_eq_true,sub,bind_ok] <;> simp only [bind_ok,picked,pick,call,uncurry,
      lists.allocated,QueryWorld.branch_ok']
  all_goals
    refine spec_mono ?_ (fun _ done => ListEnded.prepend (xs := xs) done ax paid)
    rcases action with ⟨r,execute,live1,pass1,direct⟩ | ⟨reason,execute,stop⟩
    case inr =>
      simp only [execute,uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
      exact ListEnded.refused ay grants stop
    refine spec_mono ?_ (fun _ done => ListEnded.prepend (xs := ys) done ay grants)
    simp only [execute,uncurry,bind_ok,endForce,directForce,direct]
    rcases r with (_|reason)
    case Err =>
      simp only [QueryWorld.branch_err',QueryWorld.from_residual_err',bind_ok,spec_ok]
      exact ListEnded.now live1 pass1 rfl
    rename_i out
    simp only [QueryWorld.branch_ok',bind_ok]
    rcases out with _ | ⟨rep,source⟩
    case none =>
      rw [spec_ok]
      exact ListEnded.now live1 pass1 rfl
    obtain ⟨B,X,hr,hB,π,hπ⟩ := forced_value hn grow.2.1 (look := a.look) given1 valid
      (t := t) thunk (by omega) direct
    have cap : C.size + B.size ≤ bound := by
      have sizeC := repRep_size hg1.1
      have := repRep_size hr
      omega
    refine GatherResult.then_list (h := h1)
      (b.gather_rep width live1 pass1 hg1 hr cap room cells start) pass1 ?_ ?_
    · intros
      simp only [uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err']
    intro g1 firstState firstEvents live2 pass2 join
    have joinSpec := gathered_join_rep_spec grow.2.1 hg1 hr (by omega) hc hB
    rw [join,spec_ok] at joinSpec
    obtain ⟨_,hg2,_,_⟩ := joinSpec
    simp only [join,uncurry,bind_ok,QueryWorld.branch_ok']
    refine GatherResult.then_list (h := h1)
      (b.gather_read slots width live2 pass2 hn grow.2.1 hg2 rho (by omega) room cells start bytes)
      pass2 ?_ ?_
    · intros
      simp only [uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err']
    intro g2 readState readEvents live3 pass3 read
    simp only [read,uncurry,bind_ok,QueryWorld.branch_ok']
    cases source with
    | none =>
      rw [spec_ok]
      exact ListEnded.now live3 pass3 rfl
    | some p =>
      cases π with
      | none => exact False.elim hπ
      | some loc =>
        have readSpec := gathered_read_spec hn grow.2.1 hg2 rho (by omega)
        rw [read,spec_ok] at readSpec
        refine GatherResult.then_list (h := h1)
          (b.gather_read slots width live3 pass3 hn grow.2.1 readSpec.1 (π := loc) (p := p) hπ
            (by have := len_ifAdd ρ rs; omega) room cells start bytes) pass3 ?_ ?_
        · intros
          simp only [uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err']
        intro g3 lastState lastEvents live4 pass4 lastRead
        simp only [lastRead,uncurry,bind_ok,QueryWorld.branch_ok',spec_ok]
        exact ListEnded.now live4 pass4 rfl

end Lemma.Ir.Execution
