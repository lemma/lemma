module
public import Proofs.Query.EndRowWrites
public import Proofs.Query.RustLists1End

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

theorem end_reads_length (ρ : Place) (R : Place → ARec) (first : Bool) (vs : List Value)
    (n : Nat) : (EReadsL ρ R first vs n).length ≤ 2 * n := by
  induction n with
  | zero => simp [EReadsL]
  | succ n ih =>
    rw [EReadsL,List.length_append]
    cases (vs[n]?).bind (endT first) with
    | none => simp; omega
    | some t =>
      simp only
      split
      · cases t <;> simp [Thunk.reads] <;> omega
      · simp; omega

/-- Each iteration spends only the suffix after the previous row. The same
    invariant covers a pending element, an exhausted index and the last row. -/
theorem MergeHost.checked_ends (b : MergeHost host m live word entry)
    (rows : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (small : CellsSmall h)
    (given : ReadRepsRep nodes h a.look.reps seen R)
    (valid : ∀ π ∈ seen, Late.ARec.Rep w π (R π))
    (list : PlaceRep nodes h a.rho ρ) (first : Bool) {input : Slice Usize} {vs : List Value}
    (values : List.Forall₂ (fun (i : Usize) x => ValueRep nodes h i.val x) input.val vs)
    (like : ∀ v ∈ vs, v.IsListLike)
    (hg : GatheredRep nodes h g C rs any) (hc : Exact (Clo S) C)
    (room : bound + 2 ≤ Usize.max) (space : 6 * (h.cells.val.length + 2 * vs.length) ≤ bound)
    (few : rs.length + 2 * vs.length ≤ bound) (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 8 < 2 ^ (m.bits - 1)) (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    lists.ends_of (Lemma.eval.cells.RowBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) h a input first g state ⦃
      ListEnded m live prior (fun r =>
        lists.ends_of Lemma.Link.Lists.directRows directIds
          (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place)
          h a input first g () = ok (r.1,r.2.1,r.2.2,()) ∧
        EndsPost nodes h w seen R ρ first vs rs S r) ⦄ := by
  let active := fun t => ∃ xs, Addressable m.bits xs ∧ live t (prior ++ xs) ∧ Passed m (prior ++ xs)
  let denied := fun reason => ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason
  have start : active state := ⟨[], by simp [Addressable], by simpa using here, by simpa using paid⟩
  refine spec_mono (ends_with_storage (active := active) (denied := denied) («at» := a)
    (S := S) start hn hw small given valid list first values like hg hc ?_) ?_
  · rintro h1 g1 t n i v C1 any1 ⟨xs,ax,atRow,paidRow⟩ lt keep size _ _ val isList rep exactC
    have length := length_readsAdd rs (EReadsL ρ R first vs n)
    have count := end_reads_length ρ R first vs n
    refine spec_mono (b.checked_end_row rows slots width atRow paidRow hn keep.2.1
      (a := a) (readRepsRep_mono keep.1 given) valid
      (placeRep_mono (nodesMono_refl _) keep.1 list) (v := i) val isList rep exactC room
      (by omega) (by omega) cells items bytes first) ?_
    intro r result
    obtain ⟨ys,ay,⟨live1,paid1,step⟩ | ⟨reason,eq,stop,_⟩⟩ := result.prepend ax paid
    · exact .inl ⟨⟨ys,ay,live1,paid1⟩,step⟩
    · exact .inr ⟨reason,eq,ys,ay,stop⟩
  · rintro r (⟨⟨xs,ax,active1,paid1⟩,post⟩ | ⟨reason,eq,xs,ax,stop⟩)
    · exact ⟨xs,ax,.inl ⟨active1,paid1,post⟩⟩
    · exact ⟨xs,ax,.inr ⟨reason,eq,stop,stop.denied paid ax⟩⟩

end Lemma.Ir.Execution
