module
public import Proofs.Query.GraphRowIndex

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir QueryTable HeapSpec

variable {g : eval.query.graph.KeyGraph} {rows : List (alloc.vec.Vec Usize)}
    {row : alloc.vec.Vec Usize} {dense : Option eval.query.table.IdSet}
    {x : Usize} {s : eval.heap.Seg} {sx : Segment}

theorem candidates_spec (index : RowIndex g rows dense) (get : rows[x.val]? = some row)
    (seg : SegRep s sx) :
    ∃ selected : alloc.vec.Vec Usize,
      eval.query.graph.KeyGraph.candidates row.deref dense x s = ok selected.deref ∧
        Candidates g row.val selected.val sx := by
  unfold eval.query.graph.KeyGraph.candidates
  cases dense
  case none => exact ⟨row,rfl,Candidates.full ..⟩
  case some flags =>
    obtain ⟨ids,rep,valid⟩ := index
    obtain ⟨b,call,rfl⟩ := spec_imp_exists (idSet_contains_spec rep x)
    by_cases hit : x.val ∈ ids
    case neg =>
      refine ⟨row,?_,Candidates.full ..⟩
      simp [call,hit]
    have pos := valid x.val hit row get
    simp only [call,hit,decide_true,bind_ok,↓reduceIte]
    cases s <;> cases sx <;> try contradiction
    case Label.label | Application.application =>
      exact ⟨alloc.vec.Vec.new _,rfl,pos.skip (by simp)⟩
    case Position.position p n =>
      obtain ⟨rfl,_⟩ := seg
      by_cases good : 0#usize < p ∧ p ≤ Slice.len row.deref
      · have ⟨lo,hi⟩ := good
        simp only [lo,hi,↓reduceIte]
        have hl : 0 < p.val := by scalar_tac
        have hr : p.val ≤ row.val.length := by simpa [deref_val] using hi
        have one : p.val - 1 + 1 = p.val := by omega
        suffices eval.query.graph.KeyGraph.candidates row.deref (some flags) x (.Position p)
            ⦃ r => Candidates g row.val r.val (.position p.val) ⦄ by
          obtain ⟨t,run,h⟩ := spec_imp_exists this
          simp only [eval.query.graph.KeyGraph.candidates,call,hit,decide_true,lo,hi,↓reduceIte,bind_ok] at run
          exact ⟨⟨t⟩,by rw [run]; congr 1; apply Slice.ext; simp [alloc.vec.Vec.val],h⟩
        simp only [eval.query.graph.KeyGraph.candidates,call,hit,decide_true,lo,hi,↓reduceIte,bind_ok]
        step as ⟨k,hk⟩
        step as ⟨t,ht,_⟩
        rw [ht,List.slice,deref_val,hk,show p.val - (p.val - 1) = 1 by omega]
        simpa only [one] using pos.choose (p.val - 1)
      refine ⟨alloc.vec.Vec.new _,?_,pos.skip ?_⟩
      · by_cases lo : 0#usize < p
        · have hi : ¬ p ≤ Slice.len row.deref := fun h => good ⟨lo,h⟩
          simp only [lo,hi,↓reduceIte]; rfl
        · simp only [lo,↓reduceIte]; rfl
      · intro k hk he eq
        cases eq
        exact good ⟨by scalar_tac,by simpa [deref_val] using he⟩

end Lemma.Link.QueryGraph
