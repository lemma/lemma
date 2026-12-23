module
public import Proofs.Query.DecisionUnion
public import Proofs.Query.RustRecord

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable Lemma.eval.query.table

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}

/-- Each component is copied in order. A denial leaves the history of the
preceding components intact and prevents the later components from starting. -/
theorem MergeHost.parts_copy (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (p : Parts) (lists : p.lists.items.val.length ≤ bound)
    (insts : p.insts.items.val.length ≤ bound) (other : p.other.items.val.length ≤ bound)
    (room : bound + 2 ≤ Usize.max) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ dst, Parts.try_copy (table.IndexBuffer.Blanket host) p state = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        Parts.try_copy directIds p () = ok (.Ok dst,())) ∨
      ∃ reason, Parts.try_copy (table.IndexBuffer.Blanket host) p state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨xs,cx,s,⟨a,ca,sa,pa,da⟩ | ⟨reason,ca,stop⟩⟩ :=
    b.decision_copy width here paid p.lists lists room
  case inr =>
    refine ⟨_,cx,s,.inr ⟨reason,?_,stop⟩⟩
    simp [Parts.try_copy,ca,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨ys,cy,t,⟨i,ci,si,pi,di⟩ | ⟨reason,ci,stop⟩⟩ :=
    b.decision_copy width sa pa p.insts insts room
  case inr =>
    refine ⟨_,.append cx cy,t,.inr ⟨reason,?_,by rwa [← List.append_assoc]⟩⟩
    simp [Parts.try_copy,ca,ci,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨zs,cz,u,res⟩ := b.decision_copy width si pi p.other other room
  refine ⟨_,.append (.append cx cy) cz,u,?_⟩
  rw [← List.append_assoc,← List.append_assoc]
  rcases res with ⟨o,co,so,po,doo⟩ | ⟨reason,co,stop⟩
  · refine .inl ⟨⟨a,i,o⟩,?_,so,po,?_⟩ <;>
      simp only [Parts.try_copy,ca,ci,co,da,di,doo,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
  · refine .inr ⟨reason,?_,stop⟩
    simp [Parts.try_copy,ca,ci,co,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

variable {nodes : List ir.program.Node} {h : heap.Heap}

theorem represented_parts_lengths {p : Parts} {q : AParts} (rep : PartsRep nodes h p q)
    (size : q.size ≤ bound) :
    p.lists.items.val.length ≤ bound ∧ p.insts.items.val.length ≤ bound ∧
      p.other.items.val.length ≤ bound := by
  obtain ⟨⟨ls,hl,fl⟩,⟨ins,hi,fi⟩,⟨os,ho,fo⟩⟩ := rep
  have l := fl.length_eq
  have i := fi.length_eq
  have o := fo.length_eq
  rw [← hl.1,List.length_map] at l
  rw [← hi.1,List.length_map] at i
  rw [← ho.1,List.length_map] at o
  unfold AParts.size at size
  omega

theorem MergeHost.replica (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {r : Rep} {a : ARep} (rep : RepRep nodes h r a)
    (count : a.size ≤ bound) (room : bound + 2 ≤ Usize.max) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ dst, Rep.try_copy (table.IndexBuffer.Blanket host) r state = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        Rep.try_copy directIds r () = ok (.Ok dst,())) ∨
      ∃ reason, Rep.try_copy (table.IndexBuffer.Blanket host) r state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  cases r with
  | Single v => exact ⟨[],.empty,state,.inl ⟨.Single v,rfl,by simpa using here,by simpa using paid,rfl⟩⟩
  | Top p | Plain _ p =>
    have lengths : p.lists.items.val.length ≤ bound ∧ p.insts.items.val.length ≤ bound ∧
        p.other.items.val.length ≤ bound := by
      first
      | obtain ⟨q,rfl,hq⟩ := repRep_top rep
        exact represented_parts_lengths hq count
      | obtain ⟨q,rfl,hq⟩ := repRep_plain rep
        exact represented_parts_lengths hq count
    obtain ⟨writes,bill,next,res⟩ :=
      b.parts_copy width here paid p lengths.1 lengths.2.1 lengths.2.2 room
    refine ⟨_,bill,next,?_⟩
    rcases res with ⟨d,call,alive,pass,ordinary⟩ | ⟨reason,call,stop⟩
    · simp only [Rep.try_copy,call,ordinary,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      exact .inl ⟨_,rfl,alive,pass,rfl⟩
    · refine .inr ⟨reason,?_,stop⟩
      simp [Rep.try_copy,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

end Lemma.Ir.Execution
