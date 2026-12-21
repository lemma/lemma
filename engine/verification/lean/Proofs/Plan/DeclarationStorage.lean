module
public import Proofs.Plan.ReportIndexes
public import Proofs.Plan.FixedIndex
public import Proofs.Plan.RoomStorage
public import Proofs.Encode.New
public import Proofs.Table.Build

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open TableSpec HeapSpec

variable {rp : ir.program.Program} {P : Program}

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event} {word entry : Usize}

/-- After a successful reservation the capacity covers every prefix.
Both constructors have the same slots, including the empty sentinel. -/
theorem counted_index (physical : CountingHost host m live word entry)
    (here : live state prior) (passed : Passed m prior)
    (n : Usize) (room : 64 * n.val ≤ Usize.max) :
    ∃ start, eval.table.KeyTable.sized n = ok start ∧
      KeyTableRep start (fun _ _ _ => none) ∧ FixedPrefix n.val 0 start ∧
      Supplied m live (prior ++ indexEvents n.val word.val entry.val)
        (eval.table.KeyTable.try_empty host n state) start := by
  obtain ⟨count,slots,hc,_,_,zeros,u,status⟩ := empty_index physical here passed n room
  let start : eval.table.KeyTable := ⟨alloc.vec.Vec.new eval.table.KeyEntry,slots⟩
  have wf : WfKeyTable start := by
    refine (wfKeyTable_iff _).mpr ⟨by simp [start,keysOf], ?_, ?_⟩
    · simp [start,zeros,hc]
    · simp only [start,zeros]
      exact slotsOf_replicate _ _
  have rep : KeyTableRep start (fun _ _ _ => none) := ⟨wf,fun a b c => by simp [keyGet,start]⟩
  refine ⟨start,sized_of_slots n room slots (by rw [zeros,hc]),rep,
    ⟨wf,by simp [start],by simp [start,zeros,hc]⟩,u,?_⟩
  rcases status with ⟨okRun,⟨alive,_⟩,good⟩ | refusal
  · exact .inl ⟨okRun,alive,good⟩
  · exact .inr refusal

/-- The checked table and the ordinary table give the same first declaration
for each label. The reserved index accommodates every insertion without growth. -/
theorem declaration_storage (physical : CountingHost host m live word entry)
    (here : live state prior) (passed : Passed m prior)
    (prog : ProgramRep rp P) (fit : P.Fits) :
    ∃ n start table, eval.context.declaration_count rp = ok n ∧ n.val = P.memberCount ∧
      Supplied m live (prior ++ indexEvents P.memberCount word.val entry.val)
        (eval.table.KeyTable.try_empty host n state) start ∧
      eval.context.index_declarations rp start = ok table ∧
      eval.table.KeyTable.sized n = ok start ∧
      KeyTableRep table (onTwo (memberAt rp)) ∧ FixedPrefix P.memberCount P.memberCount table := by
  obtain ⟨n,run,hsize⟩ := spec_imp_exists (declaration_count prog fit)
  have room : 64 * n.val ≤ Usize.max := by
    have space := fit.1
    rw [wordLimit_usize] at space
    unfold Program.size at space
    omega
  obtain ⟨start,sized,rep,reserve,status⟩ := counted_index physical here passed n room
  have empty : start.entries.val.length = 0 := Nat.eq_zero_of_le_zero reserve.2.1
  obtain ⟨table,built,valid⟩ := spec_imp_exists
    (index_declarations_spec rp start rep empty (Encode.members_room prog fit))
  refine ⟨n,start,table,run,hsize,?_,built,sized,valid,?_⟩
  · rwa [← hsize]
  · have countEq : (rp.definitions.val.map fun D => D.members.val.length).sum = P.memberCount :=
      Encode.sum_forall₂_length (f := fun D : ir.program.Definition => D.members.val.length)
        (g := fun D : Definition => D.members.length) (fun _ _ h => h.1.length_eq) prog.1
    rw [hsize] at reserve
    have ready : eval.context.index_declarations rp start ⦃ t =>
        FixedPrefix P.memberCount P.memberCount t ⦄ :=
      fixed_outer rp.definitions (fun D => D.members) (fun d m => (d,m.label,0#usize))
        reserve countEq (by omega)
    rw [built,spec_ok] at ready
    exact ready

end Lemma.Link.PlanRoom
