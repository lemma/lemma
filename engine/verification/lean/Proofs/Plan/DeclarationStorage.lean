module
public import Proofs.Plan.FixedIndex
public import Proofs.Plan.RoomStorage
public import Proofs.Encode.New
public import Proofs.Table.Build

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open TableSpec HeapSpec

variable {rp : ir.program.Program} {P : Program}

theorem declaration_count (prog : ProgramRep rp P) (fit : P.Fits) :
    eval.context.declaration_count rp ⦃ r => r.val = P.memberCount ⦄ := by
  let size := fun D : ir.program.Definition => D.members.val.length
  have count : (rp.definitions.val.map size).sum = P.memberCount :=
    Encode.sum_forall₂_length (f := size) (g := fun D : Definition => D.members.length)
      (fun _ _ h => h.1.length_eq) prog.1
  have room := Encode.members_room prog fit
  unfold eval.context.declaration_count eval.context.declaration_count_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => rp.definitions.val.length - q.2.val)
    (inv := fun q => q.1.val = ((rp.definitions.val.take q.2.val).map size).sum)
  · rintro ⟨total,d⟩ eq
    dsimp only at eq ⊢
    unfold eval.context.declaration_count_loop.body
    by_cases active : d < alloc.vec.Vec.len rp.definitions
    · have lt := (vec_len_lt _ _).mp active
      have atD := List.getElem?_eq_getElem lt
      have prefixSum := sum_take_succ _ size atD
      have le := sum_take_le rp.definitions.val size (d.val + 1)
      have bound : total.val + rp.definitions.val[d.val].members.val.length ≤ Usize.max := by
        change (rp.definitions.val.map size).sum + 1 ≤ Usize.max at room
        rw [prefixSum,← eq] at le
        exact le.trans (by omega)
      simp only [active,↓reduceIte,vec_index_ok atD,bind_ok]
      step as ⟨next,hnext⟩
      step as ⟨j,hj⟩
      rw [hj,prefixSum,← eq]
      exact ⟨by simpa [size] using hnext,by omega⟩
    · have le : rp.definitions.val.length ≤ d.val := by scalar_tac
      rw [List.take_of_length_le le,count] at eq
      simp [active,eq]
  · simp

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event} {word entry : Usize}

/-- The checked table and the ordinary table give the same first declaration
for each label. The reserved index accommodates every insertion without growth. -/
theorem declaration_storage (physical : CountingHost host m live word entry)
    (here : live state prior) (passed : Passed m prior)
    (prog : ProgramRep rp P) (fit : P.Fits) :
    ∃ n start table, eval.context.declaration_count rp = ok n ∧ n.val = P.memberCount ∧
      Supplied m live (prior ++ indexEvents P.memberCount word.val entry.val)
        (eval.table.KeyTable.try_empty host n state) start ∧
      eval.context.index_declarations rp start = ok table ∧
      KeyTableRep table (onTwo (memberAt rp)) ∧ FixedPrefix P.memberCount P.memberCount table := by
  obtain ⟨n,run,hsize⟩ := spec_imp_exists (declaration_count prog fit)
  have room : 64 * n.val ≤ Usize.max := by
    have space := fit.1
    rw [wordLimit_usize] at space
    unfold Program.size at space
    omega
  obtain ⟨count,slots,hc,_,_,zeros,u,status⟩ := empty_index physical here passed n room
  let start : eval.table.KeyTable := ⟨alloc.vec.Vec.new eval.table.KeyEntry,slots⟩
  have wf : WfKeyTable start := by
    refine (wfKeyTable_iff _).mpr ⟨by simp [start,keysOf], ?_, ?_⟩
    · simp [start,zeros,hc]
    · simp only [start,zeros]
      exact slotsOf_replicate _ _
  have rep : KeyTableRep start (fun _ _ _ => none) := ⟨wf,fun a b c => by simp [keyGet,start]⟩
  obtain ⟨table,built,valid⟩ := spec_imp_exists
    (index_declarations_spec rp start rep rfl (Encode.members_room prog fit))
  refine ⟨n,start,table,run,hsize,?_,built,valid,?_⟩
  · rw [← hsize]
    refine ⟨u,?_⟩
    rcases status with ⟨okRun,⟨alive,_⟩,good⟩ | refusal
    · exact .inl ⟨okRun,alive,good⟩
    · exact .inr refusal
  · have countEq : (rp.definitions.val.map fun D => D.members.val.length).sum = P.memberCount :=
      Encode.sum_forall₂_length (f := fun D : ir.program.Definition => D.members.val.length)
        (g := fun D : Definition => D.members.length) (fun _ _ h => h.1.length_eq) prog.1
    have reserve : FixedPrefix P.memberCount 0 start := ⟨wf,by simp [start],by simp [start,zeros,hc,hsize]⟩
    have ready : eval.context.index_declarations rp start ⦃ t =>
        FixedPrefix P.memberCount P.memberCount t ⦄ :=
      fixed_outer rp.definitions (fun D => D.members) (fun d m => (d,m.label,0#usize))
        reserve countEq (by omega)
    rw [built,spec_ok] at ready
    exact ready

end Lemma.Link.PlanRoom
