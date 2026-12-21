module
public import Proofs.Plan.MeasuresLookupSize
public import Proofs.Plan.MeasuresShape

/-! The lookups and the shape decision of `engine/src/core/plan/measures.rs` as the other
packages use them (proved in `Proofs/Plan/MeasuresLookup*.lean` and `Proofs/Plan/MeasuresShape*.lean`):
`has_const_size`, `same_const_size`, `shape_ok`, and `program_root_ok` of `plan/premises.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem shape_ok_proof (rp : ir.program.Program) (P : Program) (hrep : ProgramRep rp P)
    {members : eval.table.KeyTable} (ht : KeyTableRep members (onTwo (memberAt rp)))
    (d : Usize) (dl : Nat) (hd : NatRep d dl) :
    ∃ b, plan.measures.shape_ok members rp d = .ok b ∧
      (b = true ↔ ∀ D, P.definitions[dl]? = some D → P.ShapeOk D) := by
  obtain ⟨b, hb, h⟩ := spec_imp_exists (shape_ok_spec rp P hrep ht d)
  exact ⟨b, hb, by rw [← hd.1]; exact h⟩

theorem program_root_ok_proof (rp : ir.program.Program) (P : Program) (hrep : ProgramRep rp P) :
    ∃ b, plan.premises.program_root_ok rp = .ok b ∧ (b = true ↔ P.root < P.definitions.length) := by
  have hlen : rp.definitions.val.length = P.definitions.length := hrep.1.length_eq
  refine ⟨decide (rp.root < alloc.vec.Vec.len rp.definitions), ?_, ?_⟩
  · simp [plan.premises.program_root_ok]
  · simp only [decide_eq_true_eq, UScalar.lt_equiv]
    rw [hrep.2.2.1.1]
    simp [hlen]

end Lemma.Link.Meas
