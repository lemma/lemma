module
public import Proofs.Machine.EvaluationSpace
public import Proofs.Query.WorkCaps
public import Proofs.QueryCleanEntry
public import Proofs.QueryFamilyBase
public import Proofs.Machine.TypedFacts

@[expose] public section

namespace Lemma.Ir.Execution

open Lemma.Machine Lemma.Link

/-- Only written expressions and the synthetic single-read unit sizes
can contribute a payload. -/
noncomputable def programPayload (P : Program) : Nat :=
  max 16 (sSup (exprPayload '' {x | P.HasExpr x}))

private theorem maximum {E : List Entry} {f : Entry → Nat} {b : Nat}
    (cap : ∀ e ∈ E, f e ≤ b) : maxOf (E.map f) ≤ b := by
  induction E with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    exact max_le (cap e (List.mem_cons_self ..))
      (ih fun a ha => cap a (List.mem_cons_of_mem _ ha))

private theorem shape_work {c : Ctx} {E : List Entry} {e : Entry}
    (mem : e ∈ E) : shapeCost e.place ≤ machineWork c E := by
  have shape := le_maxOf_map (f := fun a : Entry => shapeCost a.place) mem
  have count := List.length_pos_of_mem mem
  have rate := Nat.le_mul_of_pos_right (entryRate c E) count
  unfold entryRate at rate
  unfold machineWork Lemma.Machine.answerWork entryRate
  omega

/-- The answer contributes no unpriced vector widths. Program arity,
payload and the existing work bound suffice for all operators. -/
noncomputable def programStepBytes (P : Program) (work : Nat) : Nat :=
  byteLimit (programPayload P) (max work P.mostParts) work

theorem programStepBytes_sufficient {c : Ctx} {E : List Entry} {work : Nat}
    (setup : Setup c c.ann) (law : TotalLaw c E) (cost : machineWork c E ≤ work) :
    stepBytes E work ≤ programStepBytes c.prog work := by
  have source : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ u v, e.place.expr = .sizeOf u v := by
    intro e mem
    have good := (CleanEntry.entry_round setup law (O := fun _ _ => False)
        (E := fun _ _ => False) mem).1
    obtain ⟨d,Γ,ann,typed⟩ := QueryDepthW.Family.good_placeTyW good
    exact Lemma.Machine.occ_hasExpr typed.1
  have width : maxOf (E.map entryWidth) ≤ max work c.prog.mostParts := by
    refine maximum fun e h => max_le_max ((shape_work h).trans cost) ?_
    rcases source e h with written | ⟨u,v,eq⟩
    · exact Program.parts_le written
    · rw [eq]; simp [Expr.parts]
  have payload : maxOf (E.map entryPayload) ≤ programPayload c.prog := by
    refine maximum fun e h => ?_
    unfold entryPayload programPayload
    rcases source e h with written | ⟨u,v,eq⟩
    · exact le_max_of_le_right (le_csSup ((Works.exprs_finite c.prog).image exprPayload).bddAbove
        ⟨_,written,rfl⟩)
    · rw [eq]
      exact le_max_of_le_left (by simp [exprPayload,literalWords,forwardLimit,strictArity,junctionLength])
  exact max_le_max payload (max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_left width _) _)))))

end Lemma.Ir.Execution

namespace Lemma.Machine

open Lemma.Ir Lemma.Ir.Execution Lemma.Link Lemma.Link.PlanRoom

theorem TotalRoom.of_program {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {c : Ctx} {E : List Entry} {heap : eval.heap.Heap}
    (setup : Setup c c.ann) (law : TotalLaw c E) (initial : InitialHeap c heap)
    (bytes : programStepBytes c.prog (machineWork c E) < 2 ^ (m.bits - 1))
    (stride : ∀ {s prior state stack events} {b : Buffer},
      StackHistory host (m.after prior) s true state stack events →
      b.At host state stack.items stack.top (m.after prior) events → b.stride.val ≤ 24) :
    TotalRoom host m c E (workFromCells c E heap.cells.val.length) := by
  refine TotalRoom.of_stepBytes ?_ stride
  rw [workFromCells_initial E initial]
  exact lt_of_le_of_lt (programStepBytes_sufficient setup law le_rfl) bytes

end Lemma.Machine
