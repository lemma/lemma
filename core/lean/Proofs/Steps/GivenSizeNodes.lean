module
public import Proofs.Steps.GivenReadsSpecs
public import Proofs.Steps.GivenContext

/-! Package F2: `SizeNodes` (`Specification/Link/Reads.lean`) from the fourth conjunct of
`ProgramRep` (`SizeNodesRust`, `Specification/Link/Static.lean`): every table row of the program
has its `sizeOf` expression in the table of the program. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem sizeNodes_of_program {ctx : eval.context.Ctx} {c : Ctx}
    (hP : ProgramRep ctx.program c.prog) : SizeNodes ctx c := by
  intro dd D m u e hD hs
  have hDmem : D ∈ c.prog.definitions := List.mem_of_getElem? hD
  unfold Definition.size at hs
  cases hft : D.tables.find? (fun t => decide (t.measure = m)) with
  | none => simp [hft] at hs
  | some tl =>
    rw [hft] at hs
    simp only [Option.bind_some] at hs
    cases hfr : tl.rows.find? (fun r => decide (r.name = u)) with
    | none => simp [hfr] at hs
    | some rl =>
      have hm := List.find?_some hft
      have hn := List.find?_some hfr
      simp only [decide_eq_true_eq] at hm hn
      obtain ⟨i, hi⟩ := hP.2.2.2 D hDmem tl (List.mem_of_find?_eq_some hft) rl
        (List.mem_of_find?_eq_some hfr)
      rw [hm, hn] at hi
      cases hi with
      | sizeOf h hmr hur => exact ⟨_, _, _, h, hmr, hur⟩

end Lemma.Link
