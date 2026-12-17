module
public import Specification.Ir.Request

@[expose] public section

namespace Lemma.Ir
open Classical

/-- An accepted request has finitely many keys. -/
theorem Ctx.Intake.finite {c : Ctx} {N : Nat} (h : c.Intake N) : {k | c.req k ≠ none}.Finite := by
  obtain ⟨ks, hks, -⟩ := h.2.2
  exact ks.finite_toSet.subset fun k (hk : c.req k ≠ none) => hks k hk

/-- Finite requests are exactly the union of the bounded intakes. The
witness is local to the data, with no bound shared between requests. -/
theorem finiteIntake_iff {c : Ctx} : c.FiniteIntake ↔ ∃ n, c.Intake n := by
  constructor
  · intro h
    let ks := h.finite.toFinset
    refine ⟨ks.sum (fun k => ((c.req k).map ReqVal.weight).getD 0), h.legal,
      fun k q l j rest hk => h.made k hk q l j rest, ks, ?_, le_rfl⟩
    exact fun k hk => h.finite.mem_toFinset.mpr hk
  · rintro ⟨n,h⟩
    exact ⟨h.1, fun k hk q l j rest => h.2.1 k q l j rest hk, h.finite⟩

end Lemma.Ir
