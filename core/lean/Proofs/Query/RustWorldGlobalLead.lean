module
public import Proofs.Query.RustWorldGlobalChild
public import Proofs.QueryClosureWalk

/-! Part C9d of goal 5: the instances that the pruned global walk visits are on the way to a unit
that the shape of the member names (the premise `hnamed` of `canonical_child_spec`). The walk goes
only into definitions that lead to a unit of `nameable_units` (`leads_to_units`, Lean
`Closure.Leads` of `Closure.OpenUnits`), and `nameable_units` gives units only when an amount of the
shape of the member exists (`Closure.Gate`). Then a unit below the site is named by a value of the
shape (`named_of_leads`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Closure
open Lemma.Ir.Hnf (amountElemDim amountDim)

variable {w : World} {d l : Nat}

/-- A value of the shape of a type of amounts names what an amount of its dimension names: the
amount itself, a range of it to itself, or a list of these. -/
theorem amount_names {T : Ty} {dim : Dimension} (hT : amountDim T = some dim) {n : ℚ}
    {fs : List (Key × Nat × Nat × Int)} {f : Key × Nat × Nat × Int}
    (hsh : Shape w.ctx d l (.elem (.measure (.dimension dim))) (.amount n fs))
    (hf : ReqVal.Names (.amount n fs) f) : ∃ rv, Shape w.ctx d l T rv ∧ rv.Names f := by
  have elem : ∀ e : Elem, amountElemDim e = some dim →
      ∃ rv, Shape w.ctx d l (.elem e) rv ∧ rv.Names f ∧ e.NoInstance := by
    intro e he
    rcases e with _ | _ | _ | ⟨_ | dm⟩ | ⟨_ | ⟨_ | dm⟩⟩ | _ | _ <;>
      simp only [amountElemDim, reduceCtorEq, Option.some.injEq] at he
    · subst he
      exact ⟨_, hsh, hf, trivial⟩
    · subst he
      exact ⟨.range _ _, .range (r := .measure (.dimension dm)) hsh hsh, .rangeLo hf, trivial⟩
  rcases T with e | e | ⟨_, _⟩
  · obtain ⟨rv, h1, h2, -⟩ := elem e hT
    exact ⟨rv, h1, h2⟩
  · obtain ⟨rv, h1, h2, h3⟩ := elem e hT
    exact ⟨.list [rv], .list h3 (by simpa using h1), .item (List.mem_singleton_self _) h2⟩
  · simp [amountDim] at hT

/-- **A key at a site of a definition that leads to a unit of the member is on the way to a unit
that a value of the shape of the member names**, when such a value exists (`Gate`): the premise
`hnamed` of `canonical_child_spec` for a child that the pruned walk visits. -/
theorem named_of_leads (hg : Gate w.ctx d l) {κ q : Key} {f : Nat} (hm : Key.Matches κ q)
    (hs : w.ctx.evidence.site q = some f) (hL : Leads w.ctx (OpenUnits w.ctx d l) f) :
    ∃ fu, NamedUnit w d l fu ∧ ToUnit fu.1 κ := by
  have hsr := Ctx.sitesRight w.ctx
  obtain ⟨rest, dd, hs', p0, mm, u, ⟨dd0, e, hs0, hsz, hrk⟩, hs0'⟩ :=
    leads_site hL ((hsr q f).mp hs)
  rw [hs0] at hs0'
  cases hs0'
  obtain ⟨D, m, dim, hD, hmm, hdim, n, fs, hsh⟩ := hg
  cases hsh with
  | amount h hf hu hd =>
    have hsh' : Shape w.ctx d l (.elem (.measure (.dimension dim)))
        (.amount n (fs ++ [(q ++ rest, mm, u, 0)])) := by
      refine .amount h (by simp) ?_ ?_
      · intro f' hf'
        rcases List.mem_append.mp hf' with hf' | hf'
        · exact hu f' hf'
        · rw [List.mem_singleton.mp hf']
          exact ⟨_, e, (hsr _ _).mpr hs', hsz, hrk⟩
      · rw [← hd]
        simp [Program.factorsDim]
    obtain ⟨rv, h1, h2⟩ := amount_names hdim hsh'
      (.amount (f := (q ++ rest, mm, u, 0)) (by simp))
    exact ⟨(q ++ rest, mm, u, 0), ⟨D, m, rv, hD, hmm, h1, h2⟩, q, List.prefix_append q rest, hm⟩

end Lemma.Link.QueryWorld
