module
public import Proofs.Bounds.GuardProbes
public import Proofs.Bounds.ConditionSpace

/-! Exact inspection allowance and two coarser estimates. A scan can
inspect only its own memo prefix, and only the active probes initiate
scans. A program with no inspection expression incurs no scan cost. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.Link.QueryContract QueryDepthW QueryDepthW.Rank

variable {c : Ctx} {d : Region c} {es : List Entry}

noncomputable def probeCount (d : Region c) (es : List Entry) :=
  (es.filter fun e => decide (inspected d e)).length

private theorem prefix_cost (es : List Entry) (e : Entry) (i : Nat) :
    Inspection.cost (Inspection.Scope e.place.frame) es i ≤ i := by
  unfold Inspection.cost
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

theorem probeCells_width (d : Region c) (es : List Entry) {width : Nat}
    (small : ∀ i (lt : i < es.length), d.active es[i].place →
      Inspection.cost (Inspection.Scope es[i].place.frame) es (i+1) ≤ width) :
    probeCells d es es.length ≤ width * probeCount d es := by
  suffices ∀ i ≤ es.length, probeCells d es i ≤ width * probeCount d (es.take i) by
    simpa using this es.length le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro le
    have lt : i < es.length := le
    rw [probeCells_step d (List.getElem?_eq_getElem lt),List.take_succ_eq_append_getElem lt]
    have prev := ih lt.le
    unfold probeCount at prev ⊢
    rw [List.filter_append,List.length_append]
    by_cases active : inspected d es[i]
    · have cost := small i lt active.1
      simp [active,Nat.mul_add]
      omega
    · simp [active]
      exact prev

theorem probeCells_count (d : Region c) (es : List Entry) :
    probeCells d es es.length ≤ es.length * probeCount d es := by
  exact probeCells_width d es fun i lt _ => (prefix_cost es es[i] (i+1)).trans lt

/-- Charging the full length at every probe is unnecessary even if
each entry can initiate its own scan. -/
theorem probeCells_triangle (d : Region c) (es : List Entry) :
    2 * probeCells d es es.length ≤ es.length * (es.length + 1) := by
  suffices ∀ n ≤ es.length, 2 * probeCells d es n ≤ n * (n + 1) from this _ le_rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro le
    have lt : n < es.length := le
    rw [probeCells_step d (List.getElem?_eq_getElem lt)]
    have prev := ih lt.le
    have cost := prefix_cost es es[n] (n+1)
    rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring]
    split <;> omega

theorem no_scans (d : Region c) (es : List Entry)
    (ordinary : ∀ e ∈ es, d.active e.place → probe e.place.expr = false) :
    probeCells d es es.length = 0 := by
  have empty : probeCount d es = 0 := by
    unfold probeCount
    rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
    intro e mem
    have inactive : ¬inspected d e := fun ⟨active,hit⟩ => Bool.false_ne_true ((ordinary e mem active).symm.trans hit)
    simp [inactive]
  exact Nat.eq_zero_of_le_zero (by simpa [empty] using probeCells_count d es)

noncomputable def scanLimit (c : Ctx) : Nat :=
  if ∃ x, c.prog.HasExpr x ∧ probe x = true then
    entryLimit c * (entryLimit c + 1) / 2 else 0

theorem probeCells_program (setup : Setup c c.ann) (law : TotalLaw c es) (d : Region c) :
    probeCells d es es.length ≤ scanLimit c := by
  unfold scanLimit
  split
  · have count : es.length ≤ entryLimit c := Lemma.Machine.entries_bound setup law
    have := (probeCells_triangle d es).trans (Nat.mul_le_mul count (Nat.add_le_add_right count 1))
    omega
  · rename_i ordinary
    apply le_of_eq (no_scans d es ?_)
    intro e mem _
    obtain ⟨_,_,_,occ⟩ := Works.good_occR (RKA.answer_good_w0 setup law (stepHyp setup) e mem)
    exact Bool.eq_false_iff.mpr fun hit => ordinary ⟨_,Works.occR_hasExpr occ,hit⟩

end Lemma.Ir.Execution.Conditions
