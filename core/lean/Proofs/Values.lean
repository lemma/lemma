import Proofs.Explanation
import Proofs.Provenance
import Proofs.StabilityCombinators

/-! What the combinators and the operators of lists give when they give a value. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request Specification

variable {α : Analyses} {v : Val}

theorem strict_value {ps : List Place} {f : List Val → Out}
    (h : (strict (ps.map α) f).outcome = .value v) : ∃ vs,
      List.Forall₂ (fun pl v => (α pl).outcome = .value v) ps vs ∧ f vs = .value v ∧
      ∀ pl ∈ ps, (pl, true) ∈ primitiveReads α ps := by
  simp only [strict, Explanation.analysis_outcome] at h
  have hall : ∀ a ∈ readUntil Reading.Definitive (ps.map α), a.isValue := by
    intro a ha
    cases ho : a.outcome with
    | value w => exact ⟨w, ho⟩
    | veto r =>
      obtain ⟨r', hr'⟩ := Stability.strictOut_vetoes (f := f) ha ⟨r, ho⟩
      rw [h] at hr'
      cases hr'
  have nhard : ∀ a : Reading, a.isValue → ¬ a.Hard := by
    rintro a ⟨w, hw⟩ hh
    exact hh (by simp [Reading.hard, hw])
  have heq := Provenance.readUntil_eq (stops := Reading.Definitive) (l := ps.map α)
    fun a ha hd => nhard a (hall a ha) hd.2
  rw [heq] at hall h
  rw [Stability.strictOut_values hall] at h
  refine ⟨_, ?_, h, fun pl hpl => ?_⟩
  · clear h heq
    induction ps with
    | nil => exact .nil
    | cons pl ps ih =>
      obtain ⟨w, hw⟩ := hall (α pl) (by simp)
      rw [List.map_cons, List.filterMap_cons_some (b := w) (by simp [Reading.value?, hw])]
      exact .cons hw (ih fun a ha => hall a (by simp only [List.map_cons, List.mem_cons]; exact .inr ha))
  · unfold primitiveReads walkReads
    rw [heq, Provenance.demandUntil_eq fun a ha => nhard a (hall a ha)]
    clear h heq hall
    induction ps with
    | nil => simp at hpl
    | cons q ps ih =>
      rcases List.mem_cons.mp hpl with rfl | hpl
      · simp
      · simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]
        exact .inr (ih hpl)

theorem choose_value {ps : List (Place × Place)} {d : Option Place} {w : Bool}
    (h : (choose α ps d).outcome = .value v) : ∃ pl b, (pl, b) ∈ chooseReads α ps d w ∧
      (α pl).outcome = .value v ∧ (d = some pl ∨ ∃ c, (c, pl) ∈ ps) := by
  induction ps generalizing w with
  | nil =>
    cases d with
    | none => simp [choose, ending, fixed] at h
    | some d => exact ⟨d, w, by simp [chooseReads, endingReads], h, .inl rfl⟩
  | cons cb ps ih =>
    obtain ⟨c, b⟩ := cb
    simp only [choose, Explanation.branch_outcome] at h
    have rest : ∀ u, (choose α ps d).outcome = .value v →
        (∀ x, x ∈ chooseReads α ps d u → x ∈ chooseReads α ((c, b) :: ps) d w) →
        ∃ pl b', (pl, b') ∈ chooseReads α ((c, b) :: ps) d w ∧ (α pl).outcome = .value v ∧
          (d = some pl ∨ ∃ c', (c', pl) ∈ (c, b) :: ps) := by
      intro u hr hsub
      obtain ⟨pl, b', h1, h2, h3⟩ := ih (w := u) hr
      refine ⟨pl, b', hsub _ h1, h2, ?_⟩
      rcases h3 with h3 | ⟨c', h3⟩
      · exact .inl h3
      · exact .inr ⟨c', List.mem_cons_of_mem _ h3⟩
    split at h
    · rename_i hc
      by_cases hs : (α c).Settled
      · exact ⟨b, w, by simp [chooseReads, hs, hc], h, .inr ⟨c, by simp⟩⟩
      · exact ⟨b, w && true, by simp [chooseReads, hs, hc], h, .inr ⟨c, by simp⟩⟩
    · rename_i x hx hc
      have hx' : x ≠ .boolean true := hx
      by_cases hs : (α c).Settled
      · refine rest w h fun y hy => ?_
        simp [chooseReads, hs, hc, hx', hy]
      · refine rest (w && true) h fun y hy => ?_
        simp only [chooseReads, hs, ite_false, List.mem_cons]
        refine .inr (.inr ?_)
        simpa [hc, hx'] using hy
    · cases h

theorem item_not_list (i : Item) (es : List Thunk) : item i ≠ .list es := by
  cases i <;> simp [item, measureVal]

theorem forall₂_one {β γ : Type} {R : β → γ → Prop} {a : β} {l : List γ}
    (h : List.Forall₂ R [a] l) : ∃ x, l = [x] ∧ R a x := by
  cases h with
  | cons h1 h2 =>
    cases h2
    exact ⟨_, rfl, h1⟩

theorem forall₂_two {β γ : Type} {R : β → γ → Prop} {a b : β} {l : List γ}
    (h : List.Forall₂ R [a, b] l) : ∃ x y, l = [x, y] ∧ R a x ∧ R b y := by
  cases h with
  | cons h1 h2 =>
    obtain ⟨y, rfl, h3⟩ := forall₂_one h2
    exact ⟨_, _, rfl, h1, h3⟩

theorem basesOut_of {op : Operator} {vs : List Val} {o : Out} (h1 : op ≠ .Range)
    (h2 : op ≠ .Member) (h : (approximates op (vs.map Specification.base)).or
      ((applyDates op (vs.map Specification.base)).or (applyPlain op (vs.map Specification.base))) = some o) :
    applyBases op vs = o := by
  unfold applyBases apply
  rw [ite_eq_right (by simp [h1, h2]), h]
  rfl

theorem append_value (a b : List Thunk) :
    applyBases .Append [.list a, .list b] = .value (.list (a ++ b)) :=
  basesOut_of (by simp) (by simp) rfl

theorem top_value {es : List Thunk} {x : Val} (h : applyBases .Top [.list es, x] = .value v) :
    ∃ n, v = .list (es.take n) := by
  have key : ∀ q, applyBases .Top [.list es, x] = top es q → ∃ n, v = .list (es.take n) := by
    intro q hq
    rw [hq] at h
    unfold top at h
    split_ifs at h
    cases h
    exact ⟨_, rfl⟩
  have veto : applyBases .Top [.list es, x] = .veto (.missing ∅) → ∃ n, v = .list (es.take n) := by
    intro hq
    rw [hq] at h
    cases h
  cases x with
  | number q => exact key q (basesOut_of (by simp) (by simp) rfl)
  | measure q F o => exact key q (basesOut_of (by simp) (by simp) rfl)
  | _ => exact veto (by unfold applyBases; rw [ite_eq_right (by simp)]; rfl)

theorem inUnit_value {F : Usize} {owner : Option Usize} {n s : ℚ}
    (h : inUnit F owner n s = .value v) : ∃ q, v = .measure q F owner := by
  unfold inUnit at h
  split_ifs at h
  cases h
  exact ⟨_, rfl⟩

theorem applyDates_range (a b : Val) : applyDates .Range [a, b] =
    some (match compareVals a b with
      | none => .veto (.computation .NoOrdering)
      | some .gt => .value (.range b a)
      | some _ => .value (.range a b)) := by
  cases a <;> cases b <;> rfl

theorem listOut_value {outs : List Out} (h : listOut outs = .value v) : ∃ es, v = .list es ∧
    ∀ x ∈ es, ∃ w, x = .ready w ∧ .value w ∈ outs := by
  unfold listOut at h
  split at h
  · cases h
  · cases h
    refine ⟨_, rfl, fun x hx => ?_⟩
    obtain ⟨o, ho, hox⟩ := List.mem_filterMap.mp hx
    cases o with
    | veto r => simp at hox
    | value w =>
      simp only [Option.some.injEq] at hox
      exact ⟨w, hox.symm, ho⟩

theorem instanceOf_some {a : Reading} {w : Usize} (h : instanceOf a = some w) :
    a.outcome = .value (.instance w) := by
  unfold instanceOf at h
  split at h
  · rename_i j hj
    cases h
    exact hj
  · cases h

theorem strict_const {ops : List Reading} {v₀ : Val}
    (h : (strict ops fun _ => .value v₀).outcome = .value v) : v = v₀ := by
  simp only [strict, Explanation.analysis_outcome, strictOut] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

theorem scaled_value {p : Program} {d family owner : Usize} {units : List Usize} {f : (Usize → ℚ) → Out}
    (h : (scaled p α d family units owner f).1.outcome = .value v) : ∃ scale, f scale = .value v := by
  obtain ⟨vs, -, hv, -⟩ := strict_value h
  exact ⟨_, hv⟩

end Lemma.Proofs
