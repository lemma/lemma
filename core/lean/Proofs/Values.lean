import Proofs.Explanation
import Proofs.Provenance
import Proofs.StabilityCombinators

/-! What the combinators and the operators of lists give when they give a value. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request Specification

variable {α : Analyses} {v : Val}

theorem strict_value {ps : List Place} {f : List Val → Out}
    (h : strict (ps.map α) f = .value v) : ∃ vs,
      List.Forall₂ (fun pl v => α pl = .value v) ps vs ∧ f vs = .value v ∧
      ∀ pl ∈ ps, pl ∈ strictReads α ps := by
  rcases strict_cases (ps.map α) f with ⟨pre, m, post, -, -, hs⟩ | ⟨-, -, hs⟩ | ⟨vs, hvs, hs⟩
  · rw [h] at hs; cases hs
  · rw [h] at hs; cases hs
  · refine ⟨vs, ?_, hs.symm.trans h, fun pl hpl => ?_⟩
    · have : List.Forall₂ (fun o v => o = Out.value v) (ps.map α) vs := by
        rw [hvs, List.forall₂_map_left_iff]
        exact List.forall₂_same.mpr fun _ _ => rfl
      rwa [List.forall₂_map_left_iff] at this
    · have hn : ∀ pl ∈ ps, ¬ (α pl).IsVeto := by
        intro pl hpl
        have : α pl ∈ vs.map Out.value := hvs ▸ List.mem_map_of_mem hpl
        obtain ⟨w, -, hw⟩ := List.mem_map.mp this
        rw [← hw]
        simp [Out.IsVeto]
      unfold strictReads walkReads
      rw [readUntil_all hn]
      exact hpl

theorem choose_value {ps : List (Place × Place)} {d : Option Place}
    (h : choose α ps d = .value v) : ∃ pl, pl ∈ chooseReads α ps d ∧
      α pl = .value v ∧ (d = some pl ∨ ∃ c, (c, pl) ∈ ps) := by
  induction ps with
  | nil =>
    cases d with
    | none => simp [choose, ending] at h
    | some d => exact ⟨d, by simp [chooseReads], h, .inl rfl⟩
  | cons cb ps ih =>
    obtain ⟨c, b⟩ := cb
    simp only [choose] at h
    cases hc : α c with
    | veto m => simp [hc, branch] at h
    | waits N => simp [hc, branch] at h
    | value x =>
      by_cases hx : x = .boolean true
      · subst hx
        simp only [hc, branch] at h
        exact ⟨b, by simp [chooseReads, hc], h, .inr ⟨c, by simp⟩⟩
      · rw [hc, branch_false hx] at h
        obtain ⟨pl, h1, h2, h3⟩ := ih h
        refine ⟨pl, ?_, h2, ?_⟩
        · have : chooseReads α ((c, b) :: ps) d = c :: chooseReads α ps d := by
            conv_lhs => unfold chooseReads
            simp only [hc]
          rw [this]
          exact List.mem_cons_of_mem _ h1
        · rcases h3 with h3 | ⟨c', h3⟩
          · exact .inl h3
          · exact .inr ⟨c', List.mem_cons_of_mem _ h3⟩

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
  have veto : applyBases .Top [.list es, x] = .waits ∅ → ∃ n, v = .list (es.take n) := by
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
      | none => .veto .NoOrdering
      | some .gt => .value (.range b a)
      | some _ => .value (.range a b)) := by
  cases a <;> cases b <;> rfl

theorem listOut_value {outs : List Out} (h : listOut outs = .value v) : ∃ es, v = .list es ∧
    ∀ x ∈ es, ∃ w, x = .ready w ∧ .value w ∈ outs := by
  unfold listOut at h
  split at h
  · rename_i o ho
    obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some ho
    subst h
    cases x <;> simp at hx
  · cases h
    refine ⟨_, rfl, fun x hx => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨o, ho, hox⟩ := List.mem_filterMap.mp hw
    cases o with
    | veto r => simp [Out.value?] at hox
    | waits N => simp [Out.value?] at hox
    | value w' =>
      simp only [Out.value?, Option.some.injEq] at hox
      exact ⟨w, rfl, hox ▸ ho⟩

theorem instanceOf_some {a : Out} {w : Usize} (h : instanceOf a = some w) :
    a = .value (.instance w) := by
  unfold instanceOf at h
  split at h
  · cases h
    rfl
  · cases h

theorem strict_const {ops : List Out} {v₀ : Val}
    (h : (strict ops fun _ => .value v₀) = .value v) : v = v₀ := by
  rcases strict_cases ops (fun _ => .value v₀) with ⟨_, _, _, -, -, hs⟩ | ⟨-, -, hs⟩ | ⟨_, -, hs⟩ <;>
    rw [h] at hs <;> cases hs
  rfl

theorem scaled_value {p : Program} {d family owner : Usize} {units : List Usize} {f : (Usize → ℚ) → Out}
    (h : (scaled p α d family units owner f).1 = .value v) : ∃ scale, f scale = .value v := by
  unfold scaled at h
  dsimp only at h
  obtain ⟨vs, -, hv, -⟩ := strict_value h
  exact ⟨_, hv⟩

end Lemma.Proofs
