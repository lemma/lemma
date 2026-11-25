import Proofs.Intake
import Proofs.Machine
import Proofs.Planning
import Proofs.Premises

/-! The laws of `plan`, `intake` and `eval`. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

theorem plan_law : PlanLaw := plan_law_of_check fun _ rk h => check_spec h rk

/-- What planning has settled about a plan. -/
theorem plan_accepts {p : Program} {rk : Ranking} {limits : planning.Limits} {plan : Plan}
    (h : planning.plan p rk limits = ok (.Accepted plan)) : plan.program = p ∧ plan.limits = limits ∧
      Accepts p rk limits ∧ IsLayout p plan.layout ∧ IsBound p limits.rows.val plan.bound.val := by
  rcases plan_law p rk limits with ⟨ha, plan', hp, h1, h2, h3, h4⟩ | ⟨-, rs, hr, -⟩
  · rw [h] at hp
    obtain rfl : plan = plan' := by simpa using hp
    exact ⟨h1, h2, ha, h3, h4⟩
  · rw [h] at hr
    simp at hr

theorem intake_law : IntakeLaw := by
  intro p rk limits plan request h
  obtain ⟨rfl, rfl, ha, -, -⟩ := plan_accepts h
  exact intake_law_of_premises plan (premises_of ha.premises) request

/-- A parameter of a program that is accepted has no more predicates than the scope of their conditions
has terms. -/
theorem conditions_counted {p : Program} {rk : Ranking} {limits : planning.Limits}
    (h : Accepts p rk limits) : ∀ D ∈ p.definitions.val, ∀ x ∈ D.parameters.val,
      x.predicates.val.length ≤ sizeOf p x.scope.val := by
  intro D hD x hx
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp hD
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
  have hdl := (List.getElem?_eq_some_iff.mp hd).1
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨d, rfl⟩ : ∃ u : Usize, u.val = d := ⟨UScalar.ofNatCore d (by scalar_tac), by simp⟩
  obtain ⟨k, rfl⟩ : ∃ u : Usize, u.val = k := ⟨UScalar.ofNatCore k (by scalar_tac), by simp⟩
  obtain ⟨⟨-, -, -, -, -, hps, -⟩, -⟩ := premises_definition (premises_of h.premises) hd
  obtain ⟨-, -, -, -, -, hcs, hn⟩ := hps k x hk
  rw [← scopeTerms_length, ← List.length_map (f := fun c : Predicate => c.condition.val)]
  refine (List.Nodup.subperm ?_ fun e he => ?_).length_le
  · rw [← Function.comp_def (fun u : Usize => u.val), ← List.map_map]
    exact hn.map fun _ _ he => UScalar.eq_of_val_eq he
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    obtain ⟨node, hnode, hs, -⟩ := hcs c hc
    rw [scopeTerms, List.mem_filter, List.mem_range]
    exact ⟨(List.getElem?_eq_some_iff.mp hnode).1, by simp [hnode, hs]⟩

/-- What planning and intake settle: the owners of the parts of the request that is sent, and the
request that is accepted. -/
theorem accepted_sent {p : Program} {rk : Ranking} {limits : Limits} {plan : Plan}
    {sent request : Request} (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩)) :
    plan.program = p ∧ plan.limits = limits ∧ ∃ owners, WellFormed p limits sent owners ∧
      Accepted p owners sent request ∧ Setting plan request owners := by
  obtain ⟨rfl, rfl, ha, hl, hb⟩ := plan_accepts h
  rcases intake_law _ _ _ _ sent h with ⟨owners, request', hw, hacc, hr⟩ | ⟨-, f, hf⟩
  · rw [hi] at hr
    simp only [ok.injEq, evaluation.intake.Intake.Accepted.injEq,
      evaluation.intake.Accepted.mk.injEq, true_and] at hr
    subst hr
    obtain ⟨n, hn, -, hcap⟩ := ha.steps
    obtain ⟨hinstant, hwit⟩ := Intake.wellFormed_iff.mp hw
    exact ⟨rfl, rfl, owners, hw, hacc, ha.size, premises_of ha.premises, hl, hb,
      isBound_unique (premises_of ha.premises) hb hn ▸ hcap, hacc.instant ▸ hinstant,
      conditions_counted ha, Intake.owners_ok hwit hacc⟩
  · rw [hi] at hf
    simp at hf

theorem accepted_setting {p : Program} {rk : Ranking} {limits : Limits} {plan : Plan}
    {sent request : Request} (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩)) :
    plan.program = p ∧ plan.limits = limits ∧ ∃ owners, Setting plan request owners := by
  obtain ⟨h1, h2, owners, -, -, hs⟩ := accepted_sent h hi
  exact ⟨h1, h2, owners, hs⟩

theorem eval_law : EvalLaw := by
  intro p rk limits plan sent request h hi
  obtain ⟨rfl, -, owners, hs⟩ := accepted_setting h hi
  exact spec_imp_exists (eval_spec hs)

/-- The owners of the parts of a request are one: its reference settles that of a part. -/
theorem owners_once {p : Program} {limits limits' : Limits} {sent : Request}
    {owners owners' : List evaluation.intake.Owner} (h : WellFormed p limits sent owners)
    (h' : WellFormed p limits' sent owners') : owners = owners' := by
  obtain ⟨-, hw⟩ := Intake.wellFormed_iff.mp h
  obtain ⟨-, hw'⟩ := Intake.wellFormed_iff.mp h'
  refine List.ext_getElem? fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n sent.parts.val.length with hn | hn
    · rcases Nat.lt_or_ge n 2 with h2 | h2
      · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
        · rw [hw.first, hw'.first]
        · rw [hw.second, hw'.second]
      · obtain ⟨u, rfl⟩ := exists_index sent.parts hn
        obtain ⟨r, hr⟩ := hw.owned u h2 hn
        have hl : r.part < owners.length := by
          rw [hw.length]
          exact Intake.ref_part hr
        have ho := List.getElem?_eq_getElem hl
        obtain ⟨hlt, -, other, hc, hf⟩ := hw.refs r u _ hr ho
        rw [ih _ hlt] at ho
        obtain ⟨-, -, other', hc', hf'⟩ := hw'.refs r u _ hr ho
        rw [hc, hc', Intake.ownerFits_unique hf hf']
    · rw [List.getElem?_eq_none (by rw [hw.length]; exact hn),
        List.getElem?_eq_none (by rw [hw'.length]; exact hn)]

/-- A request is accepted as one. -/
theorem accepted_same {p : Program} {limits : Limits} {sent request request' : Request}
    {owners : List evaluation.intake.Owner} (hw : WellFormed p limits sent owners)
    (h : Accepted p owners sent request) (h' : Accepted p owners sent request') :
    request = request' := by
  obtain ⟨-, hwit⟩ := Intake.wellFormed_iff.mp hw
  have hparts : request.parts = request'.parts := by
    refine alloc.vec.Vec.ext _ _ (List.ext_getElem? fun n => ?_)
    rcases Nat.lt_or_ge n sent.parts.val.length with hn | hn
    · have hs := List.getElem?_eq_getElem hn
      obtain ⟨a, ha⟩ : ∃ a, request.parts.val[n]? = some a :=
        ⟨_, List.getElem?_eq_getElem (by rw [h.length]; exact hn)⟩
      obtain ⟨b, hb⟩ : ∃ b, request'.parts.val[n]? = some b :=
        ⟨_, List.getElem?_eq_getElem (by rw [h'.length]; exact hn)⟩
      have hlen := (h.values _ _ _ hs ha).1.trans (h'.values _ _ _ hs hb).1.symm
      have hvalues : a.values = b.values := by
        refine alloc.vec.Vec.ext _ _ (List.ext_getElem? fun x => ?_)
        cases ho : a.values.val[x]? with
        | none =>
          rw [List.getElem?_eq_none_iff] at ho
          rw [List.getElem?_eq_none (hlen ▸ ho)]
        | some o =>
          obtain ⟨part, o₀, parameter, hp, ho₀, rfl, ht⟩ := Intake.accepted_value hwit h ha ho
          obtain ⟨o', ho'⟩ : ∃ o', b.values.val[x]? = some o' :=
            ⟨_, List.getElem?_eq_getElem (hlen ▸ (List.getElem?_eq_some_iff.mp ho).1)⟩
          obtain ⟨part', o₁, parameter', hp', ho₁, rfl, ht'⟩ := Intake.accepted_value hwit h' hb ho'
          obtain rfl := Option.some.inj (hp.symm.trans hp')
          obtain rfl := Option.some.inj (ho₀.symm.trans ho₁)
          rw [ho', ht.unique ht']
      have hchildren := (h.children _ _ _ hs ha).trans (h'.children _ _ _ hs hb).symm
      rw [ha, hb]
      cases a
      cases b
      simp only at hvalues hchildren
      rw [hvalues, hchildren]
    · rw [List.getElem?_eq_none (by rw [h.length]; exact hn),
        List.getElem?_eq_none (by rw [h'.length]; exact hn)]
  have hinstant := h.instant.trans h'.instant.symm
  cases request
  cases request'
  simp only at hparts hinstant
  rw [hparts, hinstant]

/-- The plans of one program accept a request as one. -/
theorem accepted_once {p : Program} {rk rk' : Ranking} {limits limits' : Limits} {plan plan' : Plan}
    {sent request request' : Request} (h : planning.plan p rk limits = ok (.Accepted plan))
    (h' : planning.plan p rk' limits' = ok (.Accepted plan'))
    (hi : evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩))
    (hi' : evaluation.intake.intake plan' sent = ok (.Accepted ⟨plan', request'⟩)) :
    request = request' := by
  obtain ⟨-, -, owners, hw, ha, -⟩ := accepted_sent h hi
  obtain ⟨-, -, owners', hw', ha', -⟩ := accepted_sent h' hi'
  obtain rfl := owners_once hw hw'
  exact accepted_same hw ha ha'

end Lemma.Proofs
