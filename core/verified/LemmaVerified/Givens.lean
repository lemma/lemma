import LemmaVerified.Parameters
import LemmaVerified.Reads

/-! The rule of the place of a request value (`CORE.md` 7.8). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}
  {d x : Usize} {definition : Definition} {parameter : Parameter}

/-- A request value of a shape is a value of the type. -/
theorem itemShape_is {p : Program} {frames : List Frame} {inst : Nat} {g : GivenItem} {T : Base}
    (h : ItemShape g T) : ItemIs p frames inst (itemOf g) T := by
  cases h with
  | boolean hk => exact .boolean hk
  | number hk hr => exact .number hk hr
  | ratio hk hr => exact .ratio hk hr

/-- What the rules say of a place of a request value. -/
theorem AtParameter.given
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {v : Option Given} (hv : Rules.provided request frame x = v)
    {a : Reading} (ha : match v with
      | some (.Item i) => a = settledValue (givenItem i)
      | some (.List is) => a = settledValue (.list (is.val.map fun i => .ready (givenItem i)))
      | some (.Rows _) => False
      | none =>
        if parameter.declared.list = none then
          a = ⟨.veto (.missing {⟨place.frame, parameter.term⟩}), {⟨place.frame, parameter.term⟩},
            {⟨place.frame, parameter.term⟩}⟩
        else a = settledValue (.list [])) (α : Analyses) :
    Rule plan.program request t.frames.val α place a [] node.term := by
  rw [ht]
  refine ⟨frame, definition, parameter, h.at_.frameAt, h.definitionAt, h.declared, rfl, ?_⟩
  rw [hv]
  cases v with
  | none => exact ha
  | some g =>
    cases g with
    | Item i => exact ha
    | List is => exact ha
    | Rows rows => exact ha.elim

/-- 7.8: a parameter without a request value is missing, or is the empty list. -/
theorem absent_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) (hv : Rules.provided request frame x = none) :
    (do let a ← evaluation.absent parameter place.frame
        evaluation.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.absent
  cases hl : parameter.declared.list with
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
    have hu := unprovided_spec (placesOf plan.program t.frames.val) ⟨place.frame, parameter.term⟩
      (mem_placesOf h.parameterValid)
    step with hu as ⟨a, ha, haw, w, hao⟩
    refine alone_spec haw (by rw [hao]; exact OutcomeIs.veto) (h.given ht hv ?_)
    simp only [hl, ite_true]
    exact ha
  | some n =>
    simp only [core.option.Option.is_some, Option.isSome_some, ite_true]
    refine literal_spec _ (ValueIs.subtype (.list ?_ ?_ ?_) h.fits) (h.given ht hv ?_)
    · simp [hl]
    · simp
    · simp
    · simp [hl, val]

/-- 7.8: the value that the request gives. -/
theorem read_value_spec
    (h : AtParameter plan request owners pending t place frame node d x definition parameter)
    (ht : node.term = .Given x) {g : Given} (hv : Rules.provided request frame x = some g)
    (hs : Shape g parameter.declared) :
    evaluation.read_value g ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.read_value
  cases hs with
  | @item i _ hl hi =>
    have hg := given_item_spec i
    simp only
    step with hg as ⟨v, hve, hvi⟩
    refine literal_spec _ (ValueIs.subtype (.item hl ?_) h.fits) (h.given ht hv ?_)
    · rw [hve]
      exact itemShape_is hi
    · simp [val, hvi]
  | @list is _ hl hk hn hi =>
    have hg := given_elements_spec (alloc.vec.Vec.deref is)
    simp only
    step with hg as ⟨v, hve, hvi⟩
    rw [deref_val] at hve hvi
    refine literal_spec _ (ValueIs.subtype (.list hl ?_ ?_) h.fits) (h.given ht hv ?_)
    · rw [hve, List.length_map]
      exact hn
    · intro e he
      rw [hve] at he
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
      exact .ready (itemShape_is (hi g hg))
    · simp [val, hvi]
  | @rows ns _ hr hn =>
    simp only [spec_ok]
    obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp hr
    obtain ⟨m, hm⟩ : ∃ m, frame.part = some m := by
      cases hp : frame.part with
      | none => simp [Rules.provided, hp] at hv
      | some m => exact ⟨m, rfl⟩
    exact ⟨x, d, frame, definition, parameter, m, d', ns, ht, h.at_.frameAt, h.atScope, h.defined,
      h.declared, h.ownGiven ht, hd', hm, hv, hn⟩

/-- 7.8, 10.3: the place of the request value of a parameter. -/
theorem given_spec (h : At plan request owners pending t place frame node scope) {x : Usize}
    (ht : node.term = .Given x) :
    evaluation.given plan.program request t place x ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  obtain ⟨d, definition, parameter, hp⟩ := at_parameter h (.inr ht)
  unfold evaluation.given
  have hd := definition_at_spec (plan := plan) hp.at_.frameAt hp.atScope
  step with hd as ⟨d', hd'⟩
  subst hd'
  have hpo := parameter_of_spec hp
  step with hpo as ⟨q, hq⟩
  subst hq
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp h.frameAt
  step as ⟨f, hf⟩
  rw [hfe] at hf
  subst hf
  cases hpart : f.part with
  | none => exact absent_spec hp ht (by simp [Rules.provided, hpart])
  | some n =>
    obtain ⟨part, hpt, hxl, hshape⟩ := hp.part hpart
    obtain ⟨hql, hqe⟩ := List.getElem?_eq_some_iff.mp hpt
    simp only
    step as ⟨q', hq'⟩
    rw [hqe] at hq'
    subst hq'
    step as ⟨o, ho⟩
    have ho' : q'.values.val[x.val]? = some o := by rw [List.getElem?_eq_getElem hxl, ho]
    have hprov : Rules.provided request f x = o := by simp [Rules.provided, hpart, hpt, ho']
    unfold evaluation.read_given
    cases o with
    | none => exact absent_spec hp ht hprov
    | some g => exact read_value_spec hp ht hprov (hshape g ho')

end Lemma.Proofs
