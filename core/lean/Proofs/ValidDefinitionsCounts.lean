import Proofs.ValidDefinitionsWriters

/-! How many terms and scopes numbering writes of a definition (part 1b of `TreesValid`). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace Lemma.Proofs.ValidDefinitions

open Specification Arranging ir.program Valid
open TreesAccepted (bind_iff ok_inj loop_partial index_partial next_partial each_partial)

/-! ## Terms -/

/-- The nodes of a term. -/
def size (t : ir.tree.Term) : Nat := 1 + (findBody t.form).toList.length

/-- The nodes of terms. -/
def cost (ts : List ir.tree.Term) : Nat :=
  ts.length + (ts.filterMap fun x => findBody x.form).length

theorem cost_nil : cost [] = 0 := rfl

theorem cost_append (ts us : List ir.tree.Term) : cost (ts ++ us) = cost ts + cost us := by
  simp only [cost, List.length_append, List.filterMap_append]
  omega

theorem cost_eq (ts : List ir.tree.Term) : cost ts = (ts.map size).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    unfold cost size
    rw [List.filterMap_cons]
    cases findBody t.form <;> simp <;> omega

theorem cost_flatMap {α : Type} (l : List α) (g : α → List ir.tree.Term) :
    cost (l.flatMap g) = (l.map fun x => cost (g x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, cost_append, ih, List.map_cons, List.sum_cons]

theorem put_term_grows {w w' : ir.numbering.Pending} {height : Usize} {ty : Ty} {term : Term}
    (h : ir.numbering.put_term w height ty term = ok (some w')) : Grows w.terms w'.terms 1 := by
  unfold ir.numbering.put_term at h
  simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at h
  obtain ⟨n, hn, _, _, _, _, rfl⟩ := h
  exact push_grows hn

theorem found_grows {terms : alloc.vec.Vec Node} {operator : ir.tree.ListOperator} {ty ty' : Ty}
    {body : ir.numbering.Placed} {b height : Usize} {found : ir.numbering.Written} {term : Term}
    {scope : Usize} {places : alloc.vec.Vec Usize} {top : Usize} {w' : ir.numbering.Pending}
    (hf : ir.numbering.write_found terms operator ty body = ok found)
    (h : ir.numbering.put_term ⟨scope, found.terms, places, top⟩ height ty term = ok (some w')) :
    Grows terms w'.terms (size ⟨ty', .Each operator b⟩) := by
  have h1 := put_term_grows h
  unfold ir.numbering.write_found at hf
  cases operator with
  | Find => exact (push_grows hf).trans h1
  | _ =>
    obtain rfl := ok_inj hf
    exact h1

theorem put_next_grows {w w' : ir.numbering.Pending} {known : ir.numbering.Known} {t : ir.tree.Term}
    (h : ir.numbering.put_next w known t = ok (some w')) :
    Grows w.terms w'.terms (size t) := by
  obtain ⟨ty, form⟩ := t
  unfold ir.numbering.put_next at h
  cases form with
  | Boolean b => exact put_term_grows h
  | Number q =>
    simp only [bind_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact put_term_grows h
  | Ratio q =>
    simp only [bind_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact put_term_grows h
  | Read l => exact put_term_grows h
  | Binder k => exact put_term_grows h
  | Primitive op n =>
    simp only [ir.numbering.put_primitive] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | Junction b n =>
    simp only [ir.numbering.put_junction] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | Choose n =>
    simp only [ir.numbering.put_choose] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      split at h
      · simp only [bind_iff] at h
        obtain ⟨_, -, _, -, _, -, _, -, _, -, h⟩ := h
        exact put_term_grows h
      · simp at h
    · simp at h
  | Veto k m => exact put_term_grows h
  | Probe =>
    simp only [ir.numbering.put_probe] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | Own => exact put_term_grows h
  | Implicit g => exact put_term_grows h
  | Project label ds =>
    simp only [ir.numbering.put_project] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | List n =>
    simp only [ir.numbering.put_list] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | End last =>
    simp only [ir.numbering.put_end] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | Each op b =>
    simp only [ir.numbering.put_each, ir.numbering.put_operator] at h
    split at h
    · split at h
      · simp only [bind_iff] at h
        obtain ⟨_, -, _, -, _, -, found, hf, _, -, h⟩ := h
        exact found_grows hf h
      · simp at h
    · simp at h
  | Quantity q =>
    simp only [ir.numbering.put_quantity] at h
    split at h
    · split at h
      · simp only [bind_iff] at h
        obtain ⟨_, -, _, -, _, -, h⟩ := h
        exact put_term_grows h
      · simp at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, h⟩ := h
      exact put_term_grows h
  | Magnitude F u =>
    simp only [ir.numbering.put_magnitude] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | Keep op n j =>
    simp only [ir.numbering.put_keep] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact put_term_grows h
    · simp at h
  | Fresh f =>
    simp only [ir.numbering.put_fresh, ir.numbering.put_made] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, _, -, h⟩ := h
      split at h
      · split at h
        · simp only [bind_iff] at h
          obtain ⟨_, -, _, -, h⟩ := h
          exact put_term_grows h
        · simp at h
      · exact put_term_grows h
    · simp at h
  | Sum s =>
    simp only [ir.numbering.put_sum, ir.numbering.put_placed_sum, ir.numbering.put_total] at h
    split at h
    · simp only [bind_iff] at h
      obtain ⟨_, -, h⟩ := h
      split at h
      · split at h
        · simp only [bind_iff] at h
          obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h
          exact put_term_grows h
        · simp at h
      · split at h
        · simp only [bind_iff] at h
          obtain ⟨_, -, _, -, h⟩ := h
          exact put_term_grows h
        · simp at h
    · simp at h
  | Apply a =>
    simp only [ir.numbering.put_apply, bind_iff] at h
    obtain ⟨o, -, h⟩ := h
    cases o with
    | none => simp at h
    | some height =>
      simp only [bind_iff] at h
      obtain ⟨bound, -, h⟩ := h
      unfold ir.numbering.put_bound at h
      cases bound with
      | none => simp at h
      | some bound =>
        simp only [bind_iff] at h
        obtain ⟨_, -, h⟩ := h
        exact put_term_grows h
  | Text t =>
    simp only [bind_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact put_term_grows h
  | Date d => exact put_term_grows h
  | Time d => exact put_term_grows h
  | Instant => exact put_term_grows h

/-- A loop over a slice that adds so many terms for every element. -/
theorem each_grows {α γ ω : Type} (tree : Slice α) (step : Option ω → α → Result (Option ω))
    (terms : ω → alloc.vec.Vec γ) (n : α → Nat) (hnone : ∀ a, step none a = ok none)
    (hstep : ∀ a w w', step (some w) a = ok (some w') → Grows (terms w) (terms w') (n a))
    {w r : ω}
    (h : loop (fun (w, i) => if i < Slice.len tree then do
        let a ← Slice.index_usize tree i
        let w1 ← step w a
        let i1 ← i + 1#usize
        ok (cont (w1, i1)) else ok (done w)) (some w, 0#usize) = ok (some r)) :
    Grows (terms w) (terms r) (tree.val.map n).sum := by
  have := each_partial tree step
    (fun i v => Grows (terms w) (terms v) ((tree.val.take i).map n).sum) hnone
    (fun i a v v' ha hi hv => by
      rw [take_next ha, List.map_append, List.sum_append]
      simpa using hi.trans (hstep a v v' hv))
    (fun v hv => by
      obtain rfl := Option.some.inj hv
      simpa using Grows.same (terms w)) h
  rwa [List.take_length] at this

theorem write_grows {terms : alloc.vec.Vec Node} {scope : Usize} {known : ir.numbering.Known}
    {tree : alloc.vec.Vec ir.tree.Term} {w : ir.numbering.Written}
    (h : ir.numbering.write terms scope known (alloc.vec.Vec.deref tree) = ok (some w)) :
    Grows terms w.terms (cost tree.val) := by
  unfold ir.numbering.write at h
  rw [bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some v =>
    have := each_grows (alloc.vec.Vec.deref tree)
      (fun w t => ir.numbering.then_put w { bodies := known.bodies, literals := known.literals } t)
      (·.terms) size (fun _ => rfl) (fun t v v' hv => put_next_grows hv) ho
    rw [deref_val, ← cost_eq] at this
    simp only [ir.numbering.only] at h
    split at h
    · simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h
      exact this
    · simp at h

theorem write_default_grows {terms : alloc.vec.Vec Node} {scope : Usize} {known : ir.numbering.Known}
    {x : Option (alloc.vec.Vec ir.tree.Term)} {w : ir.numbering.WrittenDefault}
    (h : ir.numbering.write_default terms scope known x = ok (some w)) :
    Grows terms w.terms (cost (x.toList.flatMap (·.val))) := by
  unfold ir.numbering.write_default at h
  cases x with
  | none =>
    simp only [Result.ok.injEq, Option.some.injEq] at h
    subst h
    exact .same _
  | some e =>
    simp only [bind_iff] at h
    obtain ⟨o, ho, h⟩ := h
    cases o with
    | none => simp at h
    | some v =>
      simp only [Result.ok.injEq, Option.some.injEq] at h
      subst h
      simpa using write_grows ho

theorem write_predicates_grows {terms : alloc.vec.Vec Node} {scope : Usize} {known : ir.numbering.Known}
    {list : alloc.vec.Vec ir.tree.Predicate} {w : ir.numbering.WrittenPredicates}
    (h : ir.numbering.write_predicates terms scope known (alloc.vec.Vec.deref list) = ok (some w)) :
    Grows terms w.terms (cost (list.val.flatMap (·.condition.val))) := by
  rw [cost_flatMap]
  have := each_grows (alloc.vec.Vec.deref list) (fun w c =>
    ir.numbering.then_predicate w scope { bodies := known.bodies, literals := known.literals } c) (·.terms)
    (fun c => cost c.condition.val) (fun _ => rfl) (fun c v v' hv => by
      simp only [ir.numbering.then_predicate, ir.numbering.write_predicate, bind_iff] at hv
      obtain ⟨o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨_, -, rfl⟩ := hv
        exact write_grows ho) h
  rwa [deref_val] at this

theorem write_providers_grows {terms : alloc.vec.Vec Node} {scope : Usize} {known : ir.numbering.Known}
    {list : alloc.vec.Vec ir.tree.Provider} {w : ir.numbering.WrittenProviders}
    (h : ir.numbering.write_providers terms scope known (alloc.vec.Vec.deref list) = ok (some w)) :
    Grows terms w.terms (cost (list.val.flatMap (·.term.val))) := by
  rw [cost_flatMap]
  have := each_grows (alloc.vec.Vec.deref list) (fun w c =>
    ir.numbering.then_provider w scope { bodies := known.bodies, literals := known.literals } c) (·.terms)
    (fun c => cost c.term.val) (fun _ => rfl) (fun c v v' hv => by
      simp only [ir.numbering.then_provider, ir.numbering.write_provider, bind_iff] at hv
      obtain ⟨o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨_, -, rfl⟩ := hv
        exact write_grows ho) h
  rwa [deref_val] at this

theorem write_scales_grows {v w : ir.numbering.WrittenScales} {site : ir.numbering.Site}
    {list : alloc.vec.Vec ir.tree.DefinedScale}
    (h : ir.numbering.write_scales v site (alloc.vec.Vec.deref list) = ok (some w)) :
    Grows v.terms w.terms (cost (list.val.flatMap (·.term.val))) := by
  rw [cost_flatMap]
  have := each_grows (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_scale w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.terms)
    (fun c => cost c.term.val) (fun _ => rfl) (fun c v v' hv => by
      simp only [ir.numbering.then_scale, ir.numbering.write_scale, bind_iff] at hv
      obtain ⟨o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨_, -, rfl⟩ := hv
        exact write_grows ho) h
  rwa [deref_val] at this

theorem write_literals_grows {terms : alloc.vec.Vec Node} {site : ir.numbering.Site}
    {list : alloc.vec.Vec ir.tree.Literal} {w : ir.numbering.WrittenLiterals}
    (h : ir.numbering.write_literals terms site (alloc.vec.Vec.deref list) = ok (some w)) :
    Grows terms w.terms (cost (list.val.flatMap (·.terms.val))) := by
  rw [cost_flatMap]
  have := each_grows (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_literal w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.terms)
    (fun c => cost c.terms.val) (fun _ => rfl) (fun c v v' hv => by
      simp only [ir.numbering.then_literal, ir.numbering.write_literal, bind_iff] at hv
      obtain ⟨o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨_, -, rfl⟩ := hv
        exact write_grows ho) h
  rwa [deref_val] at this

theorem write_outlets_grows {v w : ir.numbering.Writing} {site : ir.numbering.Site}
    {list : alloc.vec.Vec ir.tree.Outlet}
    (h : ir.numbering.write_outlets (some v) site (alloc.vec.Vec.deref list) = ok (some w)) :
    Grows v.terms w.terms (cost (list.val.flatMap (·.body.val))) := by
  rw [cost_flatMap]
  have := each_grows (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_outlet w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.terms)
    (fun c => cost c.body.val) (fun _ => rfl) (fun c v v' hv => by
      simp only [ir.numbering.then_outlet, ir.numbering.write_outlet, bind_iff] at hv
      obtain ⟨o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨_, -, _, -, rfl⟩ := hv
        exact write_grows ho) h
  rwa [deref_val] at this

theorem write_bodies_grows {terms : alloc.vec.Vec Node} {literals : Slice (alloc.vec.Vec Usize)}
    {first : Usize} {list : alloc.vec.Vec ir.tree.Body} {w : ir.numbering.WrittenBodies}
    (h : ir.numbering.write_bodies terms literals first (alloc.vec.Vec.deref list) = ok (some w)) :
    Grows terms w.terms (cost (list.val.flatMap (·.terms.val))) := by
  rw [cost_flatMap]
  have := each_grows (alloc.vec.Vec.deref list) (fun w c =>
    ir.numbering.then_body w literals first (Slice.len (alloc.vec.Vec.deref list)) c) (·.terms)
    (fun c => cost c.terms.val) (fun _ => rfl) (fun c v v' hv => by
      simp only [ir.numbering.then_body, ir.numbering.write_body, bind_iff] at hv
      obtain ⟨_, -, _, -, _, -, o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨_, -, _, -, rfl⟩ := hv
        exact write_grows ho) h
  rwa [deref_val] at this

theorem write_parameters_grows {w w' : ir.numbering.Writing} {site : ir.numbering.Site}
    {list : alloc.vec.Vec ir.tree.Parameter}
    (h : ir.numbering.write_parameters w site (alloc.vec.Vec.deref list) = ok (some w')) :
    Grows w.terms w'.terms (cost (list.val.flatMap parameterTerms) + 2 * list.val.length) ∧
      Grows w.scopes w'.scopes list.val.length := by
  have hstep : ∀ c v v', ir.numbering.write_parameter v site c = ok (some v') →
      Grows v.terms v'.terms (cost (parameterTerms c) + 2) ∧ Grows v.scopes v'.scopes 1 := by
    intro c v v' hv
    simp only [ir.numbering.write_parameter, bind_iff] at hv
    obtain ⟨n, hn, g, hg, o, ho, hv⟩ := hv
    cases o with
    | none => simp at hv
    | some r =>
      simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
      obtain ⟨_, -, sc, hsc, _, -, _, -, _, -, rfl⟩ := hv
      refine ⟨?_, added_grows hsc⟩
      have h1 := (push_grows hn).trans (push_grows hg)
      simp only [ir.numbering.write_rules, bind_iff] at ho
      obtain ⟨od, hod, ho⟩ := ho
      cases od with
      | none => simp at ho
      | some d =>
        simp only [ir.numbering.write_owner, bind_iff] at ho
        obtain ⟨oo, hoo, ho⟩ := ho
        cases oo with
        | none => simp at ho
        | some ow =>
          simp only [bind_iff] at ho
          obtain ⟨op, hop, ho⟩ := ho
          cases op with
          | none => simp at ho
          | some p =>
            simp only [Result.ok.injEq, Option.some.injEq] at ho
            subst ho
            have h2 := h1.trans ((write_default_grows hod).trans
              ((write_default_grows hoo).trans (write_predicates_grows hop)))
            have e : cost (parameterTerms c) + 2 = 1 + 1 +
                (cost (c.default.toList.flatMap (·.val)) + (cost (c.owner.toList.flatMap (·.val)) +
                  cost (c.predicates.val.flatMap (·.condition.val)))) := by
              unfold parameterTerms
              rw [List.flatMap_append, cost_append, cost_append]
              omega
            rw [e]
            exact h2
  have h1 := each_grows (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_parameter w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.terms)
    (fun c => cost (parameterTerms c) + 2) (fun _ => rfl) (fun c v v' hv => (hstep c v v' hv).1) h
  have h2 := each_grows (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_parameter w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.scopes)
    (fun _ => 1) (fun _ => rfl) (fun c v v' hv => (hstep c v v' hv).2) h
  rw [deref_val] at h1 h2
  constructor
  · have e : (list.val.map fun c => cost (parameterTerms c) + 2).sum =
        cost (list.val.flatMap parameterTerms) + 2 * list.val.length := by
      rw [cost_flatMap]
      generalize list.val = l
      induction l with
      | nil => rfl
      | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rwa [e] at h1
  · simpa using h2

end Lemma.Proofs.ValidDefinitions
