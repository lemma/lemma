import Proofs.Flow

/-! The rules of the passes (`CORE.md` 6.6) for variables, parameters and projections. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request Specification

section

variable {p : Program} {request : Request} {frames : List Frame} {entries : List Entry}
  {m : Weight (analysisAt entries)}

/-! ## Elements -/

/-- The value of an entry is that of its place. -/
theorem Filled.fed (h : Filled p request frames entries) {k n : Nat} {pl : Place} {v : Val}
    (hf : Feeds entries k n pl v) : (analysisAt entries pl).outcome = .value v := by
  obtain ⟨e, he, rfl, hv⟩ := hf.entry
  rw [h.agree e (List.mem_of_getElem? he)]
  exact hv

/-- What a frame of the body of a list operator is made of. -/
theorem Filled.body (h : Filled p request frames entries) {k : Usize} {f : Frame}
    (hk : frames[k.val]? = some f) {e d : Usize} (hs : scopeAt p f = some (.Body e d)) :
    ∃ ψ j node each es x caller, f.origin = .Element ⟨ψ, e⟩ j ∧ ψ.val < frames.length ∧
      p.terms.val[e.val]? = some node ∧ node.term = .Each each ∧
      frames[ψ.val]? = some caller ∧ caller.scope = node.scope ∧
      (analysisAt entries ⟨ψ, each.list⟩).outcome = .value (.list es) ∧ es[j.val]? = some x ∧
      IsElement frames k ⟨ψ, e⟩ j each.scope x := by
  obtain ⟨⟨ψ, e'⟩, j, caller, node, each, list, ho, rfl, hc, -, hn, ht, hcs, -, -⟩ :=
    h.tree.atBody hk hs
  obtain ⟨node', each', n, es, x, hn', ht', hfe, hx, hel⟩ := (h.born k f hk).element _ _ ho
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  obtain rfl := Term.Each.inj (ht.symm.trans ht')
  exact ⟨ψ, j, node, each, es, x, caller, ho, (List.getElem?_eq_some_iff.mp hc).1, hn, ht, hc, hcs,
    h.fed hfe, hx, hel⟩

theorem total_element (h : Filled p request frames entries) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {k : Usize} (ht : node.term = .Binder k)
    {o d : Usize} (hs : p.scopes.val[node.scope.val]? = some (.Body o d)) {outer : Node}
    (hon : p.terms.val[o.val]? = some outer) {each : Each} (hot : outer.term = .Each each)
    (hk : k.val = (variablesOf p outer.scope).length) :
    totalOf m frames e ≤ totalOf m frames each.list := by
  rw [total_slots m frames each.list]
  unfold totalOf total
  refine sum_le_of_once (R := fun φ x => ∃ f ψ u, frames[φ]? = some f ∧ f.scope = node.scope ∧
    f.origin = .Element ⟨ψ, o⟩ u ∧ ψ.val = x.1 ∧ u.val = x.2) (fun φ hφ hne => ?_) ?_
  · have hφ' := Finset.mem_range.mp hφ
    obtain ⟨v, n, frame, reads, hv, hn', hf, hfs, hr⟩ := h.counted hφ' hne
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    have hi : (index φ).val = φ := index_lt h.small hφ'
    have hsc : scopeAt p frame = some (.Body o d) := by rw [scopeAt, hfs]; exact hs
    obtain ⟨ψ, j, outer', each', es, x, caller, ho, hψ, hon', hot', hc, hcs, hes, hx, hel⟩ :=
      h.body (k := index φ) (by rw [hi]; exact hf) hsc
    obtain rfl := Option.some.inj (hon.symm.trans hon')
    obtain rfl := Term.Each.inj (hot.symm.trans hot')
    obtain ⟨f', c', hf', hc', -, -, -, -, -, b, hvs, hb⟩ := hel
    rw [hi] at hf'
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    obtain ⟨s, hok⟩ := h.each ψ.val caller hc
    have hcount := hok.bounds.count
    rw [hcs] at hcount
    rw [ht] at hr
    obtain ⟨f2, b', hf2, hb', hforce⟩ := hr
    simp only at hf2
    rw [hi] at hf2
    obtain rfl := Option.some.inj (hf.symm.trans hf2)
    rw [hvs, hk, ← hcount, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hb'
    obtain rfl : b = b' := by simpa using hb'
    obtain ⟨h1, h2⟩ := total_index hψ each.list
    have hjm : j.val ∈ Finset.range (Usize.max + 1) := Finset.mem_range.mpr (by scalar_tac)
    refine ⟨(ψ.val, j.val), Finset.mem_product.mpr ⟨h1, hjm⟩, ⟨frame, ψ, j, hf, hfs, ho, rfl, rfl⟩,
      ?_⟩
    simp only [h2, hes, Weight.slot, hx, Option.map_some, Option.getD_some]
    have hout : (analysisAt entries ⟨index φ, e⟩).outcome =
        (force (analysisAt entries) x).1.outcome := by
      rw [← hb, ← hforce]
    rw [hout]
    exact h.forced m hes (List.mem_of_getElem? hx)
  · rintro φ hφ φ' hφ' x ⟨f, ψ, u, hf, hfs, ho, h1, h2⟩ ⟨f', ψ', u', hf', hfs', ho', h1', h2'⟩
    obtain rfl : ψ = ψ' := UScalar.eq_of_val_eq (h1.trans h1'.symm)
    obtain rfl : u = u' := UScalar.eq_of_val_eq (h2.trans h2'.symm)
    exact h.tree.once _ _ _ _ hf hf' (hfs.trans hfs'.symm) (ho.trans ho'.symm)

/-- The frames of the body of a list operator are no more than the elements of its lists. -/
theorem body_frames_le (h : Filled p request frames entries) {more : List Frame}
    (tree : FrameTree p request more) {s : Nat} {o d : Usize}
    (hs : p.scopes.val[s]? = some (.Body o d)) {each : Each}
    (hel : ∀ (k : Nat) f ψ j, more[k]? = some f → f.scope.val = s → f.origin = .Element ⟨ψ, o⟩ j →
      ∃ es, (analysisAt entries ⟨ψ, each.list⟩).outcome = .value (.list es) ∧ j.val < es.length) :
    framesAt more s ≤ totalOf (lengthWeight (analysisAt entries)) frames each.list := by
  rw [total_slots]
  unfold framesAt
  rw [Finset.card_eq_sum_ones]
  refine sum_le_of_once (R := fun φ x => ∃ f ψ u, more[φ]? = some f ∧ f.scope.val = s ∧
    f.origin = .Element ⟨ψ, o⟩ u ∧ ψ.val = x.1 ∧ u.val = x.2) (fun φ hφ _ => ?_) ?_
  · obtain ⟨f, hf, hfs, hat⟩ := mem_framesAt hs hφ
    obtain ⟨⟨ψ, o'⟩, j, caller, node, each', list, ho, rfl, -⟩ := tree.atBody hf hat
    obtain ⟨es, hes, hj⟩ := hel φ f ψ j hf hfs ho
    obtain ⟨-, fr, -, hfr, -⟩ := h.ruled _ _ hes
    obtain ⟨h1, h2⟩ := total_index (List.getElem?_eq_some_iff.mp hfr).1 each.list
    have hjm : j.val ∈ Finset.range (Usize.max + 1) := Finset.mem_range.mpr (by scalar_tac)
    refine ⟨(ψ.val, j.val), Finset.mem_product.mpr ⟨h1, hjm⟩, ⟨f, ψ, j, hf, hfs, ho, rfl, rfl⟩, ?_⟩
    simp only [h2, hes, Weight.slot, List.getElem?_eq_getElem hj, Option.map_some,
      Option.getD_some, lengthWeight]
    exact Nat.le_refl 1
  · rintro φ hφ φ' hφ' x ⟨f, ψ, u, hf, hfs, ho, h1, h2⟩ ⟨f', ψ', u', hf', hfs', ho', h1', h2'⟩
    obtain rfl : ψ = ψ' := UScalar.eq_of_val_eq (h1.trans h1'.symm)
    obtain rfl : u = u' := UScalar.eq_of_val_eq (h2.trans h2'.symm)
    exact tree.once _ _ _ _ hf hf' (UScalar.eq_of_val_eq (hfs.trans hfs'.symm)) (ho.trans ho'.symm)

/-! ## Parameters -/

/-- What a parameter counts for before its predicates, in an instance frame. -/
noncomputable def rawOut (p : Program) (request : Request) (frames : List Frame)
    {entries : List Entry} (m : Weight (analysisAt entries)) (d x : Usize) (P : Parameter) (i : Nat) :
    Nat :=
  open Classical in
  match frames[i]? with
  | some f => if scopeAt p f = some (.Definition d) then
      m.out (Specification.raw p request (analysisAt entries) f P ⟨index i, P.term⟩ x).reading.outcome
    else 0
  | none => 0

theorem rawOut_eq {d x : Usize} {P : Parameter} {i : Nat} {f : Frame} (hf : frames[i]? = some f)
    (hs : scopeAt p f = some (.Definition d)) : rawOut p request frames m d x P i =
      m.out (Specification.raw p request (analysisAt entries) f P ⟨index i, P.term⟩
        x).reading.outcome := by
  simp [rawOut, hf, hs]

theorem rawOut_some {d x : Usize} {P : Parameter} {i : Nat}
    (h : rawOut p request frames m d x P i ≠ 0) : ∃ f, frames[i]? = some f ∧
      scopeAt p f = some (.Definition d) := by
  unfold rawOut at h
  split at h
  · rename_i f hf
    split_ifs at h with hs
    · exact ⟨f, hf, hs⟩
    · exact absurd rfl h
  · exact absurd rfl h

/-- What the arguments that bind a parameter count for, in an instance frame. -/
noncomputable def argumentOut (p : Program) (frames : List Frame) {entries : List Entry}
    (m : Weight (analysisAt entries)) (d x : Usize) (i : Nat) : Nat :=
  open Classical in
  match frames[i]? with
  | some f => if scopeAt p f = some (.Definition d) then
      match argumentPlace p f (index i) x with
      | some a => m.out (analysisAt entries a).outcome
      | none => 0
    else 0
  | none => 0

theorem rawOut_le {d x : Usize} {P : Parameter} {i : Nat} :
    rawOut p request frames m d x P i ≤ m.out (analysisAt entries ⟨index i, P.given⟩).outcome +
      (P.default.toList.map fun t => m.out (analysisAt entries ⟨index i, t⟩).outcome).sum +
      argumentOut p frames m d x i := by
  by_cases hne : rawOut p request frames m d x P i = 0
  · rw [hne]; exact Nat.zero_le _
  obtain ⟨f, hf, hs⟩ := rawOut_some hne
  rw [rawOut_eq hf hs]
  unfold argumentOut Specification.raw
  simp only [hf, hs, ite_true]
  cases argumentPlace p f (index i) x with
  | some a => simp only; omega
  | none =>
    simp only
    cases provided request f x with
    | some g => simp only; omega
    | none =>
      simp only
      cases hd : P.default with
      | some t => simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      | none => simp only; omega

theorem argumentOut_some {d x : Usize} {i : Nat} (h : argumentOut p frames m d x i ≠ 0) :
    ∃ f a, frames[i]? = some f ∧ scopeAt p f = some (.Definition d) ∧
      argumentPlace p f (index i) x = some a ∧
      argumentOut p frames m d x i = m.out (analysisAt entries a).outcome := by
  unfold argumentOut at h ⊢
  split at h
  · rename_i f hf
    split_ifs at h with hs
    · split at h
      · rename_i a ha
        exact ⟨f, a, hf, hs, ha, by simp [hs]⟩
      · exact absurd rfl h
    · exact absurd rfl h
  · exact absurd rfl h

/-- The argument that a place is of. -/
theorem argumentPlace_some {f : Frame} {i x : Usize} {a : Place}
    (h : argumentPlace p f i x = some a) : ∃ pl node application arg, f.origin = .Application pl ∧
      p.terms.val[pl.term.val]? = some node ∧ node.term = .Apply application ∧
      argumentOf application.arguments.val x = some arg ∧
      a = ⟨if arg.literal then i else pl.frame, arg.term⟩ := by
  unfold argumentPlace at h
  split at h
  · rename_i pl ho
    split at h
    · rename_i node hn
      split at h
      · rename_i application ht
        obtain ⟨arg, harg, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨pl, node, application, arg, ho, hn, ht, harg, rfl⟩
      · cases h
    · cases h
  · cases h

theorem total_arguments (h : Filled p request frames entries)
    {d x : Usize} {definition : Definition} (hd : p.definitions.val[d.val]? = some definition)
    {P : Parameter} (hP : definition.parameters.val[x.val]? = some P) :
    ∑ i ∈ Finset.range frames.length, argumentOut p frames m d x i ≤
      (p.terms.val.map (argumentsOf p (fun e => totalOf m frames (index e)) P.term)).sum := by
  classical
  have hrange : (p.terms.val.map (argumentsOf p (fun e => totalOf m frames (index e)) P.term)).sum =
      ∑ t ∈ Finset.range p.terms.val.length, ((p.terms.val[t]?).map
        (argumentsOf p (fun e => totalOf m frames (index e)) P.term)).getD 0 := by
    generalize p.terms.val = l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l a ih =>
      rw [List.map_append, List.sum_append, List.length_append, List.length_singleton,
        Finset.sum_range_succ, ih]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [List.getElem?_append_left (Finset.mem_range.mp ht)]
      · simp
  rw [hrange]
  -- the frames by the application that makes their instance
  let by' (i t : Nat) : Prop := ∃ f pl, frames[i]? = some f ∧ f.origin = .Application pl ∧
    pl.term.val = t
  have h1 : ∑ i ∈ Finset.range frames.length, argumentOut p frames m d x i ≤
      ∑ i ∈ Finset.range frames.length, ∑ t ∈ Finset.range p.terms.val.length,
        if by' i t then argumentOut p frames m d x i else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hne : argumentOut p frames m d x i = 0
    · rw [hne]; exact Nat.zero_le _
    obtain ⟨f, a, hf, hs, ha, -⟩ := argumentOut_some hne
    obtain ⟨pl, node, application, arg, ho, hn, -⟩ := argumentPlace_some ha
    have hb : by' i pl.term.val := ⟨f, pl, hf, ho, rfl⟩
    have := Finset.single_le_sum (f := fun t => if by' i t then argumentOut p frames m d x i else 0)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
    simpa [hb] using this
  refine h1.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t ht => ?_
  have htl := Finset.mem_range.mp ht
  rw [List.getElem?_eq_getElem htl]
  simp only [Option.map_some, Option.getD_some]
  by_cases hz : ∑ i ∈ Finset.range frames.length,
      (if by' i t then argumentOut p frames m d x i else 0) = 0
  · rw [hz]; exact Nat.zero_le _
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  split_ifs at hi₀ with hb₀
  swap
  · exact absurd rfl hi₀
  obtain ⟨f₀, a₀, hf₀, hs₀, ha₀, -⟩ := argumentOut_some hi₀
  obtain ⟨pl₀, node, application, arg, ho₀, hn₀, htn, harg, -⟩ := argumentPlace_some ha₀
  obtain ⟨f₁, pl₁, hf₁, ho₁, ht₁⟩ := hb₀
  obtain rfl := Option.some.inj (hf₀.symm.trans hf₁)
  obtain rfl := Origin.Application.inj (ho₀.symm.trans ho₁)
  have hnode : p.terms.val[t] = node := by
    have := hn₀
    rw [ht₁, List.getElem?_eq_getElem htl] at this
    exact Option.some.inj this
  rw [hnode]
  -- the definition of the application
  have happ : application.definition = d := by
    have hmade := h.tree.atDefinition hf₀ hs₀
    rw [ho₀] at hmade
    obtain ⟨n, app, c, hn, hta, hda, -⟩ := hmade
    obtain rfl := Option.some.inj (hn₀.symm.trans hn)
    obtain rfl := Term.Apply.inj (htn.symm.trans hta)
    exact hda
  have hbound : boundTerm p application arg = some P.term := by
    have hx : arg.parameter = x := by
      have := List.find?_some harg
      simpa using this
    simp [boundTerm, happ, hd, hx, hP]
  have hmem : arg ∈ application.arguments.val := List.mem_of_find?_eq_some harg
  have hone : totalOf m frames arg.term ≤
      argumentsOf p (fun e => totalOf m frames (index e)) P.term node := by
    unfold argumentsOf
    rw [htn]
    simp only [index_usize]
    refine List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨arg, ?_, rfl⟩)
    exact List.mem_filter.mpr ⟨hmem, by simp [hbound]⟩
  refine le_trans ?_ hone
  unfold totalOf total
  refine sum_le_of_once (R := fun i k => ∃ f pl, frames[i]? = some f ∧
    scopeAt p f = some (.Definition d) ∧ f.origin = .Application pl ∧ pl.term.val = t ∧
    k = if arg.literal then i else pl.frame.val) (fun i hi hne => ?_) ?_
  · split_ifs at hne with hb
    swap
    · exact absurd rfl hne
    obtain ⟨f, a, hf, hs, ha, hout⟩ := argumentOut_some hne
    obtain ⟨pl, n, app, arg', ho, hn, hta, harg', rfl⟩ := argumentPlace_some ha
    obtain ⟨f', pl', hf', ho', ht'⟩ := hb
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    obtain rfl := Origin.Application.inj (ho.symm.trans ho')
    obtain rfl : n = node := by
      rw [ht', List.getElem?_eq_getElem htl, hnode] at hn
      exact (Option.some.inj hn).symm
    obtain rfl := Term.Apply.inj (htn.symm.trans hta)
    obtain rfl := Option.some.inj (harg.symm.trans harg')
    have hil := Finset.mem_range.mp hi
    rw [ite_eq_left ⟨f, pl, hf, ho, ht'⟩, hout]
    by_cases hlit : arg.literal = true
    · refine ⟨i, hi, ⟨f, pl, hf, hs, ho, ht', by simp [hlit]⟩, ?_⟩
      simp [hlit]
    · have hpl : pl.frame.val < frames.length := by
        have hmade := h.tree.atDefinition hf hs
        rw [ho] at hmade
        obtain ⟨-, -, c, -, -, -, hc, -⟩ := hmade
        exact (List.getElem?_eq_some_iff.mp hc).1
      obtain ⟨h1, h2⟩ := total_index hpl arg.term
      refine ⟨pl.frame.val, h1, ⟨f, pl, hf, hs, ho, ht', by simp [hlit]⟩, ?_⟩
      rw [h2]
      simp [hlit]
  · rintro i hi i' hi' k ⟨f, pl, hf, hs, ho, ht', hk⟩ ⟨f', pl', hf', hs', ho', ht'', hk'⟩
    by_cases hlit : arg.literal = true
    · simp only [hlit, ite_true] at hk hk'
      rw [← hk, ← hk']
    · simp only [hlit] at hk hk'
      have hpl : pl = pl' := by
        obtain ⟨a, b⟩ := pl
        obtain ⟨a', b'⟩ := pl'
        have e1 : a.val = a'.val := by simpa using hk.symm.trans hk'
        have e2 : b.val = b'.val := ht'.trans ht''.symm
        rw [UScalar.eq_of_val_eq e1, UScalar.eq_of_val_eq e2]
      exact instance_once h.tree hf hf' hs hs' (by rw [ho, ho', hpl])

theorem total_source (h : Filled p request frames entries)
    {d x : Usize} {definition : Definition} (hd : p.definitions.val[d.val]? = some definition)
    {P : Parameter} (hP : definition.parameters.val[x.val]? = some P) :
    ∑ i ∈ Finset.range frames.length, rawOut p request frames m d x P i ≤
      sourceNumber p (fun e => totalOf m frames (index e)) P := by
  refine (Finset.sum_le_sum fun i _ => rawOut_le).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  unfold sourceNumber
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (total_arguments h hd hP)
  · simp only [index_usize]
    exact Nat.le_refl _
  · unfold sumOf
    simp only [index_usize]
    cases P.default with
    | none => simp
    | some t => simp [totalOf, total]

/-- The value of a parameter is what it is before its predicates. -/
theorem parameter_raw {place : Place} {x : Usize} {a : Reading} {reads : List (Place × Bool)}
    (hr : ParameterRule p request frames (analysisAt entries) place x a reads) {v : Val}
    (hv : a.outcome = .value v) : ∃ frame definition P, frames[place.frame.val]? = some frame ∧
      definitionAt p frames place.frame = some definition ∧
      definition.parameters.val[x.val]? = some P ∧
      (Specification.raw p request (analysisAt entries) frame P place x).reading.outcome =
        .value v := by
  obtain ⟨frame, definition, P, h1, h2, h3, h4⟩ := hr
  refine ⟨frame, definition, P, h1, h2, h3, ?_⟩
  simp only at h4
  rcases h4 with ⟨-, rfl, -⟩ | ⟨u, k, hu, -, -, rfl, -⟩
  · exact hv
  · simp only [dependent, Explanation.analysis_outcome] at hv
    rw [strict_const hv]
    exact hu

theorem definition_at {k : Usize} {f : Frame} {d : Usize}
    {definition : Definition} (hf : frames[k.val]? = some f)
    (hs : scopeAt p f = some (.Definition d)) (hd : p.definitions.val[d.val]? = some definition) :
    definitionAt p frames k = some definition := by
  unfold scopeAt at hs
  simp [definitionAt, hf, hs, definitionOf, hd]

theorem total_parameter (h : Filled p request frames entries)
    {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {x : Usize}
    (ht : node.term = .Parameter x) {d : Usize}
    (hs : p.scopes.val[node.scope.val]? = some (.Definition d)) {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) {P : Parameter}
    (hP : definition.parameters.val[x.val]? = some P) :
    totalOf m frames e ≤ sourceNumber p (fun e => totalOf m frames (index e)) P := by
  refine le_trans (Finset.sum_le_sum fun φ hφ => ?_) (total_source h hd hP)
  by_cases hne : m.out (analysisAt entries ⟨index φ, e⟩).outcome = 0
  · rw [hne]; exact Nat.zero_le _
  obtain ⟨v, n, frame, reads, hv, hn', hf, hfs, hr⟩ := h.counted (Finset.mem_range.mp hφ) hne
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  rw [ht] at hr
  obtain ⟨f, D, P', hf', hD, hP', hraw⟩ := parameter_raw hr hv
  have hi := index_lt h.small (Finset.mem_range.mp hφ)
  simp only at hf'
  rw [hi] at hf'
  obtain rfl := Option.some.inj (hf.symm.trans hf')
  have hsc : scopeAt p frame = some (.Definition d) := by rw [scopeAt, hfs]; exact hs
  have := definition_at (k := index φ) (by rw [hi]; exact hf) hsc hd
  simp only at hD
  rw [this] at hD
  obtain rfl := Option.some.inj hD
  obtain rfl := Option.some.inj (hP.symm.trans hP')
  rw [rawOut_eq hf hsc, hv]
  have : Specification.raw p request (analysisAt entries) frame P ⟨index φ, P.term⟩ x =
      Specification.raw p request (analysisAt entries) frame P ⟨index φ, e⟩ x := rfl
  rw [this, hraw]

theorem total_refined (h : Filled p request frames entries) (hp : Premises p)
    {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {k : Usize}
    (ht : node.term = .Binder k) {d x : Usize}
    (hs : p.scopes.val[node.scope.val]? = some (.Predicate d x)) {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) {P : Parameter}
    (hP : definition.parameters.val[x.val]? = some P) :
    totalOf m frames e ≤ sourceNumber p (fun e => totalOf m frames (index e)) P := by
  refine le_trans ?_ (total_source h hd hP)
  unfold totalOf total
  refine sum_le_of_once (R := fun φ i => ∃ f pl, frames[φ]? = some f ∧ f.scope = node.scope ∧
    f.origin = .Predicate pl ∧ pl.term = P.term ∧ pl.frame.val = i) (fun φ hφ hne => ?_) ?_
  · obtain ⟨v, n, frame, reads, hv, hn', hf, hfs, hr⟩ := h.counted (Finset.mem_range.mp hφ) hne
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    have hi := index_lt h.small (Finset.mem_range.mp hφ)
    have hsc : scopeAt p frame = some (.Predicate d x) := by rw [scopeAt, hfs]; exact hs
    obtain ⟨pl, c0, D0, P0, ho, hc0, -, hcs0, hD0, hP0, ht0, -⟩ := h.tree.atPredicate hf hsc
    obtain rfl := Option.some.inj (hd.symm.trans hD0)
    obtain rfl := Option.some.inj (hP.symm.trans hP0)
    obtain ⟨c, d', D, x', P', s, l, u, hc, hcs, hD, hP', hpt, hraw, hfeed, hpred⟩ :=
      (h.born (index φ) frame (by rw [hi]; exact hf)).predicate pl ho
    obtain rfl := Option.some.inj (hc0.symm.trans hc)
    obtain rfl := Scope.Definition.inj (Option.some.inj (hcs0.symm.trans hcs))
    obtain rfl := Option.some.inj (hd.symm.trans hD)
    -- the parameter is that of the scope
    have hterm : ∀ {y : Usize} {Q : Parameter}, definition.parameters.val[y.val]? = some Q →
        ∃ n, p.terms.val[Q.term.val]? = some n ∧ n.term = .Parameter y := by
      intro y Q hQ
      obtain ⟨⟨-, -, -, -, -, hps, -⟩, -⟩ := premises_definition hp hd
      obtain ⟨⟨n, hn, -, hnt⟩, -⟩ := hps y Q hQ
      exact ⟨n, hn, hnt⟩
    obtain rfl : x' = x := by
      obtain ⟨n1, hn1, ht1⟩ := hterm hP
      obtain ⟨n2, hn2, ht2⟩ := hterm hP'
      rw [← hpt, ht0, hn1] at hn2
      obtain rfl := Option.some.inj hn2
      exact (Term.Parameter.inj (ht1.symm.trans ht2)).symm
    obtain rfl := Option.some.inj (hP.symm.trans hP')
    obtain ⟨g, c', hg, -, -, -, -, -, -, w, hgv, hw⟩ := hpred
    rw [hi] at hg
    obtain rfl := Option.some.inj (hf.symm.trans hg)
    rw [ht] at hr
    obtain ⟨f2, b, hf2, hb, hforce⟩ := hr
    simp only at hf2
    rw [hi] at hf2
    obtain rfl := Option.some.inj (hf.symm.trans hf2)
    have hbw : b = .Ready w := by
      rw [hgv] at hb
      cases hk : k.val with
      | zero => rw [hk] at hb; simpa using hb.symm
      | succ j => rw [hk] at hb; simp at hb
    have hout : (analysisAt entries ⟨index φ, e⟩).outcome = .value u := by
      have : analysisAt entries ⟨index φ, e⟩ =
          (force (analysisAt entries) (Specification.bound b)).1 := by rw [← hforce]
      rw [this, hbw]
      simp [Specification.bound, force, settledValue, hw]
    have hplv : (Specification.raw p request (analysisAt entries) c0 P pl x').reading.outcome =
        .value u := by
      obtain ⟨s', hs'⟩ := raw_place p request c0 P pl x'
      obtain ⟨h1, h2⟩ := hs' (analysisAt entries)
      have h3 := hraw (analysisAt entries)
      rw [h2] at h3
      have hss : s' = s := by simpa using h3
      rw [h1, hss]
      exact h.fed hfeed
    obtain ⟨h1, h2⟩ := total_index (List.getElem?_eq_some_iff.mp hc0).1 P.term
    refine ⟨pl.frame.val, h1, ⟨frame, pl, hf, hfs, ho, ht0, rfl⟩, ?_⟩
    rw [rawOut_eq hc0 hcs0, hout, h2]
    have : Specification.raw p request (analysisAt entries) c0 P ⟨pl.frame, P.term⟩ x' =
        Specification.raw p request (analysisAt entries) c0 P pl x' := rfl
    rw [this, hplv]
  · rintro φ hφ φ' hφ' i ⟨f, pl, hf, hfs, ho, h1, h2⟩ ⟨f', pl', hf', hfs', ho', h1', h2'⟩
    have hpl : pl = pl' := by
      obtain ⟨a, b⟩ := pl
      obtain ⟨a', b'⟩ := pl'
      simp only at h1 h2 h1' h2'
      rw [UScalar.eq_of_val_eq (h2.trans h2'.symm), h1, h1']
    exact h.tree.once _ _ _ _ hf hf' (hfs.trans hfs'.symm) (by rw [ho, ho', hpl])

/-! ## Projections -/

/-- A value of an instance type is an instance of one of its definitions. -/
theorem Filled.instance_value (h : Filled p request frames entries) {pl : Place} {v : Val}
    (hv : (analysisAt entries pl).outcome = .value v) {node : Node}
    (hn : p.terms.val[pl.term.val]? = some node) (hl : node.ty.list = none)
    {ds : alloc.vec.Vec Usize} (hb : BaseFits node.ty.base (.Instance ds)) :
    ∃ i g d, v = .instance i ∧ frames[i.val]? = some g ∧ scopeAt p g = some (.Definition d) ∧
      d ∈ ds.val := by
  obtain ⟨w, rfl, hw⟩ := h.typed pl v node hv hn
  generalize node.ty = T at hl hb hw
  cases hw with
  | list hll => exact absurd hl hll
  | item _ hi =>
    generalize T.base = B at hb hi
    cases hb with
    | instance' q =>
      cases hi with
      | instance' q1 q2 q3 => exact ⟨_, _, _, rfl, q1, q2, q _ q3⟩
      | _ => simp_all [baseKind]
    | rowInstance q =>
      cases hi with
      | row q1 q2 => exact ⟨_, _, _, rfl, q1, q2, q⟩
      | _ => simp_all [baseKind]

theorem total_project (h : Filled p request frames entries) (hp : Premises p)
    {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {a label : Usize}
    {ds : alloc.vec.Vec Usize} (ht : node.term = .Project a label ds) {uses : Nat}
    (hu : ∀ w, totalOf (useWeight (analysisAt entries) w) frames a ≤ uses) :
    totalOf m frames e ≤ uses *
      (ds.val.map (labelNumber p (fun e => totalOf m frames (index e)) label)).sum := by
  classical
  have hty := (premises_term hp hn).2.2.2
  simp only [Typed, ht] at hty
  obtain ⟨⟨operand, hon, hol, hob⟩, -⟩ := hty
  -- what the field of an instance of a definition counts for
  let fieldOut (d : Usize) (i : Nat) : Nat := match frames[i]?, p.definitions.val[d.val]? with
    | some g, some D => if scopeAt p g = some (.Definition d) then match fieldOf D label with
      | some f => m.out (analysisAt entries ⟨index i, f.2.2⟩).outcome
      | none => 0
      else 0
    | _, _ => 0
  let field (i : Nat) : Nat := (ds.val.map fun d => fieldOut d i).sum
  -- the instance that a frame reads
  let inst (φ : Nat) : Nat := match instanceOf (analysisAt entries ⟨index φ, a⟩) with
    | some i => i.val
    | none => 0
  have hread : ∀ φ < frames.length, m.out (analysisAt entries ⟨index φ, e⟩).outcome ≠ 0 →
      ∃ i g d D f, (analysisAt entries ⟨index φ, a⟩).outcome = .value (.instance i) ∧
        instanceOf (analysisAt entries ⟨index φ, a⟩) = some i ∧
        frames[i.val]? = some g ∧ scopeAt p g = some (.Definition d) ∧ d ∈ ds.val ∧
        p.definitions.val[d.val]? = some D ∧
        fieldOf D label = some f ∧
        (analysisAt entries ⟨index φ, e⟩).outcome =
          (analysisAt entries ⟨i, f.2.2⟩).outcome := by
    intro φ hφ hne
    obtain ⟨v, n, frame, reads, hv, hn', hf, hfs, hr⟩ := h.counted hφ hne
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    rw [ht] at hr
    simp only [Rule, ProjectRule] at hr
    split at hr
    · rename_i hnone
      rw [hr.1] at hv
      obtain ⟨i, g, d, rfl, -⟩ := h.instance_value hv hon hol hob
      simp [instanceOf, hv] at hnone
    · rename_i i hi
      obtain ⟨D, f, hD, hfld, ha, -⟩ := hr
      have hvi := instanceOf_some hi
      obtain ⟨i', g, d, hii, hg, hgs, hd⟩ := h.instance_value hvi hon hol hob
      obtain rfl := Val.instance.inj hii
      obtain ⟨DD, hDD, -⟩ := h.tree.own _ g d hg hgs
      have := definition_at hg hgs hDD
      rw [this] at hD
      obtain rfl := Option.some.inj hD
      refine ⟨i, g, d, DD, f, hvi, hi, hg, hgs, hd, hDD, hfld, ?_⟩
      rw [ha]
      simp only [dependent, Explanation.analysis_outcome]
  have hone : totalOf m frames e ≤ uses * ∑ i ∈ Finset.range frames.length, field i := by
    unfold totalOf total
    refine sum_le_of_most (j := inst) (fun φ hφ hne => ?_) fun k hk u hus hall => ?_
    · obtain ⟨i, g, d, D, f, -, hi, hg, hgs, hd, hD, hfld, hout⟩ :=
        hread φ (Finset.mem_range.mp hφ) hne
      have hinst : inst φ = i.val := by simp [inst, hi]
      rw [hinst]
      refine ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hg).1, ?_⟩
      have hfo : fieldOut d i.val = m.out (analysisAt entries ⟨i, f.2.2⟩).outcome := by
        simp [fieldOut, hg, hD, hgs, hfld, index_usize]
      rw [hout, ← hfo]
      exact List.single_le_sum (by simp) _ (List.mem_map_of_mem hd)
    · refine le_trans ?_ (hu (index k))
      unfold totalOf total
      rw [Finset.card_eq_sum_ones]
      refine (Finset.sum_le_sum fun φ hφ => ?_).trans
        (Finset.sum_le_sum_of_subset hus)
      obtain ⟨hne, hkφ⟩ := hall φ hφ
      obtain ⟨i, g, d, D, f, hvi, hi, -⟩ := hread φ (Finset.mem_range.mp (hus hφ)) hne
      have hinst : inst φ = i.val := by simp [inst, hi]
      rw [hinst] at hkφ
      rw [← hkφ, index_usize, hvi]
      simp [Weight.out, Weight.of, useWeight]
  refine hone.trans (Nat.mul_le_mul_left _ ?_)
  -- the fields of the instances of the definitions
  have hd : ∀ d : Usize, ∑ i ∈ Finset.range frames.length, fieldOut d i ≤
      labelNumber p (fun e => totalOf m frames (index e)) label d := by
    intro d
    cases hD : p.definitions.val[d.val]? with
    | none =>
      refine le_of_eq_of_le (Finset.sum_eq_zero fun i _ => ?_) (Nat.zero_le _)
      simp only [fieldOut, hD]
      split <;> simp_all
    | some D =>
      cases hfld : fieldOf D label with
      | none =>
        refine le_of_eq_of_le (Finset.sum_eq_zero fun i _ => ?_) (Nat.zero_le _)
        simp only [fieldOut, hD]
        split <;> simp_all
      | some f =>
        have : labelNumber p (fun e => totalOf m frames (index e)) label d =
            totalOf m frames f.2.2 := by
          simp [labelNumber, hD, hfld, index_usize]
        rw [this]
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [fieldOut, hD]
        cases frames[i]? with
        | none => exact Nat.zero_le _
        | some g =>
          simp only
          split_ifs
          · rw [hfld]
          · exact Nat.zero_le _
  have hswap : ∑ i ∈ Finset.range frames.length, field i =
      (ds.val.map fun d => ∑ i ∈ Finset.range frames.length, fieldOut d i).sum := by
    simp only [field]
    generalize ds.val = l
    induction l with
    | nil => simp
    | cons d l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  rw [hswap]
  exact List.sum_le_sum fun d _ => hd d

end

end Lemma.Proofs
