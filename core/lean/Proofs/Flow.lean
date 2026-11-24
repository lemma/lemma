import Proofs.Weights

/-! The rules of the passes (`CORE.md` 6.6): what the values of a term count for is at most what its
rule gives. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs Specification

section

variable {p : Program} {request : Request} {frames : List Frame} {entries : List Entry}
  {m : Weight (analysisAt entries)}

/-- What the values of a term count for, in all frames. -/
noncomputable abbrev totalOf (m : Weight (analysisAt entries)) (frames : List Frame) (e : Usize) :
    Nat := total m frames.length e

/-- A frame in which a term has a value that counts. -/
theorem Filled.counted (h : Filled p request frames entries) {φ : Nat} (hφ : φ < frames.length)
    {e : Usize} (hne : m.out (analysisAt entries ⟨index φ, e⟩).outcome ≠ 0) :
    ∃ v node frame reads, (analysisAt entries ⟨index φ, e⟩).outcome = .value v ∧
      p.terms.val[e.val]? = some node ∧ frames[φ]? = some frame ∧ frame.scope = node.scope ∧
      Rule p request frames (analysisAt entries) ⟨index φ, e⟩ (analysisAt entries ⟨index φ, e⟩)
        reads node.term := by
  obtain ⟨v, hv⟩ := m.out_value hne
  obtain ⟨node, frame, hn, hf, hs, reads, hr⟩ := h.ruled _ v hv
  simp only at hn hf
  rw [index_lt h.small hφ] at hf
  exact ⟨v, node, frame, reads, hv, hn, hf, hs, hr⟩

/-- A place whose frame is one of them is one of the sum. -/
theorem total_index {φ : Usize} (hφ : φ.val < frames.length) (e : Usize) :
    φ.val ∈ Finset.range frames.length ∧ (⟨index φ.val, e⟩ : Place) = ⟨φ, e⟩ := by
  rw [index_usize]
  exact ⟨Finset.mem_range.mpr hφ, rfl⟩

/-- When every value of a term counts for no more than one of another term, in another frame each
time. -/
theorem total_le (h : Filled p request frames entries) {e e' : Usize} {R : Nat → Usize → Prop}
    (goes : ∀ φ < frames.length, m.out (analysisAt entries ⟨index φ, e⟩).outcome ≠ 0 →
      ∃ ψ : Usize, R φ ψ ∧ m.out (analysisAt entries ⟨index φ, e⟩).outcome ≤
        m.out (analysisAt entries ⟨ψ, e'⟩).outcome)
    (once : ∀ φ < frames.length, ∀ φ' < frames.length, ∀ ψ, R φ ψ → R φ' ψ → φ = φ') :
    totalOf m frames e ≤ totalOf m frames e' := by
  unfold totalOf total
  refine sum_le_of_once (R := fun φ k => ∃ ψ : Usize, ψ.val = k ∧ R φ ψ) (fun φ hφ hne => ?_) ?_
  · obtain ⟨ψ, hR, hle⟩ := goes φ (Finset.mem_range.mp hφ) hne
    have hψ : m.out (analysisAt entries ⟨ψ, e'⟩).outcome ≠ 0 := by omega
    obtain ⟨v, hv⟩ := m.out_value hψ
    obtain ⟨-, f, -, hf, -⟩ := h.ruled _ v hv
    have hl := (List.getElem?_eq_some_iff.mp hf).1
    obtain ⟨h1, h2⟩ := total_index hl e'
    exact ⟨ψ.val, h1, ⟨ψ, rfl, hR⟩, by rw [h2]; exact hle⟩
  · rintro φ hφ φ' hφ' k ⟨ψ, rfl, hR⟩ ⟨ψ', hψ, hR'⟩
    obtain rfl : ψ' = ψ := UScalar.eq_of_val_eq hψ
    exact once φ (Finset.mem_range.mp hφ) φ' (Finset.mem_range.mp hφ') _ hR hR'

/-- The same, in the frame itself. -/
theorem total_same {e e' : Usize}
    (goes : ∀ φ < frames.length, m.out (analysisAt entries ⟨index φ, e⟩).outcome ≠ 0 →
      m.out (analysisAt entries ⟨index φ, e⟩).outcome ≤
        m.out (analysisAt entries ⟨index φ, e'⟩).outcome) :
    totalOf m frames e ≤ totalOf m frames e' :=
  Finset.sum_le_sum fun φ hφ => by
    by_cases hne : m.out (analysisAt entries ⟨index φ, e⟩).outcome = 0
    · rw [hne]; exact Nat.zero_le _
    · exact goes φ (Finset.mem_range.mp hφ) hne

/-! ## Reads -/

theorem total_veto (h : Filled p request frames entries) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {k : VetoKind} {msg : Usize}
    (ht : node.term = .Veto k msg) : totalOf m frames e = 0 := by
  refine Finset.sum_eq_zero fun φ hφ => ?_
  by_contra hne
  obtain ⟨v, n, frame, reads, hv, hn', -, -, hr⟩ := h.counted (Finset.mem_range.mp hφ) hne
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  rw [ht] at hr
  obtain ⟨ha, -⟩ := hr
  rw [ha] at hv
  cases k <;> simp [veto, fixed] at hv

theorem total_read (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {l : Usize}
    (ht : node.term = .Read l) {scope : Scope} (hs : p.scopes.val[node.scope.val]? = some scope)
    (hb : NotBody scope) {d : Usize} (hd : definitionOf scope = some d) {definition : Definition}
    (hD : p.definitions.val[d.val]? = some definition) {g : Usize × Ty × Usize}
    (hg : (fields definition)[l.val]? = some g) :
    totalOf m frames e ≤ totalOf m frames g.2.2 := by
  refine total_le h (R := fun φ ψ => ∃ f : Frame, frames[φ]? = some f ∧ f.scope = node.scope ∧
    f.instance = ψ) (fun φ hφ hne => ?_) ?_
  · obtain ⟨v, n, frame, reads, hv, hn', hf, hfs, hr⟩ := h.counted hφ hne
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    rw [ht] at hr
    obtain ⟨f, D, x, hf', hD', hx, ha, -⟩ := hr
    simp only at hf'
    rw [index_lt h.small hφ] at hf'
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    have hsc : scopeAt p frame = some scope := by rw [scopeAt, hfs]; exact hs
    obtain ⟨s, hok⟩ := h.each φ frame hf
    obtain rfl := Option.some.inj (hok.atScope.symm.trans hsc)
    obtain ⟨inst, D2, h1, -, h3, h4, -⟩ := hok.instance' d hd
    have hDD : D = definition := by
      obtain ⟨⟨hs1, -⟩, -⟩ := premises_definition hp h3
      have : definitionAt p frames frame.instance = some D2 := by
        unfold HasScopeKind at hs1
        simp [definitionAt, h1, h4, hs1, definitionOf, h3]
      rw [this] at hD'
      rw [h3] at hD
      exact (Option.some.inj hD').symm.trans (Option.some.inj hD)
    subst hDD
    obtain rfl := Option.some.inj (hg.symm.trans hx)
    exact ⟨frame.instance, ⟨frame, hf, hfs, rfl⟩, by rw [ha]⟩
  · rintro φ hφ φ' hφ' ψ ⟨f, hf, hfs, hin⟩ ⟨f', hf', hfs', hin'⟩
    have hsc : scopeAt p f = some scope := by rw [scopeAt, hfs]; exact hs
    have hi1 : (index φ).val = φ := index_lt h.small hφ
    have hi2 : (index φ').val = φ' := index_lt h.small hφ'
    have := h.instance_frame hp (i := index φ) (j := index φ') (by rw [hi1]; exact hf)
      (by rw [hi2]; exact hf') (hfs.trans hfs'.symm) hsc hb
      (by rintro rfl; simp [definitionOf] at hd) (hin.trans hin'.symm)
    rw [← hi1, ← hi2, this]

theorem total_end (h : Filled p request frames entries) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {last : Bool} {list : Usize}
    (ht : node.term = .End last list) : totalOf m frames e ≤ totalOf m frames list := by
  refine total_same fun φ hφ hne => ?_
  obtain ⟨v, n, frame, reads, hv, hn', -, -, hr⟩ := h.counted hφ hne
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  rw [ht] at hr
  simp only [Rule, EndRule] at hr
  split at hr
  · rename_i es hes
    obtain ⟨ha, -⟩ := hr
    rw [ha, hes]
    simp only [dependent, Explanation.analysis_outcome]
    cases hx : (if last = true then es.getLast? else es.head?) with
    | none =>
      simp only [fixed, Weight.out]
      exact Nat.zero_le _
    | some x =>
      have hmem : x ∈ es := by
        split_ifs at hx
        · exact List.mem_of_getLast? hx
        · exact List.mem_of_mem_head? hx
      refine (h.forced m hes hmem).trans ?_
      simp only [Weight.out, Weight.of]
      exact List.single_le_sum (by simp) _ (List.mem_map_of_mem hmem)
  · rw [hr.1]

theorem total_choose (h : Filled p request frames entries) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {d : Usize} {bs : alloc.vec.Vec Branch}
    (ht : node.term = .Choose d bs) :
    totalOf m frames e ≤ totalOf m frames d + sumOf (fun e' => totalOf m frames (index e'))
      (bs.val.map (·.body)) := by
  have hsum : totalOf m frames d + sumOf (fun e' => totalOf m frames (index e'))
      (bs.val.map (·.body)) = ∑ φ ∈ Finset.range frames.length,
        (m.out (analysisAt entries ⟨index φ, d⟩).outcome +
          ((bs.val.map (·.body)).map fun b =>
            m.out (analysisAt entries ⟨index φ, b⟩).outcome).sum) := by
    rw [Finset.sum_add_distrib]
    congr 1
    unfold sumOf totalOf total
    simp only [index_usize]
    induction bs.val.map (·.body) with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  rw [hsum]
  refine Finset.sum_le_sum fun φ hφ => ?_
  by_cases hne : m.out (analysisAt entries ⟨index φ, e⟩).outcome = 0
  · rw [hne]; exact Nat.zero_le _
  obtain ⟨v, n, frame, reads, hv, hn', -, -, hr⟩ := h.counted (Finset.mem_range.mp hφ) hne
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  rw [ht] at hr
  obtain ⟨ha, -⟩ := hr
  rw [ha] at hv
  obtain ⟨pl, b, -, hpv, hpl⟩ := choose_value (w := true) hv
  rw [ha, hv]
  rcases hpl with hpl | ⟨c, hc⟩
  · obtain rfl := Option.some.inj hpl
    rw [hpv]
    omega
  · simp only [List.mem_reverse, List.mem_map] at hc
    obtain ⟨br, hbr, hbe⟩ := hc
    obtain ⟨-, rfl⟩ := Prod.mk.inj hbe
    have : m.out (analysisAt entries ⟨index φ, br.body⟩).outcome ≤
        ((bs.val.map (·.body)).map fun b =>
          m.out (analysisAt entries ⟨index φ, b⟩).outcome).sum :=
      List.single_le_sum (by simp) _ (List.mem_map_of_mem (List.mem_map_of_mem hbr))
    rw [hpv] at this
    omega

/-! ## Lists -/

theorem mapped_sum_sublist {l l' : List Thunk} (h : l.Sublist l') (f : Thunk → Nat) :
    (l.map f).sum ≤ (l'.map f).sum := (h.map f).sum_le_sum fun _ _ => Nat.zero_le _

theorem keepElements_sublist (es : List Thunk) (cs : List Val) :
    (keepElements es cs).Sublist es := by
  unfold keepElements
  refine (List.filter_sublist.map _).trans ?_
  induction es generalizing cs with
  | nil => simp
  | cons e es ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [List.zip_cons_cons, List.map_cons]
      exact (ih cs).cons_cons e

theorem insertElement_perm (descending : Bool) (x : Val × Thunk) (l : List (Val × Thunk)) :
    (insertElement descending x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertElement]
  | cons y l ih =>
    unfold insertElement
    generalize (if descending = true then Ordering.gt else .lt) = o
    split_ifs
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y l)

theorem sortElements_sum (descending : Bool) (es : List Thunk) (keys : List Val) (f : Thunk → Nat) :
    ((sortElements descending es keys).map f).sum ≤ (es.map f).sum := by
  have key : ∀ (l acc : List (Val × Thunk)),
      (l.foldl (fun sorted x => insertElement descending x sorted) acc).Perm (l ++ acc) := by
    intro l
    induction l with
    | nil => intro acc; exact .refl _
    | cons x l ih =>
      intro acc
      refine (ih _).trans ?_
      refine ((insertElement_perm descending x acc).append_left l).trans ?_
      exact List.perm_middle
  unfold sortElements
  have hperm := (key (keys.zip es) []).map (·.2)
  rw [(hperm.map f).sum_eq, List.append_nil]
  refine mapped_sum_sublist ?_ f
  have zipped : ∀ (keys : List Val) (es : List Thunk), ((keys.zip es).map (·.2)).Sublist es := by
    intro keys
    induction keys with
    | nil => intro es; simp
    | cons c cs ih =>
      intro es
      cases es with
      | nil => simp
      | cons e es =>
        simp only [List.zip_cons_cons, List.map_cons]
        exact (ih es).cons_cons e
  exact zipped keys es

/-- A value of a list type is a list. -/
theorem Filled.list (h : Filled p request frames entries) {pl : Place} {v : Val}
    (hv : (analysisAt entries pl).outcome = .value v) {node : Node}
    (hn : p.terms.val[pl.term.val]? = some node) (hl : node.ty.list ≠ none) :
    ∃ es, v = .list es ∧ es.length ≤ lengthOf node.ty := by
  obtain ⟨w, rfl, hw⟩ := h.typed pl v node hv hn
  cases hw with
  | item hi => exact absurd hi hl
  | list _ hlen => exact ⟨_, rfl, by rw [List.length_map]; exact hlen⟩

/-- The elements of the list that a list operator with a value has. -/
theorem Filled.operator (h : Filled p request frames entries) (hp : ∀ site, failing p site = none) {φ : Nat} (hφ : φ < frames.length)
    {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {each : Each}
    (ht : node.term = .Each each)
    (hne : m.out (analysisAt entries ⟨index φ, e⟩).outcome ≠ 0) :
    ∃ v es ks, (analysisAt entries ⟨index φ, e⟩).outcome = .value v ∧
      (analysisAt entries ⟨index φ, each.list⟩).outcome = .value (.list es) ∧
      AreElements frames ks ⟨index φ, e⟩ each.scope es ∧
      (eachOf (analysisAt entries) (index φ) each.operator es ks each.body).1.outcome = .value v := by
  obtain ⟨v, n, frame, reads, hv, hn', -, -, hr⟩ := h.counted hφ hne
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  rw [ht] at hr
  simp only [Rule, EachRule] at hr
  split at hr
  · rename_i es hes
    obtain ⟨ks, hk, ha, -⟩ := hr
    refine ⟨v, es, ks, hv, hes, hk, ?_⟩
    rw [ha] at hv
    simpa only [dependent, Explanation.analysis_outcome] using hv
  · rename_i hno
    rw [hr.1] at hv
    have hty := (premises_term hp hn).2.2.2
    simp only [Typed, ht] at hty
    obtain ⟨list, hl, hne', -⟩ := hty
    obtain ⟨es, rfl, -⟩ := h.list hv hl hne'
    exact absurd hv (hno es)

/-- The frames and the elements of lists. -/
noncomputable abbrev slots (frames : List Frame) : Finset (Nat × Nat) :=
  Finset.range frames.length ×ˢ Finset.range (Usize.max + 1)

/-- The lists that are values are no longer than lists can be. -/
theorem list_length_le {pl : Place} {es : List Thunk}
    (h : (analysisAt entries pl).outcome = .value (.list es)) : es.length ≤ Usize.max :=
  Explanation.listsWithin_entries entries pl es h

theorem total_slots (m : Weight (analysisAt entries)) (frames : List Frame) (e : Usize) :
    totalOf m frames e =
      ∑ x ∈ slots frames, m.slot (analysisAt entries ⟨index x.1, e⟩).outcome x.2 := by
  unfold totalOf total slots
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun φ _ => m.out_slots fun es hes => list_length_le hes

/-- The frame of an element of a list operator. -/
theorem element_frame {scope : Usize} {place : Place} {es : List Thunk} {ks : List Usize}
    (hk : AreElements frames ks place scope es) (hl : es.length ≤ Usize.max) {j : Nat} {k : Usize}
    (hj : ks[j]? = some k) : ∃ u : Usize, u.val = j ∧ ∃ f, frames[k.val]? = some f ∧
      f.scope = scope ∧ f.origin = .Element place u := by
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  rw [hk.1] at hjl
  obtain ⟨u, rfl⟩ : ∃ u : Usize, u.val = j := ⟨Usize.ofNatCore j (by scalar_tac), by simp⟩
  obtain ⟨f, c, hf, -, hs, -, ho, -⟩ := hk.2 u k _ hj (List.getElem?_eq_getElem hjl)
  exact ⟨u, rfl, f, hf, hs, ho⟩

theorem total_filter (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {each : Each}
    (ht : node.term = .Each each)
    (hop : each.operator = .Filter ∨ ∃ b, each.operator = .Sort b) :
    totalOf m frames e ≤ totalOf m frames each.list := by
  refine total_same fun φ hφ hne => ?_
  obtain ⟨v, es, ks, hv, hes, -, hof⟩ := h.operator hp hφ hn ht hne
  rw [hv, hes]
  rcases hop with hop | ⟨b, hop⟩
  · rw [hop] at hof
    obtain ⟨vs, -, hvs, -⟩ := strict_value hof
    cases hvs
    exact mapped_sum_sublist (keepElements_sublist es vs) m.elem
  · rw [hop] at hof
    obtain ⟨vs, -, hvs, -⟩ := strict_value hof
    unfold sortOut at hvs
    split_ifs at hvs
    cases hvs
    exact sortElements_sum b es vs m.elem

theorem total_find (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {each : Each}
    (ht : node.term = .Each each) {y : Usize} (hop : each.operator = .Find y) :
    totalOf m frames e ≤ totalOf m frames y := by
  refine total_le h (R := fun φ ψ => ∃ f u, frames[ψ.val]? = some f ∧
    f.origin = .Element ⟨index φ, e⟩ u) (fun φ hφ hne => ?_) ?_
  · obtain ⟨v, es, ks, hv, hes, hk, hof⟩ := h.operator hp hφ hn ht hne
    rw [hop] at hof
    simp only [eachOf] at hof
    obtain ⟨pl, b, -, hpv, hpl⟩ := choose_value (w := true) hof
    rcases hpl with hpl | ⟨c, hc⟩
    · cases hpl
    · obtain ⟨k, hkm, hke⟩ := List.mem_map.mp hc
      obtain ⟨-, rfl⟩ := Prod.mk.inj hke
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hkm
      obtain ⟨u, -, f, hf, -, ho⟩ := element_frame hk (list_length_le hes) hj
      exact ⟨k, ⟨f, u, hf, ho⟩, by rw [hv, hpv]⟩
  · rintro φ hφ φ' hφ' ψ ⟨f, u, hf, ho⟩ ⟨f', u', hf', ho'⟩
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    rw [ho] at ho'
    have h1 := (Origin.Element.inj ho').1
    have := congrArg (fun q : Place => q.frame.val) h1
    simp only at this
    rwa [index_lt h.small hφ, index_lt h.small hφ'] at this

theorem total_map (h : Filled p request frames entries) (hp : ∀ site, failing p site = none)
    (hm : m.Placed) {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {each : Each}
    (ht : node.term = .Each each) (hop : each.operator = .Map) :
    totalOf m frames e ≤ totalOf m frames each.body := by
  rw [total_slots]
  unfold totalOf total
  refine sum_le_of_once (R := fun x k => ∃ f u, frames[k]? = some f ∧ u.val = x.2 ∧
    f.origin = .Element ⟨index x.1, e⟩ u) (fun x hx hne => ?_) ?_
  · obtain ⟨φ, j⟩ := x
    have hφ : φ < frames.length := Finset.mem_range.mp (Finset.mem_product.mp hx).1
    simp only at hne ⊢
    have hne' : m.out (analysisAt entries ⟨index φ, e⟩).outcome ≠ 0 := by
      rw [m.out_slots fun es hes => list_length_le hes]
      intro hz
      exact hne (Finset.sum_eq_zero_iff.mp hz j (Finset.mem_product.mp hx).2)
    obtain ⟨v, es, ks, hv, hes, hk, hof⟩ := h.operator hp hφ hn ht hne'
    rw [hop] at hof
    simp only [eachOf, settledValue, Out.value.injEq] at hof
    subst hof
    rw [hv] at hne ⊢
    simp only [Weight.slot, List.map_map, List.getElem?_map] at hne ⊢
    cases hj : ks[j]? with
    | none => simp [hj] at hne
    | some k =>
      obtain ⟨u, hu, f, hf, -, ho⟩ := element_frame hk (list_length_le hes) hj
      obtain ⟨h1, h2⟩ := total_index (List.getElem?_eq_some_iff.mp hf).1 each.body
      refine ⟨k.val, h1, ⟨f, u, hf, hu, ho⟩, ?_⟩
      rw [h2]
      simpa using hm ⟨k, each.body⟩
  · rintro ⟨φ, j⟩ hx ⟨φ', j'⟩ hx' k ⟨f, u, hf, hu, ho⟩ ⟨f', u', hf', hu', ho'⟩
    have hφ : φ < frames.length := Finset.mem_range.mp (Finset.mem_product.mp hx).1
    have hφ' : φ' < frames.length := Finset.mem_range.mp (Finset.mem_product.mp hx').1
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    rw [ho] at ho'
    obtain ⟨h1, h2⟩ := Origin.Element.inj ho'
    have h3 := congrArg (fun q : Place => q.frame.val) h1
    simp only at h3
    rw [index_lt h.small hφ, index_lt h.small hφ'] at h3
    simp only at hu hu' h3 ⊢
    rw [h3, ← hu, ← hu', h2]

theorem total_literal (h : Filled p request frames entries) (hm : m.Placed) {e : Usize}
    {node : Node} (hn : p.terms.val[e.val]? = some node) {es : alloc.vec.Vec Usize}
    (ht : node.term = .List es) :
    totalOf m frames e ≤ sumOf (fun e' => totalOf m frames (index e')) es.val := by
  have hsum : sumOf (fun e' => totalOf m frames (index e')) es.val =
      ∑ φ ∈ Finset.range frames.length,
        (es.val.map fun a => m.out (analysisAt entries ⟨index φ, a⟩).outcome).sum := by
    unfold sumOf totalOf total
    simp only [index_usize]
    induction es.val with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  rw [hsum]
  refine Finset.sum_le_sum fun φ hφ => ?_
  by_cases hne : m.out (analysisAt entries ⟨index φ, e⟩).outcome = 0
  · rw [hne]; exact Nat.zero_le _
  obtain ⟨v, n, frame, reads, hv, hn', -, -, hr⟩ := h.counted (Finset.mem_range.mp hφ) hne
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  rw [ht] at hr
  rw [hr.1]
  simp only [settledValue, Weight.out, Weight.of, List.map_map]
  exact List.sum_le_sum fun a _ => hm ⟨index φ, a⟩

/-- `++` and `top`. -/
theorem total_primitive (h : Filled p request frames entries)
    (hp : ∀ site, failing p site = none) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {op : Operator} {es : alloc.vec.Vec Usize}
    (ht : node.term = .Primitive op es) (hop : op = .Append ∨ op = .Top) :
    totalOf m frames e ≤ sumOf (fun e' => totalOf m frames (index e')) es.val := by
  have hsum : sumOf (fun e' => totalOf m frames (index e')) es.val =
      ∑ φ ∈ Finset.range frames.length,
        (es.val.map fun a => m.out (analysisAt entries ⟨index φ, a⟩).outcome).sum := by
    unfold sumOf totalOf total
    simp only [index_usize]
    induction es.val with
    | nil => simp
    | cons b l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  rw [hsum]
  have hty := (premises_term hp hn).2.2.2
  simp only [Typed, ht] at hty
  refine Finset.sum_le_sum fun φ hφ => ?_
  by_cases hne : m.out (analysisAt entries ⟨index φ, e⟩).outcome = 0
  · rw [hne]; exact Nat.zero_le _
  obtain ⟨v, n, frame, reads, hv, hn', -, -, hr⟩ := h.counted (Finset.mem_range.mp hφ) hne
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  rw [ht] at hr
  obtain ⟨ha, -⟩ := hr
  rw [ha] at hv
  obtain ⟨vs, hvs, hout, -⟩ := strict_value hv
  rw [ha, hv]
  rcases hop with rfl | rfl
  · obtain ⟨a, b, n, n', hes, hna, hnb, -, hla, hlb, -⟩ := hty
    rw [hes] at hvs ⊢
    obtain ⟨x, y, rfl, hx, hy⟩ := forall₂_two (by simpa using hvs)
    obtain ⟨xs, rfl, -⟩ := h.list hx hna hla
    obtain ⟨ys, rfl, -⟩ := h.list hy hnb hlb
    rw [append_value] at hout
    cases hout
    simp [Weight.out, Weight.of, hx, hy]
  · obtain ⟨a, b, hes, hl, ⟨n, hna, hnf⟩, -⟩ := hty
    rw [hes] at hvs ⊢
    obtain ⟨x, y, rfl, hx, hy⟩ := forall₂_two (by simpa using hvs)
    obtain ⟨xs, rfl, -⟩ := h.list hx hna fun e => hl ((listFits_none hnf.1).mp e)
    obtain ⟨i, rfl⟩ := top_value hout
    have := mapped_sum_sublist (List.take_sublist i xs) m.elem
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hx]
    simp only [Weight.out, Weight.of]
    omega

end

end Lemma.Proofs
