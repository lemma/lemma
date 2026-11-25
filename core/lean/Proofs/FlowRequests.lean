import Proofs.FlowParameters
import Proofs.Intake

/-! The rules of the passes (`CORE.md` 6.6) for request values and applications, and the limits by
the type of a term. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request Specification

section

variable {p : Program} {request : Request} {frames : List Frame} {entries : List Entry}
  {m : Weight (analysisAt entries)}

/-! ## Request values -/

theorem givenItem_plain {x : Reader} {i : GivenItem} {v : Val} (h : givenItem x i = .value v) :
    (∀ es, v ≠ .list es) ∧ ∀ w, v ≠ .instance w := by
  have ends : ∀ e u, givenEnd x e = .value u → (∀ es, u ≠ .list es) ∧ ∀ w, u ≠ .instance w := by
    intro e u hu
    cases e with
    | Magnitude r n =>
      obtain ⟨q, rfl⟩ := inUnit_value hu
      simp
    | _ =>
      simp only [givenEnd, Out.value.injEq] at hu
      subst hu
      simp
  cases i with
  | Magnitude r u =>
    obtain ⟨q, rfl⟩ := inUnit_value h
    simp
  | Range a b =>
    simp only [givenItem] at h
    cases ha : givenEnd x a with
    | veto r => rw [ha] at h; simp [rangeOut] at h
    | waits N => rw [ha] at h; simp [rangeOut] at h
    | value va =>
      cases hb : givenEnd x b with
      | veto r => rw [ha, hb] at h; simp [rangeOut] at h
      | waits N => rw [ha, hb] at h; simp [rangeOut] at h
      | value vb =>
        rw [ha, hb] at h
        simp only [rangeOut, applyDates_range, Option.getD_some] at h
        split at h <;> cases h <;> simp
  | _ =>
    simp only [givenItem, Out.value.injEq] at h
    subst h
    simp

theorem listOut_length {outs : List Out} {es : List Thunk} (h : listOut outs = .value (.list es)) :
    es.length ≤ outs.length := by
  unfold listOut at h
  split at h
  · rename_i o ho
    obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some ho
    subst h
    cases x <;> simp at hx
  · cases h
    rw [List.length_map]
    exact List.length_filterMap_le _ _

/-- What the value of a request value is: the empty list, rows, or what the request gives. -/
theorem Filled.given (h : Filled p request frames entries) (hp : Premises p)
    {φ : Nat} (hφ : φ < frames.length) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {x : Usize} (ht : node.term = .Given x)
    (hne : m.out (analysisAt entries ⟨index φ, e⟩) ≠ 0) :
    ∃ v frame, analysisAt entries ⟨index φ, e⟩ = .value v ∧ frames[φ]? = some frame ∧
      frame.scope = node.scope ∧
      (v = .list [] ∨
      (∃ rows d is, provided request frame x = some (.Rows rows) ∧
        AreRows p frames is d ⟨index φ, e⟩ frame.implicits.val rows.val ∧
        v = .list (is.map fun i => .ready (.instance i))) ∨
      ∃ g reader, provided request frame x = some g ∧ givenOut reader g = .value v) := by
  obtain ⟨v, n, frame, reads, hv, hn', hf, hfs, hr⟩ := h.counted hφ hne
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  have hi := index_lt h.small hφ
  rw [ht] at hr
  obtain ⟨f, D, P, hf', hD, hP, hrest⟩ := hr
  simp only at hf'
  rw [hi] at hf'
  obtain rfl := Option.some.inj (hf.symm.trans hf')
  refine ⟨v, frame, hv, hf, hfs, ?_⟩
  generalize ha : analysisAt entries ⟨index φ, e⟩ = a at hrest hv
  cases hg : provided request frame x with
  | none =>
    rw [hg] at hrest
    obtain ⟨-, hrest⟩ := hrest
    split_ifs at hrest
    · rw [hrest] at hv
      cases hv
    · rw [hrest] at hv
      simp only [Out.value.injEq] at hv
      exact .inl hv.symm
  | some g =>
    rw [hg] at hrest
    cases g with
    | Rows rows =>
      obtain ⟨-, d, is, -, hrows, hav⟩ := hrest
      rw [hav] at hv
      simp only [Out.value.injEq] at hv
      exact .inr (.inl ⟨rows, d, is, rfl, hrows, hv.symm⟩)
    | Invalid n =>
      rw [hrest.2] at hv
      cases hv
    | _ =>
      suffices hs : ∃ reader, givenOut reader _ = .value v from
        .inr (.inr ⟨_, hs.choose, rfl, hs.choose_spec⟩)
      simp only at hrest
      split at hrest
      · rename_i mt hmt
        unfold GivenMeasure at hrest
        split at hrest
        · obtain ⟨hav, -⟩ := hrest
          rw [hav] at hv
          exact ⟨_, hv⟩
        · rename_i o ho
          simp only at hrest
          split at hrest
          · exfalso
            rename_i hnone
            obtain ⟨hav, -⟩ := hrest
            rw [hav] at hv
            -- the owner is an instance
            obtain ⟨d, hd, hDd⟩ : ∃ d, scopeAt p frame = some (.Definition d) ∧
                p.definitions.val[d.val]? = some D := by
              obtain ⟨⟨s, hs, -, hm⟩, -⟩ := premises_term hp hn
              rw [ht] at hm
              obtain ⟨P', hP', -⟩ := hm
              cases s with
              | Definition d =>
                have hsc : scopeAt p frame = some (.Definition d) := by
                  rw [scopeAt, hfs]; exact hs
                obtain ⟨DD, hDD, -⟩ := h.tree.own _ frame d hf hsc
                have := definition_at (k := index φ) (by rw [hi]; exact hf) hsc hDD
                simp only at hD
                rw [this] at hD
                obtain rfl := Option.some.inj hD
                exact ⟨d, hsc, hDD⟩
              | _ => simp [scopeParameter] at hP'
            obtain ⟨-, -, hty, -⟩ := premises_definition hp hDd
            obtain ⟨-, -, howner, -⟩ := hty P (List.mem_of_getElem? hP)
            obtain ⟨hby, hnot⟩ := howner mt hmt
            obtain ⟨path, hpath⟩ : ∃ path, mt.owned = .By path := by
              by_contra hno
              have := hnot fun ⟨path, hpath⟩ => hno ⟨path, hpath⟩
              rw [ho] at this
              cases this
            obtain ⟨o', ho', -, ⟨on, hon, hol, hob⟩, -⟩ := hby path hpath
            obtain rfl := Option.some.inj (ho.symm.trans ho')
            obtain ⟨i, g, d', hvi, -⟩ := h.instance_value hv hon hol hob
            rw [hvi] at hv
            simp [instanceOf, hv] at hnone
          · obtain ⟨d, -, hhead⟩ := hrest
            have hav : a = (headed _ _).1 := congrArg Prod.fst hhead
            rw [hav] at hv
            simp only [headed] at hv
            obtain ⟨scale, hs⟩ := scaled_value hv
            exact ⟨_, hs⟩
      · obtain ⟨hav, -⟩ := hrest
        rw [hav] at hv
        exact ⟨_, hv⟩

/-- The rows of a parameter, and the elements of its lists, in all parts. -/
theorem request_elements_le {rows : Nat} {owners : List evaluation.intake.Owner}
    (ho : OwnersOk p rows request owners) (x : Nat) :
    ∑ n ∈ Finset.range request.parts.val.length, ((rowsIn request n x).length +
      (((request.parts.val[n]?).bind fun part => part.values.val[x]?).elim 0 elementCount)) ≤
      rows := by
  classical
  rw [Finset.sum_add_distrib]
  refine (Nat.add_le_add ?_ ?_).trans ho.rows
  · have hcard : ∑ n ∈ Finset.range request.parts.val.length, (rowsIn request n x).length =
        ((Finset.range request.parts.val.length).sigma fun n =>
          Finset.range (rowsIn request n x).length).card := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun n _ => (Finset.card_range _).symm
    rw [hcard]
    refine le_trans ?_ (card_positions_filter (owners.drop 2) fun o => o.application = none)
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    refine sum_le_of_once (R := fun y k => ∃ c : Usize, refOf request (.row y.1 x y.2) = some c ∧
      c.val = k + 2) (fun y hy _ => ?_) ?_
    · obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.mp hy
      have hj := Finset.mem_range.mp hy2
      have hn := Finset.mem_range.mp hy1
      rw [← ho.length] at hn
      have hc : refOf request (.row y.1 x y.2) = some (rowsIn request y.1 x)[y.2] := by
        rw [refOf, List.getElem?_eq_getElem hj]
      obtain ⟨-, h2, other, hoc, hfit⟩ := ho.ref _ _ _ hc (List.getElem?_eq_getElem hn)
      obtain ⟨d, D, P, d', -, -, -, -, rfl⟩ := hfit
      refine ⟨(rowsIn request y.1 x)[y.2].val - 2, mem_positions.mpr ⟨⟨some d', none⟩, ?_, rfl⟩,
        ⟨_, hc, by omega⟩, Nat.le_refl 1⟩
      rw [List.getElem?_drop, Nat.add_sub_cancel' h2]
      exact hoc
    · rintro ⟨n, j⟩ - ⟨n', j'⟩ - k ⟨c, hc, hk⟩ ⟨c', hc', hk'⟩
      obtain rfl : c = c' := UScalar.eq_of_val_eq (by omega)
      have := ho.once _ _ c hc hc'
      simp only [Ref.row.injEq, true_and] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl
  · rw [Intake.elementsIn_eq]
    have hsum : (request.parts.val.map Intake.partElements).sum =
        ∑ n ∈ Finset.range request.parts.val.length,
          ((request.parts.val[n]?).map Intake.partElements).getD 0 := by
      generalize request.parts.val = l
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l a ih =>
        rw [List.map_append, List.sum_append, List.length_append, List.length_singleton,
          Finset.sum_range_succ, ih]
        congr 1
        · refine Finset.sum_congr rfl fun t ht => ?_
          rw [List.getElem?_append_left (Finset.mem_range.mp ht)]
        · simp
    rw [hsum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [List.getElem?_eq_getElem (Finset.mem_range.mp hn)]
    simp only [Option.bind_some, Option.map_some, Option.getD_some]
    cases hv : (request.parts.val[n]'(Finset.mem_range.mp hn)).values.val[x]? with
    | none => exact Nat.zero_le _
    | some o =>
      simp only [Option.elim_some, Intake.partElements]
      exact List.single_le_sum (by simp) _ (List.mem_map_of_mem (List.mem_of_getElem? hv))

theorem total_given (h : Filled p request frames entries) (hp : Premises p)
    {rows : Nat} {owners : List evaluation.intake.Owner} (ho : OwnersOk p rows request owners)
    {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {x : Usize}
    (ht : node.term = .Given x) :
    totalOf (lengthWeight (analysisAt entries)) frames e ≤ rows := by
  refine le_trans ?_ (request_elements_le ho x.val)
  -- the scope of a request value is of a definition
  obtain ⟨d, hs⟩ : ∃ d, p.scopes.val[node.scope.val]? = some (.Definition d) := by
    obtain ⟨⟨s, hs, -, hm⟩, -⟩ := premises_term hp hn
    rw [ht] at hm
    obtain ⟨P', hP', -⟩ := hm
    cases s with
    | Definition d => exact ⟨d, hs⟩
    | _ => simp [scopeParameter] at hP'
  unfold totalOf total
  refine sum_le_of_once (R := fun φ k => ∃ f n, frames[φ]? = some f ∧ f.scope = node.scope ∧
    f.part = some n ∧ n.val = k) (fun φ hφ hne => ?_) ?_
  · obtain ⟨v, frame, hv, hf, hfs, hcase⟩ := h.given hp (Finset.mem_range.mp hφ) hn ht hne
    have hprov : ∀ {g}, provided request frame x = some g → ∃ n part, frame.part = some n ∧
        request.parts.val[n.val]? = some part ∧ part.values.val[x.val]? = some (some g) := by
      intro g hg
      unfold provided at hg
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
      obtain ⟨n, hn, part, hpart, value, hvalue, hg⟩ := hg
      exact ⟨n, part, hn, hpart, by rw [hvalue, hg]⟩
    rw [hv]
    rcases hcase with rfl | ⟨rows, d', is, hg, hrows, rfl⟩ | ⟨g, reader, hg, hout⟩
    · rw [hv] at hne
      exact absurd rfl hne
    · obtain ⟨n, part, hpn, hpart, hval⟩ := hprov hg
      refine ⟨n.val, Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hpart).1,
        ⟨frame, n, hf, hfs, hpn, rfl⟩, ?_⟩
      have hr : rowsIn request n.val x.val = rows.val := by simp [rowsIn, hpart, hval]
      rw [hr]
      simp only [Weight.out, Weight.of, lengthWeight, List.map_map, List.map_const',
        Function.comp_def, List.sum_replicate, smul_eq_mul, Nat.mul_one, hrows.1]
      exact Nat.le_add_right _ _
    · obtain ⟨n, part, hpn, hpart, hval⟩ := hprov hg
      refine ⟨n.val, Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hpart).1,
        ⟨frame, n, hf, hfs, hpn, rfl⟩, ?_⟩
      cases g with
      | Rows r => cases hout
      | Invalid n => cases hout
      | Item i =>
        have := (givenItem_plain hout).1
        simp only [Weight.out, Weight.of_item _ this, lengthWeight]
        exact Nat.zero_le _
      | List is =>
        obtain ⟨es, rfl, -⟩ := listOut_value hout
        have hl := listOut_length hout
        rw [List.length_map] at hl
        simp only [hpart, hval, Option.bind_some, Option.elim_some, elementCount]
        simp only [Weight.out, Weight.of, lengthWeight, List.map_const', List.sum_replicate,
          smul_eq_mul, Nat.mul_one]
        omega
  · rintro φ hφ φ' hφ' k ⟨f, n, hf, hfs, hn1, hk⟩ ⟨f', n', hf', hfs', hn1', hk'⟩
    obtain rfl : n = n' := UScalar.eq_of_val_eq (hk.trans hk'.symm)
    exact part_once hp ho h.tree hf hf' (hfs.trans hfs'.symm)
      (scope := .Definition d) (by rw [scopeAt, hfs]; exact hs) (by intro a b; simp) hn1 hn1'

theorem use_given (h : Filled p request frames entries) (hp : Premises p)
    {e : Usize} {node : Node} (hn : p.terms.val[e.val]? = some node) {x : Usize}
    (ht : node.term = .Given x) (w : Usize) :
    totalOf (useWeight (analysisAt entries) w) frames e ≤ 1 := by
  rw [total_slots]
  have hone : (1 : Nat) = ∑ _u ∈ ({()} : Finset _root_.Unit), 1 := by simp
  rw [hone]
  refine sum_le_of_once (R := fun y _ => ∃ f u, frames[w.val]? = some f ∧ u.val = y.2 ∧
    f.origin = .Row ⟨index y.1, e⟩ u) (fun y hy hne => ?_) ?_
  · obtain ⟨φ, j⟩ := y
    have hφ : φ < frames.length := Finset.mem_range.mp (Finset.mem_product.mp hy).1
    simp only at hne ⊢
    have hne' : (useWeight (analysisAt entries) w).out (analysisAt entries ⟨index φ, e⟩) ≠
        0 := by
      rw [Weight.out_slots _ fun es hes => list_length_le hes]
      intro hz
      exact hne (Finset.sum_eq_zero_iff.mp hz j (Finset.mem_product.mp hy).2)
    obtain ⟨v, frame, hv, hf, hfs, hcase⟩ := h.given hp hφ hn ht hne'
    rw [hv] at hne ⊢
    rcases hcase with rfl | ⟨rows, d', is, hg, hrows, rfl⟩ | ⟨g, reader, hg, hout⟩
    · simp [Weight.slot] at hne
    · simp only [Weight.slot, List.getElem?_map] at hne ⊢
      cases hj : is[j]? with
      | none => simp [hj] at hne
      | some i =>
        simp only [hj, Option.map_some, Option.getD_some] at hne ⊢
        have hiw : i = w := by
          by_contra hno
          simp [useWeight, force, hno] at hne
        have hjl := (List.getElem?_eq_some_iff.mp hj).1
        rw [hrows.1] at hjl
        obtain ⟨u, rfl⟩ := exists_index rows hjl
        obtain ⟨D, q, a, b, -, -, -, hb, -, -, -, -, -, hbo, -⟩ :=
          (hrows.2 u i _ hj (List.getElem?_eq_getElem hjl)).exists'
        rw [hiw] at hb
        refine ⟨(), by simp, ⟨b, u, hb, rfl, hbo⟩, ?_⟩
        simp only [useWeight]
        split_ifs <;> omega
    · exfalso
      cases g with
      | Rows r => cases hout
      | Invalid n => cases hout
      | Item i =>
        obtain ⟨hl, hi⟩ := givenItem_plain hout
        rw [Weight.slot_item _ hl] at hne
        simp [useWeight, hi w] at hne
      | List is =>
        obtain ⟨es, rfl, hes⟩ := listOut_value hout
        simp only [Weight.slot] at hne
        cases hj : es[j]? with
        | none => simp [hj] at hne
        | some t =>
          obtain ⟨y, rfl, hmem⟩ := hes t (List.mem_of_getElem? hj)
          obtain ⟨i, -, hi⟩ := List.mem_map.mp hmem
          have := (givenItem_plain hi).2 w
          simp [hj, useWeight, force, this] at hne
  · rintro ⟨φ, j⟩ hy ⟨φ', j'⟩ hy' - ⟨f, u, hf, hu, ho⟩ ⟨f', u', hf', hu', ho'⟩
    have hφ : φ < frames.length := Finset.mem_range.mp (Finset.mem_product.mp hy).1
    have hφ' : φ' < frames.length := Finset.mem_range.mp (Finset.mem_product.mp hy').1
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    rw [ho] at ho'
    obtain ⟨h1, h2⟩ := Origin.Row.inj ho'
    have h3 := congrArg (fun q : Place => q.frame.val) h1
    simp only at h3 hu hu' ⊢
    rw [index_lt h.small hφ, index_lt h.small hφ'] at h3
    rw [h3, ← hu, ← hu', h2]

theorem use_apply (h : Filled p request frames entries) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {application : Application}
    (ht : node.term = .Apply application) (w : Usize) :
    totalOf (useWeight (analysisAt entries) w) frames e ≤ 1 := by
  have hone : (1 : Nat) = ∑ _u ∈ ({()} : Finset _root_.Unit), 1 := by simp
  rw [hone]
  unfold totalOf total
  refine sum_le_of_once (R := fun φ _ => ∃ f, frames[w.val]? = some f ∧
    f.origin = .Application ⟨index φ, e⟩) (fun φ hφ hne => ?_) ?_
  · obtain ⟨v, n, frame, reads, hv, hn', -, -, hr⟩ := h.counted (Finset.mem_range.mp hφ) hne
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    rw [ht] at hr
    obtain ⟨f, i, -, ha, -, hin⟩ := hr
    rw [ha] at hne ⊢
    simp only [Weight.out, Weight.of, useWeight, Val.instance.injEq] at hne ⊢
    split_ifs at hne with hiw
    · obtain ⟨D, q, a, b, -, -, -, hb, -, -, -, -, -, hbo, -⟩ := hin.exists'
      rw [hiw] at hb
      exact ⟨(), by simp, ⟨b, hb, hbo⟩, by split_ifs; omega⟩
    · exact absurd rfl hne
  · rintro φ hφ φ' hφ' - ⟨f, hf, ho⟩ ⟨f', hf', ho'⟩
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    rw [ho] at ho'
    have h3 := congrArg (fun q : Place => q.frame.val) (Origin.Application.inj ho')
    simp only at h3
    rwa [index_lt h.small (Finset.mem_range.mp hφ), index_lt h.small (Finset.mem_range.mp hφ')] at h3

/-! ## The limits by the type -/

/-- What values that count for a number at most count for, together. -/
theorem total_limit (h : Filled p request frames entries) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) {n : Nat}
    (hle : ∀ φ < frames.length, ∀ v, analysisAt entries ⟨index φ, e⟩ = .value v →
      m.of v ≤ n) :
    totalOf m frames e ≤ framesAt frames node.scope.val * n := by
  classical
  unfold totalOf total framesAt
  have h1 : ∑ φ ∈ Finset.range frames.length, m.out (analysisAt entries ⟨index φ, e⟩) ≤
      ∑ φ ∈ positions frames fun frame => frame.scope.val = node.scope.val, n := by
    refine sum_le_of_once (R := fun φ k => φ = k) (fun φ hφ hne => ?_)
      (fun φ _ φ' _ k h1 h2 => h1.trans h2.symm)
    obtain ⟨v, n', frame, reads, hv, hn', hf, hfs, -⟩ := h.counted (Finset.mem_range.mp hφ) hne
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    refine ⟨φ, mem_positions.mpr ⟨frame, hf, congrArg _ hfs⟩, rfl, ?_⟩
    rw [hv]
    exact hle φ (Finset.mem_range.mp hφ) v hv
  simpa using h1

theorem length_limit (h : Filled p request frames entries) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) :
    totalOf (lengthWeight (analysisAt entries)) frames e ≤
      framesAt frames node.scope.val * lengthOf node.ty := by
  refine total_limit h hn fun φ _ v hv => ?_
  by_cases hl : node.ty.list = none
  · have : ∀ es, v ≠ .list es := by
      obtain ⟨w, rfl, hw⟩ := h.typed _ v node hv hn
      exact value_no_list hw hl
    rw [Weight.of_item _ this]
    exact Nat.zero_le _
  · obtain ⟨es, rfl, hlen⟩ := h.list hv hn hl
    simpa [Weight.of, lengthWeight] using hlen

theorem within_instance {a b : Base} (h : BaseWithin a b)
    (ha : (∃ ds, a = .Instance ds) ∨ ∃ d, a = .Row d) :
    (∃ ds, b = .Instance ds) ∨ ∃ d, b = .Row d := by
  cases h with
  | fits h => cases h <;> simp_all
  | measure => simp_all
  | range => simp_all

theorem item_instance {i : Nat} {w : Usize} {T : Base} (h : ItemIs p frames i (.Instance w) T) :
    (∃ ds, T = .Instance ds) ∨ ∃ d, T = .Row d := by
  cases h with
  | instance' => exact .inl ⟨_, rfl⟩
  | row => exact .inr ⟨_, rfl⟩

theorem item_of_instance {x : Item} {w : Usize} (h : item x = .instance w) : x = .Instance w := by
  cases x <;> simp [item, measureVal] at h ⊢
  exact h

theorem use_limit (h : Filled p request frames entries) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) (w : Usize) :
    totalOf (useWeight (analysisAt entries) w) frames e ≤
      framesAt frames node.scope.val * instanceCount node.ty := by
  refine total_limit h hn fun φ _ v hv => ?_
  obtain ⟨x, rfl, hx⟩ := h.typed _ v node hv hn
  cases hx with
  | item hl hi =>
    rename_i it
    have hno : ∀ es, val (.Item it) ≠ .list es := item_not_list it
    rw [Weight.of_item _ hno]
    by_cases hw : val (.Item it) = .instance w
    · have hit : it = .Instance w := item_of_instance (by simpa [val] using hw)
      subst hit
      have : instanceCount node.ty = 1 := by
        unfold instanceCount
        rcases item_instance hi with ⟨ds, hb⟩ | ⟨d, hb⟩ <;> simp [hb, hl]
      rw [this]
      simp only [useWeight]
      split_ifs
      omega
    · simp [useWeight, hw]
  | list hl hlen hall =>
    rename_i es
    simp only [val, Weight.of, List.map_map]
    by_cases hinst : (∃ ds, node.ty.base = .Instance ds) ∨ ∃ d, node.ty.base = .Row d
    · have hc : instanceCount node.ty = lengthOf node.ty := by
        obtain ⟨n, hln⟩ := Option.ne_none_iff_exists'.mp hl
        unfold instanceCount lengthOf
        rcases hinst with ⟨ds, hb⟩ | ⟨d, hb⟩ <;> simp [hb, hln]
      rw [hc]
      refine le_trans ?_ hlen
      refine (List.sum_le_length_nsmul _ 1 fun n hn => ?_).trans (by simp)
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hn
      simp only [useWeight, Function.comp_apply]
      split_ifs <;> omega
    · have hzero : ∀ n ∈ es.val.map ((useWeight (analysisAt entries) w).elem ∘ element), n = 0 := by
        intro n hn'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn'
        simp only [useWeight, Function.comp_apply]
        refine ite_eq_right fun hf => hinst ?_
        cases hall t ht with
        | ready hi =>
          rename_i x
          simp only [element, force, Out.value.injEq] at hf
          obtain rfl : x = .Instance w := item_of_instance hf
          exact item_instance hi
        | place hpl =>
          simp only [element, force] at hf
          obtain ⟨n, hnn, hnl, hwi⟩ := hpl.typed
          obtain ⟨y, hy, hyt⟩ := h.typed _ _ n hf hnn
          cases hyt with
          | list hll => exact absurd hnl hll
          | item _ hii =>
            rw [val] at hy
            exact within_instance hwi (item_instance (item_of_instance hy ▸ hii))
      rw [List.sum_eq_zero hzero]
      exact Nat.zero_le _

end

end Lemma.Proofs
