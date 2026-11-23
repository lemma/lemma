import LemmaVerified.Numbers
import LemmaVerified.Types

/-! The intake of requests (`core/src/intake.rs`, `CORE.md` 7.2). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open programs Rules

/-! ## Duplicates of `Checking.lean`

`is_kind_spec'` and `find_argument_spec'` can go when the file imports `LemmaVerified.Checking`. -/

@[step]
theorem is_kind_spec' (ty : Ty) (k : operators.Kind) :
    types.is ty k ⦃ b => b = true ↔ kindOfType ty = some k ⦄ := by
  unfold types.is types.kind_of
  have hz : (ty.lists = 0#usize) ↔ ty.lists.val = 0 := by
    constructor
    · intro h; simp [h]
    · intro h; scalar_tac
  by_cases h : ty.lists.val = 0
  · simp only [hz, h, ite_true, kindOfType]
    cases ty.base <;> cases k <;> simp [types.base_kind, baseKind, types.same_kind, operators.same]
  · simp [hz, h, kindOfType, types.same_kind]

theorem Intake.findSome?_range {α β : Type} (l : List α) (f : α → Option β) :
    (List.range l.length).findSome? (fun i => l[i]?.bind f) = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.findSome?_cons, List.findSome?_cons,
      List.findSome?_map, ← ih]
    rfl

@[step]
theorem find_argument_spec' (arguments : Slice Argument) (x : Usize) :
    checking.find_argument arguments x ⦃ r => r = argumentOf arguments.val x ⦄ := by
  unfold checking.find_argument checking.find_argument_loop
  refine spec_mono (find_loop_spec (Slice.len arguments) (checking.argument_at arguments x)
    (g := fun i => arguments.val[i]?.bind fun a => if a.parameter = x then some a.term else none)
    ?_ (checking.find_argument_loop.body arguments x) fun _ _ => rfl) fun r hr => ?_
  · intro i hi
    have hi' : i.val < arguments.val.length := by scalar_tac
    unfold checking.argument_at
    step as ⟨a, ha⟩
    simp only [List.getElem?_eq_getElem hi', Option.bind_some, ← ha]
    split_ifs <;> simp
  · rw [hr, show (Slice.len arguments).val = arguments.val.length by simp, Intake.findSome?_range,
      argumentOf]
    induction arguments.val with
    | nil => rfl
    | cons a l ih =>
      rw [List.findSome?_cons, List.find?_cons, ih]
      by_cases h : a.parameter = x <;> simp [h]

namespace Intake

/-! ## Loops -/

/-- A loop that looks for a fault at every index. -/
theorem fault_loop_spec {α : Type} (n : Usize) (f : Usize → Result (Option α)) {P : Nat → Prop}
    (hf : ∀ i : Usize, i.val < n.val → f i ⦃ r => r = none ↔ P i.val ⦄)
    (body : Option α → Usize → Result (ControlFlow (Option α × Usize) (Option α)))
    (hbody : ∀ found i, body found i =
      if i < n then
        if found.isNone = true then do
          let found1 ← f i
          let i1 ← i + 1#usize
          ok (cont (found1, i1))
        else ok (done found)
      else ok (done found)) :
    loop (fun x => match x with | (found, i) => body found i) (none, 0#usize)
      ⦃ r => r = none ↔ ∀ i, i < n.val → P i ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Option α × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ (q.1 = none ↔ ∀ i, i < q.2.val → P i))
  · rintro ⟨found, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rw [hbody]
    split_ifs with hc ha
    · have hi' : i.val < n.val := by scalar_tac
      have hfi := hf i hi'
      step with hfi as ⟨b, hb⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hb, hi'']
      simp only [Option.isNone_iff_eq_none] at ha
      have hall := h.mp ha
      constructor
      · intro hp j hj
        rcases Nat.lt_or_ge j i.val with hl | hl
        · exact hall j hl
        · have : j = i.val := by omega
          exact this ▸ hp
      · intro hp; exact hp i.val (by omega)
    · simp only [spec_ok]
      simp only [Option.isNone_iff_eq_none] at ha
      constructor
      · intro hx; exact absurd hx ha
      · intro hp; exact h.mpr fun j hj => hp j (by omega)
    · simp only [spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [← this]; exact h
  · exact ⟨by simp, by simp⟩

/-! ## The premises that intake needs -/

theorem firstOf_none {a b c : Prop} (h : firstOf a b c = none) : a := by
  unfold firstOf at h
  split_ifs at h with ha
  exact ha

/-- What intake needs of an accepted program. -/
structure Premises (p : Program) : Prop where
  root : p.root.val < p.definitions.val.length
  listed : ∀ e ∈ p.applications.val, ∃ node application, p.terms.val[e.val]? = some node ∧
    node.term = .Apply application ∧ application.definition.val < p.definitions.val.length
  nested : ∀ definition ∈ p.definitions.val, ∀ e ∈ definition.applications.val,
    ∃ node application, p.terms.val[e.val]? = some node ∧
      node.term = .Apply application ∧ application.definition.val < p.definitions.val.length

theorem applications_premise {p : Program} (h : ∀ site, failing p site = none)
    {applications : List Usize} {d : Option Usize} (hl : ApplicationsListed p applications d) :
    ∀ e ∈ applications, ∃ node application, p.terms.val[e.val]? = some node ∧
      node.term = .Apply application ∧
      application.definition.val < p.definitions.val.length := by
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨node, scope, application, hn, -, -, ht, -⟩ := hl i e hi
  refine ⟨node, application, hn, ht, ?_⟩
  have hs := h (.Term e)
  simp only [failing, hn] at hs
  obtain ⟨scope', -, -, hm⟩ := firstOf_none hs
  rw [ht] at hm
  obtain ⟨-, -, callee, hc, -⟩ := hm
  exact (List.getElem?_eq_some_iff.mp hc).1

theorem premises_of {p : Program} (h : ∀ site, failing p site = none) : Premises p := by
  have hr : RootScoped p := firstOf_none (h .Program)
  refine ⟨hr.2.1, applications_premise h hr.2.2, ?_⟩
  intro definition hd
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
  obtain ⟨u, hu⟩ := exists_index p.definitions (List.getElem?_eq_some_iff.mp hi).1
  have hs := h (.Definition u)
  simp only [failing, hu, hi] at hs
  have hds : DefinitionScoped p u definition := firstOf_none hs
  exact applications_premise h hds.2.2.2.2.2.2

/-! ## Parts -/

/-- An owner of the program. -/
def Valid (p : Program) (owner : intake.Owner) : Prop :=
  (∀ d, owner.definition = some d → d.val < p.definitions.val.length) ∧
  ∀ e, owner.application = some e → e.val < p.terms.val.length

@[step]
theorem has_shape_spec (g : Given) (ty : Ty) :
    intake.has_shape g ty ⦃ b => b = true ↔ Shape g ty ⦄ := by
  unfold intake.has_shape
  cases g with
  | Boolean b =>
    refine spec_mono (is_kind_spec' ty _) fun r hr => ?_
    rw [hr]
    exact ⟨.boolean, fun | .boolean h => h⟩
  | Number q =>
    simp only
    step as ⟨b, hb⟩
    split_ifs with h
    · refine spec_mono (is_exact_spec q) fun r hr => ?_
      rw [hr]
      exact ⟨.number (hb.mp h), fun | .number _ h => h⟩
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro hs
      cases hs with
      | number hk _ => exact h (hb.mpr hk)
  | Ratio q =>
    simp only
    step as ⟨b, hb⟩
    split_ifs with h
    · refine spec_mono (is_exact_spec q) fun r hr => ?_
      rw [hr]
      exact ⟨.ratio (hb.mp h), fun | .ratio _ h => h⟩
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro hs
      cases hs with
      | ratio hk _ => exact h (hb.mpr hk)

theorem is_bound_spec {p : Program} {owner : intake.Owner} (hv : Valid p owner) (x : Usize) :
    intake.is_bound p owner.application x ⦃ b => b = true ↔ Binds p owner x ⦄ := by
  unfold intake.is_bound Binds
  cases ha : owner.application with
  | none => simp
  | some e =>
    have he := hv.2 e ha
    simp only
    step as ⟨node, hn⟩
    have hn' : p.terms.val[e.val]? = some node := by
      rw [hn]; exact List.getElem?_eq_getElem he
    unfold intake.bound_in
    cases ht : node.term with
    | Apply application =>
      simp only
      step as ⟨r, hr⟩
      rw [hr, deref_val]
      simp only [Option.some.injEq, exists_and_left, exists_eq_left', hn', ht, Term.Apply.injEq]
      cases argumentOf application.arguments.val x <;> simp
    | _ => simp [hn', ht]

theorem value_fits_spec (value : Option Given) (parameter : Parameter) (bound : Bool) :
    intake.value_fits value parameter bound
      ⦃ b => b = true ↔ ∀ g, value = some g → bound = false ∧ Shape g parameter.declared ⦄ := by
  unfold intake.value_fits
  cases value with
  | none => simp
  | some g =>
    cases bound with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine spec_mono (has_shape_spec g parameter.declared) fun b hb => ?_
      simp [hb]

theorem check_values_spec {p : Program} {owner : intake.Owner} (hv : Valid p owner)
    (definition : Definition) (part : Part) (n : Usize)
    (hl : part.values.val.length = definition.parameters.val.length) :
    intake.check_values p definition part owner n ⦃ r => r = none ↔
      ∀ (x : Usize) (parameter : Parameter) (g : Given),
        definition.parameters.val[x.val]? = some parameter →
        part.values.val[x.val]? = some (some g) →
        ¬ Binds p owner x ∧ Shape g parameter.declared ⦄ := by
  unfold intake.check_values intake.check_values_loop
  refine spec_mono (fault_loop_spec (alloc.vec.Vec.len definition.parameters)
    (intake.check_value p definition part owner n)
    (P := fun i => ∀ (x : Usize) (parameter : Parameter) (g : Given), x.val = i →
        definition.parameters.val[x.val]? = some parameter →
        part.values.val[x.val]? = some (some g) →
        ¬ Binds p owner x ∧ Shape g parameter.declared) ?_
    (intake.check_values_loop.body p definition part owner n) fun _ _ => rfl) fun r hr => ?_
  · intro x hx
    have hx' : x.val < definition.parameters.val.length := by scalar_tac
    unfold intake.check_value
    step as ⟨value, hvalue⟩
    step as ⟨parameter, hparameter⟩
    step with is_bound_spec hv x as ⟨b, hb⟩
    step with value_fits_spec as ⟨r, hr⟩
    have h1 : definition.parameters.val[x.val]? = some parameter := by
      rw [hparameter]; exact List.getElem?_eq_getElem hx'
    have h2 : part.values.val[x.val]? = some value := by
      rw [hvalue]; exact List.getElem?_eq_getElem (by omega)
    have hb' : b = false ↔ ¬ Binds p owner x := by rw [← hb]; simp
    have key : r = true ↔ ∀ (y : Usize) (parameter : Parameter) (g : Given), y.val = x.val →
        definition.parameters.val[y.val]? = some parameter →
        part.values.val[y.val]? = some (some g) →
        ¬ Binds p owner y ∧ Shape g parameter.declared := by
      rw [hr]
      constructor
      · intro h y q g hy hq hg
        obtain rfl : y = x := by scalar_tac
        rw [h1] at hq
        rw [h2] at hg
        obtain rfl := Option.some.inj hq
        have := h g (Option.some.inj hg)
        exact ⟨hb'.mp this.1, this.2⟩
      · rintro h g rfl
        have := h x parameter g rfl h1 h2
        exact ⟨hb'.mpr this.1, this.2⟩
    rw [← key]
    cases r <;> simp
  · rw [hr]
    constructor
    · intro h x parameter g hp hg
      have : x.val < definition.parameters.val.length := (List.getElem?_eq_some_iff.mp hp).1
      exact h x.val (by simpa using this) x parameter g rfl hp hg
    · intro h i _ x parameter g _ hp hg
      exact h x parameter g hp hg

theorem check_part_spec {p : Program} {owner : intake.Owner} (hv : Valid p owner) (part : Part)
    (n : Usize) : intake.check_part p part owner n ⦃ r => r = none ↔ PartFits p owner part ⦄ := by
  unfold intake.check_part PartFits ownApplications
  cases hd : owner.definition with
  | none =>
    step with alloc.vec.Vec.is_empty.spec as ⟨b, hb⟩
    have h1 : (alloc.vec.Vec.len part.children = alloc.vec.Vec.len p.applications) ↔
        part.children.val.length = p.applications.val.length := by
      constructor <;> intro h <;> scalar_tac
    have h2 : b = true ↔ part.values.val = [] := by simp [hb]
    simp only [h1, h2]
    split_ifs with ha hl <;> simp [*]
  | some d =>
    have hd' := hv.1 d hd
    simp only
    step as ⟨definition, hdef⟩
    have hdef' : p.definitions.val[d.val]? = some definition := by
      rw [hdef]; exact List.getElem?_eq_getElem hd'
    simp only [hdef', Option.some.injEq, exists_eq_left']
    unfold intake.check_sized
    have h1 : (alloc.vec.Vec.len part.values = alloc.vec.Vec.len definition.parameters) ↔
        part.values.val.length = definition.parameters.val.length := by
      constructor <;> intro h <;> scalar_tac
    have h2 : (alloc.vec.Vec.len part.children = alloc.vec.Vec.len definition.applications) ↔
        part.children.val.length = definition.applications.val.length := by
      constructor <;> intro h <;> scalar_tac
    simp only [h1, h2]
    split_ifs with ha hb
    · refine spec_mono (check_values_spec hv definition part n ha) fun r hr => ?_
      rw [hr]
      exact ⟨fun h => ⟨hb, ha, h⟩, fun h => h.2.2⟩
    · simp [hb]
    · simp [ha]

/-! ## Progress -/

/-- The owners that make a request well formed. -/
structure Witness (p : Program) (request : Request) (owners : List intake.Owner) : Prop where
  length : owners.length = request.parts.val.length
  first : owners[0]? = some ⟨none, none⟩
  second : owners[1]? = some ⟨some p.root, none⟩
  fits : ∀ (n : Nat) part owner, request.parts.val[n]? = some part → owners[n]? = some owner →
    PartFits p owner part
  children : ∀ (n k : Nat) (c : Usize) owner, childOf request n k = some c →
    owners[n]? = some owner → n < c.val ∧ 2 ≤ c.val ∧
      ∃ e d, (ownApplications p owner)[k]? = some e ∧ appliedBy p e = some d ∧
        owners[c.val]? = some ⟨some d, some e⟩
  unique : ∀ n k n' k' c, childOf request n k = some c → childOf request n' k' = some c →
    n = n' ∧ k = k'
  owned : ∀ c : Usize, 2 ≤ c.val → c.val < request.parts.val.length →
    ∃ n k, childOf request n k = some c

theorem wellFormed_iff {p : Program} {request : Request} :
    WellFormed p request ↔ ∃ owners, Witness p request owners := by
  constructor
  · rintro ⟨owners, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨owners, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨owners, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨owners, h1, h2, h3, h4, h5, h6, h7⟩

/-- The children before a position: of the parts before `n`, and of `n` those before `k`. -/
def Before (n k m j : Nat) : Prop := m < n ∨ (m = n ∧ j < k)

/-- What holds when the children before a position are checked. -/
structure Progress (p : Program) (request : Request) (n k : Nat)
    (owners : List (Option intake.Owner)) : Prop where
  length : owners.length = request.parts.val.length
  first : owners[0]? = some (some ⟨none, none⟩)
  second : owners[1]? = some (some ⟨some p.root, none⟩)
  valid : ∀ (c : Nat) o, owners[c]? = some (some o) → Valid p o
  fits : ∀ m, m < n → ∃ part o, request.parts.val[m]? = some part ∧
    owners[m]? = some (some o) ∧ PartFits p o part
  children : ∀ (m j : Nat) (c : Usize), Before n k m j → childOf request m j = some c →
    m < c.val ∧ 2 ≤ c.val ∧ ∃ o e d, owners[m]? = some (some o) ∧
      (ownApplications p o)[j]? = some e ∧ appliedBy p e = some d ∧
      owners[c.val]? = some (some ⟨some d, some e⟩)
  unique : ∀ m j m' j' c, Before n k m j → Before n k m' j' → childOf request m j = some c →
    childOf request m' j' = some c → m = m' ∧ j = j'
  owned : ∀ (c : Nat) o, 2 ≤ c → owners[c]? = some (some o) →
    ∃ m j u, u.val = c ∧ Before n k m j ∧ childOf request m j = some u
  agrees : ∀ ws, Witness p request ws → ∀ (c : Nat) o, owners[c]? = some (some o) →
    ws[c]? = some o

/-- What a checking function gives: no fault and progress, or a fault, which is one. -/
def Outcome (p : Program) (request : Request) (n k : Nat) (checking : intake.Checking) : Prop :=
  (checking.fault = none ∧ Progress p request n k checking.owners.val) ∨
  (checking.fault ≠ none ∧ ¬ WellFormed p request)

variable {p : Program} {request : Request}

theorem childOf_eq {n k : Nat} {part : Part} (hp : request.parts.val[n]? = some part) :
    childOf request n k = (part.children.val[k]?).bind id := by
  simp only [childOf, hp, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- All parts are checked: the request is well formed. -/
theorem progress_done (h : Progress p request request.parts.val.length 0 owners) :
    WellFormed p request := by
  have hall : ∀ m j c, childOf request m j = some c →
      Before request.parts.val.length 0 m j := by
    intro m j c hc
    left
    unfold childOf at hc
    cases hp : request.parts.val[m]? with
    | none => simp [hp] at hc
    | some part => exact (List.getElem?_eq_some_iff.mp hp).1
  have hget : ∀ m, m < request.parts.val.length → ∃ o, owners[m]? = some (some o) := by
    intro m hm
    obtain ⟨_, o, -, ho, -⟩ := h.fits m hm
    exact ⟨o, ho⟩
  let f : Option intake.Owner → intake.Owner := fun o => o.getD ⟨none, none⟩
  have hto : ∀ (m : Nat) o, owners[m]? = some (some o) → (owners.map f)[m]? = some o := by
    intro m o ho
    simp [List.getElem?_map, ho, f]
  have hof : ∀ (m : Nat) o, (owners.map f)[m]? = some o → owners[m]? = some (some o) := by
    intro m o ho
    have hm : m < (owners.map f).length := (List.getElem?_eq_some_iff.mp ho).1
    rw [List.length_map, h.length] at hm
    obtain ⟨o', ho'⟩ := hget m hm
    rw [hto m o' ho'] at ho
    rw [ho', Option.some.inj ho]
  refine wellFormed_iff.mpr ⟨owners.map f, ?_, hto _ _ h.first, hto _ _ h.second, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, h.length]
  · intro n part owner hp ho
    obtain ⟨part', o, hp', ho', hfit⟩ := h.fits n (List.getElem?_eq_some_iff.mp hp).1
    rw [hp] at hp'
    rw [hof n owner ho] at ho'
    obtain rfl := Option.some.inj hp'
    obtain rfl := Option.some.inj (Option.some.inj ho')
    exact hfit
  · intro n k c owner hc ho
    obtain ⟨h1, h2, o, e, d, ho', he, hd, hcd⟩ := h.children n k c (hall _ _ _ hc) hc
    rw [hof n owner ho] at ho'
    obtain rfl := Option.some.inj (Option.some.inj ho')
    exact ⟨h1, h2, e, d, he, hd, hto _ _ hcd⟩
  · intro n k n' k' c hc hc'
    exact h.unique n k n' k' c (hall _ _ _ hc) (hall _ _ _ hc') hc hc'
  · intro c h2 hc
    obtain ⟨o, ho⟩ := hget c.val hc
    obtain ⟨m, j, u, hu, -, hm⟩ := h.owned c.val o h2 ho
    obtain rfl : u = c := by scalar_tac
    exact ⟨m, j, hm⟩

/-- The next part fits and its children are checked. -/
theorem progress_next (h : Progress p request n part.children.val.length owners)
    (hp : request.parts.val[n]? = some part) (ho : owners[n]? = some (some owner))
    (hf : PartFits p owner part) : Progress p request (n + 1) 0 owners := by
  have hb : ∀ m j c, Before (n + 1) 0 m j → childOf request m j = some c →
      Before n part.children.val.length m j := by
    intro m j c hm hc
    rcases hm with hm | ⟨-, hj⟩
    · rcases Nat.lt_or_ge m n with hl | hl
      · exact .inl hl
      · obtain rfl : m = n := by omega
        refine .inr ⟨rfl, ?_⟩
        rw [childOf_eq hp] at hc
        cases hj : part.children.val[j]? with
        | none => simp [hj] at hc
        | some x => exact (List.getElem?_eq_some_iff.mp hj).1
    · omega
  refine ⟨h.length, h.first, h.second, h.valid, ?_, ?_, ?_, ?_, h.agrees⟩
  · intro m hm
    rcases Nat.lt_or_ge m n with hl | hl
    · exact h.fits m hl
    · obtain rfl : m = n := by omega
      exact ⟨part, owner, hp, ho, hf⟩
  · intro m j c hm hc
    exact h.children m j c (hb m j c hm hc) hc
  · intro m j m' j' c hm hm' hc hc'
    exact h.unique m j m' j' c (hb _ _ _ hm hc) (hb _ _ _ hm' hc') hc hc'
  · intro c o h2 hc
    obtain ⟨m, j, u, hu, hm, hj⟩ := h.owned c o h2 hc
    refine ⟨m, j, u, hu, ?_, hj⟩
    rcases hm with hm | ⟨rfl, -⟩
    · exact .inl (by omega)
    · exact .inl (by omega)

/-- There is no child at the next position. -/
theorem progress_skip (h : Progress p request n k owners) (hc : childOf request n k = none) :
    Progress p request n (k + 1) owners := by
  have hb : ∀ m j c, Before n (k + 1) m j → childOf request m j = some c → Before n k m j := by
    intro m j c hm hj
    rcases hm with hm | ⟨rfl, hl⟩
    · exact .inl hm
    · rcases Nat.lt_or_ge j k with h | h
      · exact .inr ⟨rfl, h⟩
      · obtain rfl : j = k := by omega
        rw [hc] at hj
        cases hj
  refine ⟨h.length, h.first, h.second, h.valid, h.fits, ?_, ?_, ?_, h.agrees⟩
  · intro m j c hm hc
    exact h.children m j c (hb m j c hm hc) hc
  · intro m j m' j' c hm hm' hc hc'
    exact h.unique m j m' j' c (hb _ _ _ hm hc) (hb _ _ _ hm' hc') hc hc'
  · intro c o h2 hc
    obtain ⟨m, j, u, hu, hm, hj⟩ := h.owned c o h2 hc
    refine ⟨m, j, u, hu, ?_, hj⟩
    rcases hm with hm | ⟨rfl, hl⟩
    · exact .inl hm
    · exact .inr ⟨rfl, by omega⟩

/-- A position with a child is checked: the child has its owner. -/
theorem progress_own (h : Progress p request n k owners) (hc : childOf request n k = some c)
    (ho : owners[n]? = some (some owner)) (he : (ownApplications p owner)[k]? = some e)
    (hd : appliedBy p e = some d) (hdl : d.val < p.definitions.val.length)
    (hel : e.val < p.terms.val.length) (hn : n < c.val) (hcl : c.val < owners.length)
    (hno : owners[c.val]? = some none) :
    Progress p request n (k + 1) (owners.set c.val (some ⟨some d, some e⟩)) := by
  have hc2 : 2 ≤ c.val := by
    rcases Nat.lt_or_ge c.val 2 with hl | hl
    · have : c.val = 0 ∨ c.val = 1 := by omega
      rcases this with h0 | h1
      · omega
      · rw [h1, h.second] at hno
        cases hno
    · exact hl
  have hkeep : ∀ (m : Nat) o, owners[m]? = some (some o) →
      (owners.set c.val (some ⟨some d, some e⟩))[m]? = some (some o) := by
    intro m o hm
    have : c.val ≠ m := by
      rintro rfl
      rw [hno] at hm
      cases hm
    rw [List.getElem?_set_ne this, hm]
  have hnew : (owners.set c.val (some ⟨some d, some e⟩ : Option intake.Owner))[c.val]? =
      some (some ⟨some d, some e⟩) := List.getElem?_set_self hcl
  have hback : ∀ (m : Nat) o, (owners.set c.val (some ⟨some d, some e⟩))[m]? = some (some o) →
      (m = c.val ∧ o = ⟨some d, some e⟩) ∨ owners[m]? = some (some o) := by
    intro m o hm
    by_cases hmc : c.val = m
    · subst hmc
      rw [hnew] at hm
      exact .inl ⟨rfl, (Option.some.inj (Option.some.inj hm)).symm⟩
    · rw [List.getElem?_set_ne hmc] at hm
      exact .inr hm
  have hb : ∀ m j, Before n (k + 1) m j → Before n k m j ∨ (m = n ∧ j = k) := by
    intro m j hm
    unfold Before at *
    omega
  have hfresh : ∀ m j, Before n k m j → childOf request m j ≠ some c := by
    intro m j hm hj
    obtain ⟨-, -, o, e', d', -, -, -, hcd⟩ := h.children m j c hm hj
    rw [hno] at hcd
    cases hcd
  refine ⟨by simpa using h.length, hkeep _ _ h.first, hkeep _ _ h.second, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m o hm
    rcases hback m o hm with ⟨-, rfl⟩ | hm
    · refine ⟨?_, ?_⟩
      · rintro d' hd'; obtain rfl := Option.some.inj hd'; exact hdl
      · rintro e' he'; obtain rfl := Option.some.inj he'; exact hel
    · exact h.valid m o hm
  · intro m hm
    obtain ⟨part, o, hp, hmo, hf⟩ := h.fits m hm
    exact ⟨part, o, hp, hkeep _ _ hmo, hf⟩
  · intro m j c' hm hj
    rcases hb m j hm with hm | ⟨rfl, rfl⟩
    · obtain ⟨h1, h2, o, e', d', ho', he', hd', hcd⟩ := h.children m j c' hm hj
      exact ⟨h1, h2, o, e', d', hkeep _ _ ho', he', hd', hkeep _ _ hcd⟩
    · rw [hc] at hj
      obtain rfl := Option.some.inj hj
      exact ⟨hn, hc2, owner, e, d, hkeep _ _ ho, he, hd, hnew⟩
  · intro m j m' j' c' hm hm' hj hj'
    rcases hb m j hm with hm | ⟨rfl, rfl⟩ <;> rcases hb m' j' hm' with hm' | ⟨rfl, rfl⟩
    · exact h.unique m j m' j' c' hm hm' hj hj'
    · rw [hc] at hj'
      exact absurd (hj.trans hj'.symm) (hfresh m j hm)
    · rw [hc] at hj
      exact absurd (hj'.trans hj.symm) (hfresh m' j' hm')
    · exact ⟨rfl, rfl⟩
  · intro m o h2 hm
    rcases hback m o hm with ⟨rfl, -⟩ | hm
    · exact ⟨n, k, c, rfl, .inr ⟨rfl, by omega⟩, hc⟩
    · obtain ⟨m', j, u, hu, hm', hj⟩ := h.owned m o h2 hm
      refine ⟨m', j, u, hu, ?_, hj⟩
      unfold Before at *
      omega
  · intro ws hws m o hm
    rcases hback m o hm with ⟨rfl, rfl⟩ | hm
    · obtain ⟨-, -, e', d', he', hd', hcd⟩ :=
        hws.children n k c owner hc (h.agrees ws hws n owner ho)
      rw [he] at he'
      obtain rfl := Option.some.inj he'
      rw [hd] at hd'
      obtain rfl := Option.some.inj hd'
      exact hcd
    · exact h.agrees ws hws m o hm

/-- A child that cannot have its owner: the request is not well formed. -/
theorem own_fault (h : Progress p request n k owners) (hc : childOf request n k = some c)
    (ho : owners[n]? = some (some owner))
    (hx : ¬ (n < c.val ∧ c.val < owners.length ∧ owners[c.val]? = some none)) :
    ¬ WellFormed p request := by
  rw [wellFormed_iff]
  rintro ⟨ws, hws⟩
  obtain ⟨h1, h2, e, d, -, -, hcd⟩ := hws.children n k c owner hc (h.agrees ws hws n owner ho)
  have hl : c.val < owners.length := by
    rw [h.length, ← hws.length]
    exact (List.getElem?_eq_some_iff.mp hcd).1
  refine hx ⟨h1, hl, ?_⟩
  cases hg : owners[c.val] with
  | none => rw [List.getElem?_eq_getElem hl, hg]
  | some o =>
    obtain ⟨m, j, u, hu, hm, hj⟩ := h.owned c.val o h2 (by rw [List.getElem?_eq_getElem hl, hg])
    obtain rfl : u = c := by scalar_tac
    obtain ⟨rfl, rfl⟩ := hws.unique m j n k u hj hc
    unfold Before at hm
    omega

/-- A part without an owner: the request is not well formed. -/
theorem no_owner (h : Progress p request n 0 owners) (hn : n < request.parts.val.length)
    (ho : owners[n]? = some none) : ¬ WellFormed p request := by
  rw [wellFormed_iff]
  rintro ⟨ws, hws⟩
  have h2 : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with hl | hl
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · rw [h.first] at ho; cases ho
      · rw [h.second] at ho; cases ho
    · exact hl
  obtain ⟨u, rfl⟩ := exists_index request.parts hn
  obtain ⟨m, j, hm⟩ := hws.owned u h2 hn
  have hml : m < ws.length := by
    rw [hws.length]
    unfold childOf at hm
    cases hp : request.parts.val[m]? with
    | none => simp [hp] at hm
    | some part => exact (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨hlt, -⟩ := hws.children m j u ws[m] hm (List.getElem?_eq_getElem hml)
  obtain ⟨-, -, o, e, d, -, -, -, hcd⟩ := h.children m j u (.inl hlt) hm
  rw [ho] at hcd
  cases hcd

/-- A part that does not fit: the request is not well formed. -/
theorem not_fitting (h : Progress p request n 0 owners) (hp : request.parts.val[n]? = some part)
    (ho : owners[n]? = some (some owner)) (hf : ¬ PartFits p owner part) :
    ¬ WellFormed p request := by
  rw [wellFormed_iff]
  rintro ⟨ws, hws⟩
  exact hf (hws.fits n part owner hp (h.agrees ws hws n owner ho))

/-! ## The functions -/

theorem applications_of_spec {owner : intake.Owner} (hv : Valid p owner) {k : Usize}
    (hk : k.val < (ownApplications p owner).length) :
    intake.applications_of p owner k
      ⦃ e => (ownApplications p owner)[k.val]? = some e ⦄ := by
  unfold intake.applications_of
  unfold ownApplications at *
  cases hd : owner.definition with
  | none =>
    simp only [hd] at hk ⊢
    step as ⟨e, he⟩
    rw [he]; exact List.getElem?_eq_getElem hk
  | some d =>
    have hd' := hv.1 d hd
    simp only [hd, List.getElem?_eq_getElem hd'] at hk ⊢
    step as ⟨definition, hdef⟩
    rw [← hdef] at hk ⊢
    step as ⟨e, he⟩
    rw [he]; exact List.getElem?_eq_getElem hk

theorem own_applications_premise (hpre : Premises p) {owner : intake.Owner} :
    ∀ e ∈ ownApplications p owner, ∃ node application, p.terms.val[e.val]? = some node ∧
      node.term = .Apply application ∧
      application.definition.val < p.definitions.val.length := by
  unfold ownApplications
  split
  · exact hpre.listed
  · split
    · next h => exact hpre.nested _ (List.mem_of_getElem? h)
    · simp

theorem own_spec (checking : intake.Checking) (n c : Usize) (owner : intake.Owner) :
    intake.own checking n c owner ⦃ r =>
      if n.val < c.val ∧ c.val < checking.owners.val.length ∧
          checking.owners.val[c.val]? = some none
      then r.fault = checking.fault ∧ r.owners.val = checking.owners.val.set c.val (some owner)
      else r.fault ≠ none ⦄ := by
  unfold intake.own
  simp only
  have h1 : n < c ↔ n.val < c.val := by scalar_tac
  have h2 : c < alloc.vec.Vec.len checking.owners ↔ c.val < checking.owners.val.length := by
    scalar_tac
  by_cases hn : n < c
  · rw [ite_eq_left hn]
    by_cases hc : c < alloc.vec.Vec.len checking.owners
    · rw [ite_eq_left hc]
      have hc' := h2.mp hc
      step as ⟨o, ho⟩
      have ho' : checking.owners.val[c.val]? = some o := by
        rw [ho]; exact List.getElem?_eq_getElem hc'
      cases o with
      | none =>
        simp only [Option.isNone_none, ite_true]
        step as ⟨old, back, hold, hback⟩
        rw [ite_eq_left ⟨h1.mp hn, hc', ho'⟩]
        simp [hback]
      | some o => simp [ho']
    · rw [ite_eq_right hc]
      have hc' := mt h2.mpr hc
      simp [hc']
  · rw [ite_eq_right hn]
    have hn' := mt h1.mpr hn
    simp [hn']

theorem own_child_spec (hpre : Premises p) {part : Part} {owner : intake.Owner} {n k : Usize}
    {checking : intake.Checking} (hfault : checking.fault = none)
    (h : Progress p request n.val k.val checking.owners.val)
    (hp : request.parts.val[n.val]? = some part)
    (ho : checking.owners.val[n.val]? = some (some owner)) (hf : PartFits p owner part)
    (hk : k.val < part.children.val.length) :
    intake.own_child p part owner n k checking ⦃ r =>
      Outcome p request n.val (k.val + 1) r ∧ (r.fault = none →
        r.owners.val[n.val]? = some (some owner)) ⦄ := by
  have hv := h.valid _ _ ho
  unfold intake.own_child
  step as ⟨o, hchild⟩
  have hch : childOf request n.val k.val = o := by
    rw [childOf_eq hp, List.getElem?_eq_getElem hk, ← hchild]
    rfl
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨.inl ⟨hfault, progress_skip h hch⟩, fun _ => ho⟩
  | some c =>
    simp only
    step with applications_of_spec hv (k := k) (by rw [← hf.1]; exact hk) as ⟨e, he⟩
    obtain ⟨node, application, hnode, hterm, hdl⟩ :=
      own_applications_premise hpre e (List.mem_of_getElem? he)
    have hel : e.val < p.terms.val.length := (List.getElem?_eq_some_iff.mp hnode).1
    step as ⟨node', hnode'⟩
    obtain rfl : node' = node := by
      rw [List.getElem?_eq_getElem hel] at hnode
      rw [hnode']
      exact Option.some.inj hnode
    have hd : appliedBy p e = some application.definition := by
      simp [appliedBy, hnode, hterm]
    have hown : intake.owner_of node' e ⦃ o => o = ⟨some application.definition, some e⟩ ⦄ := by
      simp [intake.owner_of, hterm]
    step with hown as ⟨o, hoo⟩
    subst hoo
    refine spec_mono (own_spec checking n c _) fun r hr => ?_
    split_ifs at hr with hx
    · obtain ⟨hrf, hro⟩ := hr
      refine ⟨.inl ⟨hrf.trans hfault, ?_⟩, fun _ => ?_⟩
      · rw [hro]
        exact progress_own h hch ho he hd hdl hel hx.1 hx.2.1 hx.2.2
      · have : c.val ≠ n.val := by omega
        rw [hro, List.getElem?_set_ne this, ho]
    · exact ⟨.inr ⟨hr, own_fault h hch ho hx⟩, fun h0 => absurd h0 hr⟩

theorem own_children_spec (hpre : Premises p) {part : Part} {owner : intake.Owner} {n : Usize}
    {checking : intake.Checking} (hfault : checking.fault = none)
    (h : Progress p request n.val 0 checking.owners.val)
    (hp : request.parts.val[n.val]? = some part)
    (ho : checking.owners.val[n.val]? = some (some owner)) (hf : PartFits p owner part) :
    intake.own_children p part owner n checking
      ⦃ r => Outcome p request (n.val + 1) 0 r ⦄ := by
  unfold intake.own_children intake.own_children_loop
  apply loop.spec_decr_nat
    (measure := fun (q : intake.Checking × Usize) => part.children.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ part.children.val.length ∧
      Outcome p request n.val q.2.val q.1 ∧
      (q.1.fault = none → q.1.owners.val[n.val]? = some (some owner)))
  · rintro ⟨all, k⟩ ⟨hk, hout, hown⟩
    simp only at hk hout hown ⊢
    unfold intake.own_children_loop.body
    simp only
    split_ifs with hc ha
    · have hk' : k.val < part.children.val.length := by scalar_tac
      have hnone : all.fault = none := by simpa using ha
      rcases hout with ⟨-, hpr⟩ | ⟨hx, -⟩
      · step with own_child_spec hpre hnone hpr hp (hown hnone) hf hk' as ⟨r, hr1, hr2⟩
        step as ⟨k', hk''⟩
        refine ⟨by scalar_tac, ?_, hr2, by scalar_tac⟩
        rw [hk'']; exact hr1
      · exact absurd hnone hx
    · simp only [spec_ok]
      rcases hout with ⟨hx, -⟩ | hout
      · simp [hx] at ha
      · exact .inr hout
    · simp only [spec_ok]
      have hkl : k.val = part.children.val.length := by scalar_tac
      rcases hout with ⟨hx, hpr⟩ | hout
      · rw [hkl] at hpr
        exact .inl ⟨hx, progress_next hpr hp (hown hx) hf⟩
      · exact .inr hout
  · exact ⟨by simp, .inl ⟨hfault, h⟩, fun _ => ho⟩

theorem check_next_spec (hpre : Premises p) {n : Usize} {checking : intake.Checking}
    (hn : n.val < request.parts.val.length) (hfault : checking.fault = none)
    (h : Progress p request n.val 0 checking.owners.val) :
    intake.check_next p (alloc.vec.Vec.deref request.parts) n checking
      ⦃ r => Outcome p request (n.val + 1) 0 r ⦄ := by
  unfold intake.check_next
  have hl : n.val < checking.owners.val.length := by rw [h.length]; exact hn
  step as ⟨o, ho⟩
  have ho' : checking.owners.val[n.val]? = some o := by
    rw [ho]; exact List.getElem?_eq_getElem hl
  cases o with
  | none =>
    simp only [intake.with_fault, spec_ok]
    exact .inr ⟨by simp, no_owner h hn ho'⟩
  | some owner =>
    simp only
    step with Slice.index_usize_spec (alloc.vec.Vec.deref request.parts) n (by simpa using hn)
      as ⟨part, hpart⟩
    have hp : request.parts.val[n.val]? = some part := by
      rw [hpart, List.getElem?_eq_getElem hn]
      simp
    unfold intake.check_owned
    step with check_part_spec (h.valid _ _ ho') part n as ⟨f, hf⟩
    cases f with
    | none =>
      simp only [Option.isNone_none, ite_true]
      exact own_children_spec hpre hfault h hp ho' (hf.mp rfl)
    | some f =>
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, intake.with_fault, spec_ok]
      exact .inr ⟨by simp, not_fitting h hp ho' fun hc => by simp at hf; exact hf hc⟩

theorem first_owners_spec (p : Program) :
    intake.first_owners p ⦃ v =>
      v.val = [some ⟨none, none⟩, some ⟨some p.root, none⟩] ⦄ := by
  unfold intake.first_owners intake.with_owner
  step as ⟨v, hv⟩
  step as ⟨w, hw⟩
  simp [hw, hv]

theorem no_owners_spec (owners : alloc.vec.Vec (Option intake.Owner)) (count : Usize)
    (hl : owners.val.length ≤ count.val) :
    intake.no_owners owners count ⦃ v =>
      v.val = owners.val ++ List.replicate (count.val - owners.val.length) none ⦄ := by
  unfold intake.no_owners intake.no_owners_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option intake.Owner)) => count.val - q.val.length)
    (inv := fun q => q.val.length ≤ count.val ∧
      ∃ k, q.val = owners.val ++ List.replicate k none)
  · rintro q ⟨h1, k, h2⟩
    have hk : q.val.length = owners.val.length + k := by rw [h2]; simp
    unfold intake.no_owners_loop.body intake.with_owner
    simp only
    split_ifs with hc
    · have hlt : q.val.length < count.val := by scalar_tac
      step as ⟨w, hw⟩
      have hwl : w.val.length = q.val.length + 1 := by rw [hw]; simp
      refine ⟨by omega, ⟨k + 1, ?_⟩, by omega⟩
      rw [hw, h2, List.append_assoc, List.replicate_succ']
    · simp only [spec_ok]
      have hcl : q.val.length = count.val := by scalar_tac
      have hd : count.val - owners.val.length = k := by omega
      rw [hd, h2]
  · exact ⟨hl, 0, by simp⟩

/-- What holds at the start. -/
theorem progress_start (hpre : Premises p) (hl : 2 ≤ request.parts.val.length) :
    Progress p request 0 0 ([some ⟨none, none⟩, some ⟨some p.root, none⟩] ++
      List.replicate (request.parts.val.length - 2) none) := by
  have hcase : ∀ (c : Nat) o, ([some ⟨none, none⟩, some ⟨some p.root, none⟩] ++
      List.replicate (request.parts.val.length - 2) none :
        List (Option intake.Owner))[c]? = some (some o) →
      (c = 0 ∧ o = ⟨none, none⟩) ∨ (c = 1 ∧ o = ⟨some p.root, none⟩) := by
    intro c o hc
    match c with
    | 0 => left; simpa using hc.symm
    | 1 => right; simpa using hc.symm
    | c + 2 => simp [List.getElem?_replicate] at hc
  have hno : ∀ m j, ¬ Before 0 0 m j := by
    intro m j hm
    unfold Before at hm
    omega
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · intro c o hc
    rcases hcase c o hc with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨by simp, by simp⟩
    · refine ⟨?_, by simp⟩
      rintro d hd
      obtain rfl := Option.some.inj hd
      exact hpre.root
  · intro m hm; omega
  · intro m j c hm; exact absurd hm (hno m j)
  · intro m j m' j' c hm; exact absurd hm (hno m j)
  · intro c o h2 hc
    rcases hcase c o hc with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · intro ws hws c o hc
    rcases hcase c o hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hws.first
    · exact hws.second

theorem check_parts_spec (hpre : Premises p) (hl : 2 ≤ request.parts.val.length) :
    intake.check_parts p (alloc.vec.Vec.deref request.parts) ⦃ r =>
      (r.fault = none ∧ WellFormed p request) ∨ (r.fault ≠ none ∧ ¬ WellFormed p request) ⦄ := by
  unfold intake.check_parts
  step with first_owners_spec as ⟨v, hv⟩
  have hlen : (Slice.len (alloc.vec.Vec.deref request.parts)).val =
      request.parts.val.length := by simp
  step with no_owners_spec v _ (by rw [hlen, hv]; exact hl) as ⟨w, hw⟩
  unfold intake.check_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : intake.Checking × Usize) => request.parts.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ request.parts.val.length ∧ Outcome p request q.2.val 0 q.1)
  · rintro ⟨checking, n⟩ ⟨hn, hout⟩
    simp only at hn hout ⊢
    unfold intake.check_parts_loop.body
    simp only
    split_ifs with hc ha
    · have hn' : n.val < request.parts.val.length := by scalar_tac
      have hnone : checking.fault = none := by simpa using ha
      rcases hout with ⟨-, hpr⟩ | ⟨hx, -⟩
      · step with check_next_spec hpre hn' hnone hpr as ⟨r, hr⟩
        step as ⟨n', hn''⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hn'']; exact hr
      · exact absurd hnone hx
    · simp only [spec_ok]
      rcases hout with ⟨hx, -⟩ | hout
      · simp [hx] at ha
      · exact .inr hout
    · simp only [spec_ok]
      have hnl : n.val = request.parts.val.length := by scalar_tac
      rcases hout with ⟨hx, hpr⟩ | hout
      · rw [hnl] at hpr
        exact .inl ⟨hx, progress_done hpr⟩
      · exact .inr hout
  · refine ⟨by simp, .inl ⟨rfl, ?_⟩⟩
    rw [hw, hv, hlen]
    exact progress_start hpre hl

end Intake

/-- 7.2: `intake` always answers, and accepts exactly the well formed requests. -/
theorem intake_law_of_premises (plan : planning.Plan)
    (h : ∀ site, failing plan.program site = none) (request : Request) :
    (WellFormed plan.program request ∧ intake.intake plan request = ok .Accepted) ∨
    (¬ WellFormed plan.program request ∧
      ∃ f, intake.intake plan request = ok (.Rejected f)) := by
  unfold intake.intake
  simp only
  split_ifs with hl
  · right
    have hl' : request.parts.val.length < 2 := by scalar_tac
    refine ⟨?_, _, rfl⟩
    rintro ⟨owners, h1, -, h3, -⟩
    have := (List.getElem?_eq_some_iff.mp h3).1
    omega
  · have hl' : 2 ≤ request.parts.val.length := by scalar_tac
    obtain ⟨c, hc, hr⟩ := spec_imp_exists (Intake.check_parts_spec (Intake.premises_of h) hl')
    simp only [hc]
    rcases hr with ⟨hf, hw⟩ | ⟨hf, hw⟩
    · exact .inl ⟨hw, by simp [intake.intake_fault, hf]⟩
    · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hf
      exact .inr ⟨hw, f, by simp [intake.intake_fault, hf]⟩

end Lemma.Proofs
