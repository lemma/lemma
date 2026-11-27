import Proofs.Checking
import Proofs.Lists

/-! The intake of requests (`core/src/evaluation/intake.rs`, `CORE.md` 7.2). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open ir.program evaluation.request Specification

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

/-- What a checking function gives: no fault, or a fault with a reason. -/
def Outcome (P : evaluation.intake.Checking → Prop) (R : Prop) (r : evaluation.intake.Checking) : Prop :=
  (r.fault = none ∧ P r) ∨ (r.fault ≠ none ∧ R)

/-- A loop that checks at every index, until there is a fault. -/
theorem checking_loop_spec (n : Usize) (f : evaluation.intake.Checking → Usize → Result evaluation.intake.Checking)
    {P : Nat → evaluation.intake.Checking → Prop} {R : Prop}
    (hf : ∀ (c : evaluation.intake.Checking) (i : Usize), i.val < n.val → c.fault = none → P i.val c →
      f c i ⦃ Outcome (P (i.val + 1)) R ⦄)
    (body : evaluation.intake.Checking → Usize →
      Result (ControlFlow (evaluation.intake.Checking × Usize) evaluation.intake.Checking))
    (hbody : ∀ c i, body c i =
      if i < n then
        if c.fault.isNone = true then do
          let c1 ← f c i
          let i1 ← i + 1#usize
          ok (cont (c1, i1))
        else ok (done c)
      else ok (done c))
    (c : evaluation.intake.Checking) (hc : Outcome (P 0) R c) :
    loop (fun x => match x with | (c, i) => body c i) (c, 0#usize)
      ⦃ Outcome (P n.val) R ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : evaluation.intake.Checking × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ Outcome (P q.2.val) R q.1)
  · rintro ⟨c, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rw [hbody]
    split_ifs with hl ha
    · have hi' : i.val < n.val := by scalar_tac
      have hnone : c.fault = none := by simpa using ha
      rcases h with ⟨-, hp⟩ | ⟨hx, -⟩
      · have hfi := hf c i hi' hnone hp
        step with hfi as ⟨r, hr⟩
        step as ⟨i', hi''⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi'']; exact hr
      · exact absurd hnone hx
    · simp only [spec_ok]
      rcases h with ⟨hx, -⟩ | h
      · simp [hx] at ha
      · exact .inr h
    · simp only [spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [← this]; exact h
  · exact ⟨by simp, hc⟩

/-! ## The premises that intake needs -/

theorem firstOf_none {a b c : Prop} (h : firstOf a b c = none) : a ∧ c := by
  unfold firstOf at h
  split_ifs at h with ha hb hc
  exact ⟨ha, hc⟩

/-- What intake needs of an accepted program. -/
structure Premises (p : Program) : Prop where
  root : p.root.val < p.definitions.val.length
  listed : ∀ e ∈ p.applications.val, ∃ node application, p.terms.val[e.val]? = some node ∧
    node.term = .Apply application ∧ application.definition.val < p.definitions.val.length
  nested : ∀ definition ∈ p.definitions.val, ∀ e ∈ definition.applications.val,
    ∃ node application, p.terms.val[e.val]? = some node ∧
      node.term = .Apply application ∧ application.definition.val < p.definitions.val.length
  rows : ∀ definition ∈ p.definitions.val, ∀ parameter ∈ definition.parameters.val,
    ∀ d, rowDefinition parameter.declared = some d → d.val < p.definitions.val.length
  givable : ∀ definition ∈ p.definitions.val, ∀ parameter ∈ definition.parameters.val,
    Rowless parameter.declared → (∀ ds, parameter.declared.base ≠ .Instance ds) →
    Givable p parameter.declared

/-- A measure type that is well formed has a unit that a request value may be in. -/
theorem measure_unit {p : Program} {scope : Usize} {m : MeasureType} (h : MeasureIn p scope m) :
    ∃ u, UnitOfType p m u := by
  obtain ⟨hne, hu, ho⟩ := h
  have hfamily : ∀ u ∈ m.units.val, m.family.val < p.families.val.length := by
    intro u hm
    refine lt_of_not_ge fun hl => hu u hm ?_
    simp [unitOf, List.getElem?_eq_none hl]
  by_cases hby : IsBy m.owned
  · obtain ⟨u, hm⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨u, hm, hfamily u hm, .inl hby⟩
  · unfold OwnedIn at ho
    split at ho
    · next path hp => exact absurd ⟨path, hp⟩ hby
    · obtain ⟨u, hm, hl⟩ := ho
      exact ⟨u, hm, hfamily u hm, .inr hl⟩

theorem valid_date : Calendar.ValidDate (.Day 0#i64 0#i64) := by
  constructor <;> simp [Calendar.wall, Calendar.days, Calendar.offset, Calendar.ValidOffset]

theorem valid_time : Calendar.ValidTime ⟨0#i64, 0#i64⟩ := by
  constructor <;> simp [Calendar.ValidOffset]

/-- A type of items that is well formed, and not of indices, has an item of its shape. -/
theorem item_exists {p : Program} {scope : Usize} {T : Ty} (hw : WellFormedType p scope T)
    (hx : ∀ i, T.base ≠ .Index i) (hr : Rowless T) (hi : ∀ ds, T.base ≠ .Instance ds) :
    ∃ i, ItemShape p i T.base := by
  obtain ⟨r, -, hr', -⟩ := spec_imp_exists one_rational_spec
  have hexact := (exact_iff r).mpr hr'
  unfold WellFormedType at hw
  cases hb : T.base with
  | Boolean => exact ⟨.Boolean true, .boolean rfl⟩
  | Number => exact ⟨.Number r, .number rfl hexact⟩
  | Ratio => exact ⟨.Ratio r, .ratio rfl hexact⟩
  | Instance ds => exact absurd hb (hi ds)
  | Row d => exact absurd hb (hr d)
  | Measure m =>
    simp only [hb] at hw
    obtain ⟨u, hu⟩ := measure_unit hw
    exact ⟨.Magnitude r u, .magnitude hexact hu⟩
  | Text => exact ⟨.Text (alloc.vec.Vec.new _), .text rfl (by simp [IsText])⟩
  | Date => exact ⟨.Date ⟨_, false⟩, .date rfl valid_date⟩
  | Time => exact ⟨.Time ⟨_, false⟩, .time rfl valid_time⟩
  | Range x =>
    have hend : ∃ e, EndShape p e x := by
      cases x with
      | Number => exact ⟨.Number r, .number hexact⟩
      | Ratio => exact ⟨.Ratio r, .ratio hexact⟩
      | Date => exact ⟨.Date ⟨_, false⟩, .date valid_date⟩
      | Time => exact ⟨.Time ⟨_, false⟩, .time valid_time⟩
      | Measure m =>
        simp only [hb] at hw
        obtain ⟨u, hu⟩ := measure_unit hw
        exact ⟨.Magnitude r u, .magnitude hexact hu⟩
    obtain ⟨e, he⟩ := hend
    exact ⟨.Range e e, .range he he⟩
  | Index i => exact absurd hb (hx i)

/-- A request can give values of a type of items that is well formed, and not of indices. -/
theorem givable_items {p : Program} {scope : Usize} {T : Ty} (hw : WellFormedType p scope T)
    (hx : ∀ i, T.base ≠ .Index i) (hr : Rowless T) (hi : ∀ ds, T.base ≠ .Instance ds) :
    Givable p T := by
  by_cases hl : T.list = none
  · obtain ⟨i, hs⟩ := item_exists hw hx hr hi
    exact ⟨.Item i, .item hl hs⟩
  · exact ⟨.List (alloc.vec.Vec.new _), .list hl hr hi (by simp) (by simp)⟩

theorem applications_premise {p : Program} (h : Specification.Premises p)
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
  obtain ⟨scope', -, -, hm⟩ := (firstOf_none hs).1
  rw [ht] at hm
  obtain ⟨-, -, callee, hc, -⟩ := hm
  exact (List.getElem?_eq_some_iff.mp hc).1

theorem premises_of {p : Program} (h : Specification.Premises p) : Premises p := by
  have hr : RootScoped p := (firstOf_none (h .Program)).1
  have hd : ∀ definition ∈ p.definitions.val, ∃ d : Usize,
      DefinitionScoped p d definition ∧ DefinitionTyped p definition := by
    intro definition hd
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
    obtain ⟨u, hu⟩ := exists_index p.definitions (List.getElem?_eq_some_iff.mp hi).1
    have hs := h (.Definition u)
    simp only [failing, hu, hi] at hs
    exact ⟨u, firstOf_none hs⟩
  refine ⟨hr.2.2.2.1, applications_premise h hr.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro definition hm
    obtain ⟨d, hds, -⟩ := hd definition hm
    obtain ⟨-, -, -, -, -, -, -, -, hl⟩ := hds
    exact applications_premise h hl
  · intro definition hm parameter hx d' hd'
    obtain ⟨d, -, hdt⟩ := hd definition hm
    obtain ⟨callee, hc, -⟩ := (hdt.1 parameter hx).2.2.2.1 d' hd'
    exact (List.getElem?_eq_some_iff.mp hc).1
  · intro definition hm parameter hx hrow hi
    obtain ⟨d, -, hdt⟩ := hd definition hm
    obtain ⟨⟨hw, hne⟩, -⟩ := hdt.1 parameter hx
    exact givable_items hw hne hrow hi

/-! ## Parts -/

/-- An owner of the program. -/
def Valid (p : Program) (owner : evaluation.intake.Owner) : Prop :=
  (∀ d, owner.definition = some d → d.val < p.definitions.val.length) ∧
  ∀ e, owner.application = some e → e.val < p.terms.val.length

theorem is_given_unit_spec (p : Program) (m : MeasureType) (u : Usize) :
    evaluation.intake.is_given_unit p m u ⦃ b => b = true ↔ UnitOfType p m u ⦄ := by
  unfold evaluation.intake.is_given_unit UnitOfType
  dsimp only
  refine spec_mono (and_spec (is_among_spec _ u) (Q := m.family.val < p.families.val.length ∧
    (IsBy m.owned ∨ IsLiteralUnit p m.family u)) fun _ => ?_) fun r hr => ?_
  · have hlt : m.family < alloc.vec.Vec.len p.families ↔ m.family.val < p.families.val.length := by
      constructor <;> intro h <;> scalar_tac
    split_ifs with h
    · have h' := hlt.mp h
      step with is_by_spec m.owned as ⟨b, hb⟩
      split_ifs with hby
      · simp only [spec_ok, true_iff]
        exact ⟨h', .inl (hb.mp hby)⟩
      · step as ⟨family, hf⟩
        refine spec_mono (is_literal_unit_spec family u) fun r hr => ?_
        have hn : ¬ IsBy m.owned := fun hm => hby (hb.mpr hm)
        rw [hr, hf]
        simp [IsLiteralUnit, unitOf, h', hn]
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact fun hx => h (hlt.mpr hx.1)
  · rw [hr, deref_val]

theorem magnitude_has_shape_spec (p : Program) (u : Usize) (o : Option MeasureType) :
    evaluation.intake.magnitude_has_shape p u o
      ⦃ b => b = true ↔ ∃ m, o = some m ∧ UnitOfType p m u ⦄ := by
  unfold evaluation.intake.magnitude_has_shape
  cases o with
  | none => simp
  | some m => simpa using is_given_unit_spec p m u

theorem end_has_shape_spec (p : Program) (g : GivenEnd) (x : EndType) :
    evaluation.intake.end_has_shape p g x ⦃ b => b = true ↔ EndShape p g x ⦄ := by
  unfold evaluation.intake.end_has_shape
  cases g with
  | Number q =>
    refine spec_mono (and_spec (is_end_kind_spec x _) fun _ => is_exact_spec q) fun r hr => ?_
    rw [hr]
    constructor
    · rintro ⟨hk, he⟩
      cases x <;> simp [endBase, baseKind] at hk
      exact .number he
    · intro h
      cases h with
      | number he => exact ⟨rfl, he⟩
  | Ratio q =>
    refine spec_mono (and_spec (is_end_kind_spec x _) fun _ => is_exact_spec q) fun r hr => ?_
    rw [hr]
    constructor
    · rintro ⟨hk, he⟩
      cases x <;> simp [endBase, baseKind] at hk
      exact .ratio he
    · intro h
      cases h with
      | ratio he => exact ⟨rfl, he⟩
  | Date d =>
    refine spec_mono (and_spec (is_end_kind_spec x _) fun _ =>
      Calendar.is_valid_date_spec d.date) fun r hr => ?_
    rw [hr]
    constructor
    · rintro ⟨hk, he⟩
      cases x <;> simp [endBase, baseKind] at hk
      exact .date he
    · intro h
      cases h with
      | date he => exact ⟨rfl, he⟩
  | Time t =>
    refine spec_mono (and_spec (is_end_kind_spec x _) fun _ =>
      Calendar.is_valid_time_spec t.time) fun r hr => ?_
    rw [hr]
    constructor
    · rintro ⟨hk, he⟩
      cases x <;> simp [endBase, baseKind] at hk
      exact .time he
    · intro h
      cases h with
      | time he => exact ⟨rfl, he⟩
  | Magnitude q u =>
    refine spec_mono (and_spec (is_exact_spec q)
      (Q := ∃ m, x = .Measure m ∧ UnitOfType p m u) fun _ => ?_) fun r hr => ?_
    · step with end_measure_spec x as ⟨o, ho⟩
      refine spec_mono (magnitude_has_shape_spec p u o) fun r hr => ?_
      simp only [hr, ho]
    · rw [hr]
      constructor
      · rintro ⟨he, m, rfl, hu⟩
        exact .magnitude he hu
      · intro h
        cases h with
        | magnitude he hu => exact ⟨he, _, rfl, hu⟩

theorem range_has_shape_spec (p : Program) (a b : GivenEnd) (T : Base) :
    evaluation.intake.range_has_shape p a b T ⦃ r => r = true ↔ ItemShape p (.Range a b) T ⦄ := by
  unfold evaluation.intake.range_has_shape
  step with base_ends_spec T as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨⟩
    cases (ho _).mpr rfl
  | some x =>
    obtain rfl := (ho x).mp rfl
    refine spec_mono (and_spec (end_has_shape_spec p a x) fun _ => end_has_shape_spec p b x)
      fun r hr => ?_
    rw [hr]
    exact ⟨fun h => .range h.1 h.2, fun | .range h1 h2 => ⟨h1, h2⟩⟩

theorem base_has_shape_spec (p : Program) (g : GivenItem) (T : Base) :
    evaluation.intake.base_has_shape p g T ⦃ b => b = true ↔ ItemShape p g T ⦄ := by
  unfold evaluation.intake.base_has_shape
  cases g with
  | Boolean b =>
    refine spec_mono (is_kind_spec T _) fun r hr => ?_
    rw [hr]
    exact ⟨.boolean, fun | .boolean h => h⟩
  | Number q =>
    refine spec_mono (and_spec (is_kind_spec T _) fun _ => is_exact_spec q) fun r hr => ?_
    rw [hr]
    exact ⟨fun h => .number h.1 h.2, fun | .number h1 h2 => ⟨h1, h2⟩⟩
  | Ratio q =>
    refine spec_mono (and_spec (is_kind_spec T _) fun _ => is_exact_spec q) fun r hr => ?_
    rw [hr]
    exact ⟨fun h => .ratio h.1 h.2, fun | .ratio h1 h2 => ⟨h1, h2⟩⟩
  | Text t =>
    have h := is_text_spec (alloc.vec.Vec.deref t)
    rw [deref_val] at h
    refine spec_mono (and_spec (is_kind_spec T _) fun _ => h) fun r hr => ?_
    rw [hr]
    exact ⟨fun h => .text h.1 h.2, fun | .text h1 h2 => ⟨h1, h2⟩⟩
  | Date d =>
    refine spec_mono (and_spec (is_kind_spec T _) fun _ =>
      Calendar.is_valid_date_spec d.date) fun r hr => ?_
    rw [hr]
    exact ⟨fun h => .date h.1 h.2, fun | .date h1 h2 => ⟨h1, h2⟩⟩
  | Time t =>
    refine spec_mono (and_spec (is_kind_spec T _) fun _ =>
      Calendar.is_valid_time_spec t.time) fun r hr => ?_
    rw [hr]
    exact ⟨fun h => .time h.1 h.2, fun | .time h1 h2 => ⟨h1, h2⟩⟩
  | Magnitude q u =>
    refine spec_mono (and_spec (is_exact_spec q)
      (Q := ∃ m, T = .Measure m ∧ UnitOfType p m u) fun _ => ?_) fun r hr => ?_
    · step with own_measure_spec T as ⟨o, ho⟩
      refine spec_mono (magnitude_has_shape_spec p u o) fun r hr => ?_
      simp only [hr, ho]
    · rw [hr]
      constructor
      · rintro ⟨he, m, rfl, hu⟩
        exact .magnitude he hu
      · intro h
        cases h with
        | magnitude he hu => exact ⟨he, _, rfl, hu⟩
  | Range a b => exact range_has_shape_spec p a b T

theorem item_has_shape_spec (p : Program) (g : GivenItem) (ty : Ty) :
    evaluation.intake.item_has_shape p g ty ⦃ b => b = true ↔ ty.list = none ∧ ItemShape p g ty.base ⦄ := by
  unfold evaluation.intake.item_has_shape
  simp only [isNone_iff]
  exact guard_spec fun _ => base_has_shape_spec p g ty.base

theorem elements_have_shape_spec (p : Program) (values : Slice GivenItem) (ty : Ty) :
    evaluation.intake.elements_have_shape p values ty
      ⦃ b => b = true ↔ ∀ i ∈ values.val, ItemShape p i ty.base ⦄ := by
  unfold evaluation.intake.elements_have_shape
  refine all_elements_spec values (evaluation.intake.element_has_shape p values ty) (fun i hi => ?_)
  unfold evaluation.intake.element_has_shape
  step as ⟨g, hg⟩
  rw [← hg]
  exact base_has_shape_spec p g ty.base

@[step]
theorem has_shape_spec (p : Program) (g : Given) (ty : Ty) :
    evaluation.intake.has_shape p g ty ⦃ b => b = true ↔ Shape p g ty ⦄ := by
  unfold evaluation.intake.has_shape
  cases g with
  | Item i =>
    refine spec_mono (item_has_shape_spec p i ty) fun r hr => ?_
    rw [hr]
    exact ⟨fun h => .item h.1 h.2, fun | .item h1 h2 => ⟨h1, h2⟩⟩
  | List is =>
    have hrest : ty.list ≠ none ∧ Rowless ty ∧ (∀ ds, ty.base ≠ .Instance ds) →
        (do
          let i1 ← ir.types.length ty
          if alloc.vec.Vec.len is ≤ i1 then
            evaluation.intake.elements_have_shape p (alloc.vec.Vec.deref is) ty
          else ok false) ⦃ b => b = true ↔ is.val.length ≤ lengthOf ty ∧
            ∀ i ∈ is.val, ItemShape p i ty.base ⦄ := by
      intro _
      step with length_spec ty as ⟨n, hn⟩
      have hle : alloc.vec.Vec.len is ≤ n ↔ is.val.length ≤ lengthOf ty := by
        rw [← hn]
        constructor <;> intro h <;> scalar_tac
      refine spec_mono (guard_spec fun _ => elements_have_shape_spec p _ ty) fun r hr => ?_
      rw [hr, hle, deref_val]
    refine spec_mono (and_spec (has_item_elements_spec ty) hrest) fun r hr => ?_
    rw [hr]
    exact ⟨fun h => .list h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2,
      fun | .list h1 h2 h3 h4 h5 => ⟨⟨h1, h2, h3⟩, h4, h5⟩⟩
  | Rows ns =>
    simp only
    step with row_definition_spec ty as ⟨o, ho⟩
    subst ho
    cases hd : rowDefinition ty with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, spec_ok, false_iff]
      intro hs
      cases hs with
      | rows h _ => exact h hd
    | some d =>
      simp only [Option.isSome_some, ite_true]
      step with length_spec ty as ⟨n, hn⟩
      have hle : alloc.vec.Vec.len ns ≤ n ↔ ns.val.length ≤ lengthOf ty := by
        rw [← hn]
        constructor <;> intro h <;> scalar_tac
      rw [decide_eq_true_iff, hle]
      exact ⟨fun h => .rows (by simp [hd]) h, fun | .rows _ h => h⟩
  | Invalid n =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro hs
    cases hs

theorem is_bound_spec {p : Program} {owner : evaluation.intake.Owner} (hv : Valid p owner) (x : Usize) :
    evaluation.intake.is_bound p owner.application x ⦃ b => b = true ↔ Binds p owner x ⦄ := by
  unfold evaluation.intake.is_bound Binds
  cases ha : owner.application with
  | none => simp
  | some e =>
    have he := hv.2 e ha
    simp only
    step as ⟨node, hn⟩
    have hn' : p.terms.val[e.val]? = some node := by
      rw [hn]; exact List.getElem?_eq_getElem he
    unfold evaluation.intake.bound_in
    cases ht : node.term with
    | Apply application =>
      simp only
      step as ⟨r, hr⟩
      rw [hr, deref_val]
      simp only [Option.some.injEq, exists_and_left, exists_eq_left', hn', ht, Term.Apply.injEq]
      cases argumentOf application.arguments.val x <;> simp
    | _ => simp [hn', ht]

/-- 7.2: a request can give values of the type of a parameter. -/
theorem can_give_spec {p : Program} (hpre : Premises p) {definition : Definition}
    (hd : definition ∈ p.definitions.val) {parameter : Parameter}
    (hx : parameter ∈ definition.parameters.val) :
    evaluation.intake.can_give parameter.declared ⦃ b => b = true ↔ Givable p parameter.declared ⦄ := by
  unfold evaluation.intake.can_give
  refine spec_mono (or_spec (has_item_base_spec parameter.declared)
    (Q := rowDefinition parameter.declared ≠ none) fun _ => ?_) fun b hb => ?_
  · step with row_definition_spec as ⟨o, ho⟩
    rw [ho]
    exact Option.isSome_iff_ne_none
  · rw [hb]
    constructor
    · rintro (⟨hr, hi⟩ | hr)
      · exact hpre.givable definition hd parameter hx hr hi
      · exact ⟨.Rows (alloc.vec.Vec.new _), .rows hr (by simp)⟩
    · rintro ⟨g, hs⟩
      cases hs with
      | item hl hs =>
        refine .inl ⟨fun d hb => ?_, fun ds hb => ?_⟩
        all_goals rw [hb] at hs; cases hs <;> rename_i h <;> simp [baseKind] at h
      | list _ hr hi => exact .inl ⟨hr, hi⟩
      | rows hr => exact .inr hr

theorem key_fits_spec {p : Program} (hpre : Premises p) {definition : Definition}
    (hd : definition ∈ p.definitions.val) {parameter : Parameter}
    (hx : parameter ∈ definition.parameters.val) (value : Option Given) (bound : Bool) :
    evaluation.intake.key_fits value parameter bound
      ⦃ b => b = true ↔ ∀ g, value = some g → bound = false ∧ Givable p parameter.declared ⦄ := by
  unfold evaluation.intake.key_fits
  cases value with
  | none => simp
  | some g =>
    cases bound with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine spec_mono (can_give_spec hpre hd hx) fun b hb => ?_
      simp [hb]

theorem check_keys_spec {p : Program} (hpre : Premises p) {owner : evaluation.intake.Owner}
    (hv : Valid p owner) (definition : Definition) (hd : definition ∈ p.definitions.val) (part : Part)
    (n : Usize) (hl : part.values.val.length = definition.parameters.val.length) :
    evaluation.intake.check_keys p definition part owner n ⦃ r => r = none ↔
      ∀ (x : Usize) (parameter : Parameter) (g : Given),
        definition.parameters.val[x.val]? = some parameter →
        part.values.val[x.val]? = some (some g) →
        ¬ Binds p owner x ∧ Givable p parameter.declared ⦄ := by
  unfold evaluation.intake.check_keys evaluation.intake.check_keys_loop
  refine spec_mono (fault_loop_spec (alloc.vec.Vec.len definition.parameters)
    (evaluation.intake.check_key p definition part owner n)
    (P := fun i => ∀ (x : Usize) (parameter : Parameter) (g : Given), x.val = i →
        definition.parameters.val[x.val]? = some parameter →
        part.values.val[x.val]? = some (some g) →
        ¬ Binds p owner x ∧ Givable p parameter.declared) ?_
    (evaluation.intake.check_keys_loop.body p definition part owner n) fun _ _ => rfl) fun r hr => ?_
  · intro x hx
    have hx' : x.val < definition.parameters.val.length := by scalar_tac
    unfold evaluation.intake.check_key
    step as ⟨value, hvalue⟩
    step as ⟨parameter, hparameter⟩
    step with is_bound_spec hv x as ⟨b, hb⟩
    have hpm : parameter ∈ definition.parameters.val := hparameter ▸ List.getElem_mem hx'
    step with key_fits_spec hpre hd hpm as ⟨r, hr⟩
    have h1 : definition.parameters.val[x.val]? = some parameter := by
      rw [hparameter]; exact List.getElem?_eq_getElem hx'
    have h2 : part.values.val[x.val]? = some value := by
      rw [hvalue]; exact List.getElem?_eq_getElem (by omega)
    have hb' : b = false ↔ ¬ Binds p owner x := by rw [← hb]; simp
    have key : r = true ↔ ∀ (y : Usize) (parameter : Parameter) (g : Given), y.val = x.val →
        definition.parameters.val[y.val]? = some parameter →
        part.values.val[y.val]? = some (some g) →
        ¬ Binds p owner y ∧ Givable p parameter.declared := by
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

theorem check_part_spec {p : Program} (hpre : Premises p) {owner : evaluation.intake.Owner} (hv : Valid p owner) (part : Part)
    (n : Usize) : evaluation.intake.check_part p part owner n ⦃ r => r = none ↔ PartFits p owner part ⦄ := by
  unfold evaluation.intake.check_part PartFits ownApplications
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
    unfold evaluation.intake.check_sized
    have h1 : (alloc.vec.Vec.len part.values = alloc.vec.Vec.len definition.parameters) ↔
        part.values.val.length = definition.parameters.val.length := by
      constructor <;> intro h <;> scalar_tac
    have h2 : (alloc.vec.Vec.len part.children = alloc.vec.Vec.len definition.applications) ↔
        part.children.val.length = definition.applications.val.length := by
      constructor <;> intro h <;> scalar_tac
    simp only [h1, h2]
    split_ifs with ha hb
    · refine spec_mono (check_keys_spec hpre hv definition (List.mem_of_getElem? hdef') part n ha) fun r hr => ?_
      rw [hr]
      exact ⟨fun h => ⟨hb, ha, h⟩, fun h => h.2.2⟩
    · simp [hb]
    · simp [ha]

/-! ## References -/

variable {p : Program} {limits : planning.Limits} {request : Request}

/-- The first reference comes after the second: in the order of the parts, and of one part first
its children, then its rows. -/
def Before : Ref → Ref → Prop
  | .child n k, .child m j => m < n ∨ (m = n ∧ j < k)
  | .child n _, .row m _ _ => m < n
  | .row n _ _, .child m _ => m ≤ n
  | .row n x j, .row m y i => m < n ∨ (m = n ∧ (y < x ∨ (y = x ∧ i < j)))

theorem before_self (r : Ref) : ¬ Before r r := by
  cases r <;> simp [Before]

theorem before_part {s r : Ref} (h : r.part < s.part) : Before s r := by
  cases s <;> cases r <;> simp only [Before, Ref.part] at * <;> omega

theorem before_child {n k : Nat} {r : Ref} :
    Before (.child n (k + 1)) r ↔ Before (.child n k) r ∨ r = .child n k := by
  cases r <;> simp only [Before, Ref.child.injEq, reduceCtorEq, or_false] ; omega

theorem before_row {n x j : Nat} {r : Ref} :
    Before (.row n x (j + 1)) r ↔ Before (.row n x j) r ∨ r = .row n x j := by
  cases r <;> simp only [Before, Ref.row.injEq, reduceCtorEq, or_false] ; omega

theorem childOf_eq {n k : Nat} {part : Part} (hp : request.parts.val[n]? = some part) :
    childOf request n k = (part.children.val[k]?).bind id := by
  simp only [childOf, hp, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem rowsIn_eq {n x : Nat} {part : Part} {o : Option Given}
    (hp : request.parts.val[n]? = some part) (ho : part.values.val[x]? = some o) :
    rowsIn request n x = match o with
      | some (.Rows rows) => rows.val
      | _ => [] := by
  simp only [rowsIn, hp, ho]
  rcases o with - | (_ | _ | _) <;> rfl

theorem ref_part {r : Ref} {c : Usize} (h : refOf request r = some c) :
    r.part < request.parts.val.length := by
  cases hp : request.parts.val[r.part]? with
  | some part => exact (List.getElem?_eq_some_iff.mp hp).1
  | none => cases r <;> simp [refOf, childOf, rowsIn, Ref.part] at h hp <;> simp [hp] at h

theorem ref_child {n k : Nat} {c : Usize} {part : Part}
    (hp : request.parts.val[n]? = some part) (h : refOf request (.child n k) = some c) :
    k < part.children.val.length := by
  rw [refOf, childOf_eq hp] at h
  cases hj : part.children.val[k]? with
  | none => simp [hj] at h
  | some x => exact (List.getElem?_eq_some_iff.mp hj).1

theorem ref_row {n x j : Nat} {c : Usize} {part : Part}
    (hp : request.parts.val[n]? = some part) (h : refOf request (.row n x j) = some c) :
    x < part.values.val.length := by
  simp only [refOf, rowsIn, hp] at h
  cases hj : part.values.val[x]? with
  | none => simp [hj] at h
  | some o => exact (List.getElem?_eq_some_iff.mp hj).1

theorem ownerFits_unique {owner a b : evaluation.intake.Owner} {r : Ref} (ha : OwnerFits p owner r a)
    (hb : OwnerFits p owner r b) : a = b := by
  cases r with
  | child n k =>
    obtain ⟨e, d, he, hd, rfl⟩ := ha
    obtain ⟨e', d', he', hd', rfl⟩ := hb
    rw [he] at he'
    obtain rfl := Option.some.inj he'
    rw [hd] at hd'
    obtain rfl := Option.some.inj hd'
    rfl
  | row n x j =>
    obtain ⟨d, definition, parameter, r, hd, hdef, hx, hr, rfl⟩ := ha
    obtain ⟨d', definition', parameter', r', hd', hdef', hx', hr', rfl⟩ := hb
    rw [hd] at hd'
    obtain rfl := Option.some.inj hd'
    rw [hdef] at hdef'
    obtain rfl := Option.some.inj hdef'
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    rfl

/-! ## The number of rows -/

/-- The part is a row. -/
def isRow (o : Option evaluation.intake.Owner) : Bool := o.any fun o => decide (o.application = none)

theorem countP_le {α β : Type} {f : α → Bool} {g : β → Bool} : ∀ (l : List α) (l' : List β),
    l.length = l'.length →
    (∀ (i : Nat) a, l[i]? = some a → f a = true → ∃ b, l'[i]? = some b ∧ g b = true) →
    l.countP f ≤ l'.countP g := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro l' hl h
    cases l' with
    | nil => simp at hl
    | cons b l' =>
      have hrest := ih l' (by simpa using hl) fun i x hx hfx => by
        simpa using h (i + 1) x (by simpa using hx) hfx
      have hfirst := h 0 a (by simp)
      simp only [List.getElem?_cons_zero, Option.some.injEq, exists_eq_left'] at hfirst
      rw [List.countP_cons, List.countP_cons]
      split_ifs with h1 h2
      · omega
      · exact absurd (hfirst h1) h2
      · omega
      · omega

/-- A part that has no owner gets one. -/
theorem countP_set_owner {owners : List (Option evaluation.intake.Owner)} {c : Nat} {o : evaluation.intake.Owner}
    (h2 : 2 ≤ c) (hc : owners[c]? = some none) :
    ((owners.set c (some o)).drop 2).countP isRow =
      (owners.drop 2).countP isRow + if o.application = none then 1 else 0 := by
  obtain ⟨hl, hg⟩ := List.getElem?_eq_some_iff.mp hc
  rw [List.drop_set, ite_eq_right (by omega), List.countP_set (by rw [List.length_drop]; omega)]
  have : (owners.drop 2)[c - 2]'(by rw [List.length_drop]; omega) = none := by
    rw [List.getElem_drop, ← hg]
    congr 1
    omega
  rw [this]
  simp [isRow]

/-! ## The elements of lists -/

/-- The elements of the lists of a part. -/
def partElements (part : Part) : Nat := (part.values.val.map elementCount).sum

/-- The elements of the lists of the parts, and of the parameters, before a reference. -/
def elementsBefore (request : Request) : Ref → Nat
  | .child n _ => ((request.parts.val.take n).map partElements).sum
  | .row n x _ => ((request.parts.val.take n).map partElements).sum +
      (match request.parts.val[n]? with
        | some part => ((part.values.val.take x).map elementCount).sum
        | none => 0)

theorem elementsIn_eq (request : Request) :
    elementsIn request = (request.parts.val.map partElements).sum := rfl

theorem sum_take_le (l : List Nat) (n : Nat) : (l.take n).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop n l, List.sum_append]
  omega

theorem elementsBefore_le (request : Request) (s : Ref) :
    elementsBefore request s ≤ elementsIn request := by
  rw [elementsIn_eq]
  cases s with
  | child n k =>
    simp only [elementsBefore, List.map_take]
    exact sum_take_le _ _
  | row n x j =>
    simp only [elementsBefore]
    cases hp : request.parts.val[n]? with
    | none => simp only [List.map_take, Nat.add_zero]; exact sum_take_le _ _
    | some part =>
      obtain ⟨hn, hpe⟩ := List.getElem?_eq_some_iff.mp hp
      have h1 : ((part.values.val.take x).map elementCount).sum ≤ partElements part := by
        rw [List.map_take]
        exact sum_take_le _ _
      have h2 : ((request.parts.val.take (n + 1)).map partElements).sum ≤
          (request.parts.val.map partElements).sum := by
        rw [List.map_take]
        exact sum_take_le _ _
      rw [List.take_succ_eq_append_getElem hn, List.map_append, List.sum_append, hpe] at h2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h2
      simp only
      omega

theorem elementsBefore_first {request : Request} {n k j : Nat} :
    elementsBefore request (.row n 0 j) = elementsBefore request (.child n k) := by
  simp only [elementsBefore]
  cases request.parts.val[n]? <;> simp

theorem elementsBefore_next {request : Request} {n x i j : Nat} {part : Part}
    (hp : request.parts.val[n]? = some part) {o : Option Given}
    (ho : part.values.val[x]? = some o) : elementsBefore request (.row n (x + 1) i) =
      elementsBefore request (.row n x j) + elementCount o := by
  obtain ⟨hx, hoe⟩ := List.getElem?_eq_some_iff.mp ho
  simp only [elementsBefore, hp, List.take_succ_eq_append_getElem hx, hoe, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_assoc]

theorem elementsBefore_part {request : Request} {n x j k : Nat} {part : Part}
    (hp : request.parts.val[n]? = some part) (hx : part.values.val.length ≤ x) :
    elementsBefore request (.child (n + 1) k) = elementsBefore request (.row n x j) := by
  obtain ⟨hn, hpe⟩ := List.getElem?_eq_some_iff.mp hp
  simp only [elementsBefore, hp, List.take_succ_eq_append_getElem hn, hpe, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.take_of_length_le hx, partElements, Nat.add_zero]

/-! ## Progress -/

/-- The owners that make a request well formed. -/
structure Witness (p : Program) (limits : planning.Limits) (request : Request)
    (owners : List evaluation.intake.Owner) : Prop where
  length : owners.length = request.parts.val.length
  first : owners[0]? = some ⟨none, none⟩
  second : owners[1]? = some ⟨some p.root, none⟩
  fits : ∀ (n : Nat) part owner, request.parts.val[n]? = some part → owners[n]? = some owner →
    PartFits p owner part
  refs : ∀ (r : Ref) (c : Usize) owner, refOf request r = some c →
    owners[r.part]? = some owner → r.part < c.val ∧ 2 ≤ c.val ∧
      ∃ other, owners[c.val]? = some other ∧ OwnerFits p owner r other
  unique : ∀ r r' c, refOf request r = some c → refOf request r' = some c → r = r'
  owned : ∀ c : Usize, 2 ≤ c.val → c.val < request.parts.val.length →
    ∃ r, refOf request r = some c
  rows : ((owners.drop 2).filter (·.application = none)).length + elementsIn request ≤
    limits.rows.val

/-- The parts of a request are well formed. -/
def PartsFit (p : Program) (limits : planning.Limits) (request : Request) : Prop :=
  ∃ owners, Witness p limits request owners

theorem wellFormed_iff {owners : List evaluation.intake.Owner} :
    WellFormed p limits request owners ↔
      Calendar.ValidDate request.instant ∧ Witness p limits request owners := by
  constructor
  · rintro ⟨h, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨h, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- What holds when the parts and the references before a reference are checked. -/
structure Progress (p : Program) (limits : planning.Limits) (request : Request) (s : Ref)
    (owners : List (Option evaluation.intake.Owner)) (rows : Nat) : Prop where
  length : owners.length = request.parts.val.length
  first : owners[0]? = some (some ⟨none, none⟩)
  second : owners[1]? = some (some ⟨some p.root, none⟩)
  valid : ∀ (c : Nat) o, owners[c]? = some (some o) → Valid p o
  fits : ∀ m, m < s.part → ∃ part o, request.parts.val[m]? = some part ∧
    owners[m]? = some (some o) ∧ PartFits p o part
  refs : ∀ (r : Ref) (c : Usize), Before s r → refOf request r = some c →
    r.part < c.val ∧ 2 ≤ c.val ∧ ∃ o other, owners[r.part]? = some (some o) ∧
      owners[c.val]? = some (some other) ∧ OwnerFits p o r other
  unique : ∀ r r' c, Before s r → Before s r' → refOf request r = some c →
    refOf request r' = some c → r = r'
  owned : ∀ (c : Nat) o, 2 ≤ c → owners[c]? = some (some o) →
    ∃ r u, u.val = c ∧ Before s r ∧ refOf request r = some u
  agrees : ∀ ws, Witness p limits request ws → ∀ (c : Nat) o, owners[c]? = some (some o) →
    ws[c]? = some o
  rows : rows = (owners.drop 2).countP isRow + elementsBefore request s

/-- The same references are before another reference. -/
theorem Progress.move {s t : Ref} {owners : List (Option evaluation.intake.Owner)} {rows : Nat}
    (h : Progress p limits request s owners rows) (hp : t.part = s.part)
    (he : elementsBefore request t = elementsBefore request s)
    (hb : ∀ r c, refOf request r = some c → (Before t r ↔ Before s r)) :
    Progress p limits request t owners rows := by
  refine ⟨h.length, h.first, h.second, h.valid, hp ▸ h.fits, ?_, ?_, ?_, h.agrees, he ▸ h.rows⟩
  · intro r c hr hc
    exact h.refs r c ((hb r c hc).mp hr) hc
  · intro r r' c hr hr' hc hc'
    exact h.unique r r' c ((hb r c hc).mp hr) ((hb r' c hc').mp hr') hc hc'
  · intro c o h2 hc
    obtain ⟨r, u, hu, hr, hj⟩ := h.owned c o h2 hc
    exact ⟨r, u, hu, (hb r u hj).mpr hr, hj⟩

/-- All parts are checked: the request is well formed. -/
theorem progress_done {owners : List (Option evaluation.intake.Owner)} {rows : Nat}
    (h : Progress p limits request (.child request.parts.val.length 0) owners rows)
    (hrows : rows ≤ limits.rows.val) :
    ∃ ws, Witness p limits request ws ∧ owners = ws.map some := by
  have hall : ∀ r c, refOf request r = some c →
      Before (.child request.parts.val.length 0) r := fun r c hc => before_part (ref_part hc)
  have hget : ∀ m, m < request.parts.val.length → ∃ o, owners[m]? = some (some o) := by
    intro m hm
    obtain ⟨_, o, -, ho, -⟩ := h.fits m hm
    exact ⟨o, ho⟩
  let f : Option evaluation.intake.Owner → evaluation.intake.Owner := fun o => o.getD ⟨none, none⟩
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
  refine ⟨owners.map f, ⟨?_, hto _ _ h.first, hto _ _ h.second, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  rotate_right
  · refine List.ext_getElem? fun m => ?_
    by_cases hm : m < request.parts.val.length
    · obtain ⟨o, ho⟩ := hget m hm
      rw [ho, List.getElem?_map, hto m o ho]
      rfl
    · rw [List.getElem?_eq_none (by rw [h.length]; omega),
        List.getElem?_eq_none (by rw [List.length_map, List.length_map, h.length]; omega)]
  · rw [List.length_map, h.length]
  · intro n part owner hp ho
    obtain ⟨part', o, hp', ho', hfit⟩ := h.fits n (List.getElem?_eq_some_iff.mp hp).1
    rw [hp] at hp'
    rw [hof n owner ho] at ho'
    obtain rfl := Option.some.inj hp'
    obtain rfl := Option.some.inj (Option.some.inj ho')
    exact hfit
  · intro r c owner hc ho
    obtain ⟨h1, h2, o, other, ho', hcd, hfit⟩ := h.refs r c (hall _ _ hc) hc
    rw [hof _ owner ho] at ho'
    obtain rfl := Option.some.inj (Option.some.inj ho')
    exact ⟨h1, h2, other, hto _ _ hcd, hfit⟩
  · intro r r' c hc hc'
    exact h.unique r r' c (hall _ _ hc) (hall _ _ hc') hc hc'
  · intro c h2 hc
    obtain ⟨o, ho⟩ := hget c.val hc
    obtain ⟨r, u, hu, -, hr⟩ := h.owned c.val o h2 ho
    obtain rfl : u = c := by scalar_tac
    exact ⟨r, hr⟩
  · have hel : elementsBefore request (.child request.parts.val.length 0) = elementsIn request := by
      simp only [elementsBefore, List.take_length]
      rfl
    have hr := h.rows
    rw [hel] at hr
    rw [← List.countP_eq_length_filter]
    refine le_trans (Nat.add_le_add_right (countP_le (g := isRow) _ (owners.drop 2) (by simp) ?_) _)
      (hr ▸ hrows)
    intro i o hi ho
    rw [List.getElem?_drop] at hi ⊢
    exact ⟨some o, hof _ o hi, ho⟩

/-- There are not more rows than in a well formed request. -/
theorem rows_le {s : Ref} {owners : List (Option evaluation.intake.Owner)} {rows : Nat}
    (h : Progress p limits request s owners rows) (hw : PartsFit p limits request) :
    rows ≤ limits.rows.val := by
  obtain ⟨ws, hws⟩ := hw
  rw [h.rows]
  have hw := hws.rows
  rw [← List.countP_eq_length_filter] at hw
  refine le_trans (Nat.add_le_add (countP_le _ (ws.drop 2) (by simp [h.length, hws.length]) ?_)
    (elementsBefore_le request s)) hw
  intro i o hi ho
  rw [List.getElem?_drop] at hi ⊢
  cases o with
  | none => simp [isRow] at ho
  | some o => exact ⟨o, h.agrees ws hws _ o hi, ho⟩

/-- The next part fits and its references are checked. -/
theorem progress_next {n x : Nat} {part : Part} {owner : evaluation.intake.Owner}
    {owners : List (Option evaluation.intake.Owner)} {rows : Nat}
    (h : Progress p limits request (.row n x 0) owners rows)
    (hp : request.parts.val[n]? = some part) (hx : part.values.val.length ≤ x)
    (ho : owners[n]? = some (some owner)) (hf : PartFits p owner part) :
    Progress p limits request (.child (n + 1) 0) owners rows := by
  have hb : ∀ r c, refOf request r = some c →
      (Before (.child (n + 1) 0) r ↔ Before (.row n x 0) r) := by
    intro r c hc
    cases r with
    | child m j => simp only [Before]; omega
    | row m y i =>
      have hy : m = n → y < x := by
        rintro rfl
        exact lt_of_lt_of_le (ref_row hp hc) hx
      simp only [Before]
      omega
  refine ⟨h.length, h.first, h.second, h.valid, ?_, ?_, ?_, ?_, h.agrees,
    (elementsBefore_part hp hx).symm ▸ h.rows⟩
  · intro m hm
    rcases Nat.lt_or_ge m n with hl | hl
    · exact h.fits m hl
    · obtain rfl : m = n := by simp only [Ref.part] at hm; omega
      exact ⟨part, owner, hp, ho, hf⟩
  · intro r c hr hc
    exact h.refs r c ((hb r c hc).mp hr) hc
  · intro r r' c hr hr' hc hc'
    exact h.unique r r' c ((hb r c hc).mp hr) ((hb r' c hc').mp hr') hc hc'
  · intro c o h2 hc
    obtain ⟨r, u, hu, hr, hj⟩ := h.owned c o h2 hc
    exact ⟨r, u, hu, (hb r u hj).mpr hr, hj⟩

/-- A reference is checked: what it refers to has its owner. -/
theorem progress_own {s t : Ref} {c : Usize} {owner other : evaluation.intake.Owner}
    {owners : List (Option evaluation.intake.Owner)} {rows : Nat}
    (h : Progress p limits request s owners rows) (hc : refOf request s = some c)
    (ho : owners[s.part]? = some (some owner)) (hfit : OwnerFits p owner s other)
    (hv : Valid p other) (hn : s.part < c.val) (hno : owners[c.val]? = some none)
    (ht : t.part = s.part) (he : elementsBefore request t = elementsBefore request s)
    (hb : ∀ r, Before t r ↔ Before s r ∨ r = s) :
    Progress p limits request t (owners.set c.val (some other))
      (rows + if other.application = none then 1 else 0) := by
  have hcl : c.val < owners.length := (List.getElem?_eq_some_iff.mp hno).1
  have hc2 : 2 ≤ c.val := by
    rcases Nat.lt_or_ge c.val 2 with hl | hl
    · have : c.val = 0 ∨ c.val = 1 := by omega
      rcases this with h0 | h1
      · omega
      · rw [h1, h.second] at hno
        cases hno
    · exact hl
  have hkeep : ∀ (m : Nat) o, owners[m]? = some (some o) →
      (owners.set c.val (some other))[m]? = some (some o) := by
    intro m o hm
    have : c.val ≠ m := by
      rintro rfl
      rw [hno] at hm
      cases hm
    rw [List.getElem?_set_ne this, hm]
  have hnew : (owners.set c.val (some other))[c.val]? = some (some other) :=
    List.getElem?_set_self hcl
  have hback : ∀ (m : Nat) o, (owners.set c.val (some other))[m]? = some (some o) →
      (m = c.val ∧ o = other) ∨ owners[m]? = some (some o) := by
    intro m o hm
    by_cases hmc : c.val = m
    · subst hmc
      rw [hnew] at hm
      exact .inl ⟨rfl, (Option.some.inj (Option.some.inj hm)).symm⟩
    · rw [List.getElem?_set_ne hmc] at hm
      exact .inr hm
  have hfresh : ∀ r, Before s r → refOf request r ≠ some c := by
    intro r hr hj
    obtain ⟨-, -, o, other', -, hcd, -⟩ := h.refs r c hr hj
    rw [hno] at hcd
    cases hcd
  refine ⟨by simpa using h.length, hkeep _ _ h.first, hkeep _ _ h.second, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro m o hm
    rcases hback m o hm with ⟨-, rfl⟩ | hm
    · exact hv
    · exact h.valid m o hm
  · intro m hm
    obtain ⟨part, o, hp, hmo, hf⟩ := h.fits m (ht ▸ hm)
    exact ⟨part, o, hp, hkeep _ _ hmo, hf⟩
  · intro r c' hr hj
    rcases (hb r).mp hr with hr | rfl
    · obtain ⟨h1, h2, o, other', ho', hcd, hf⟩ := h.refs r c' hr hj
      exact ⟨h1, h2, o, other', hkeep _ _ ho', hkeep _ _ hcd, hf⟩
    · rw [hc] at hj
      obtain rfl := Option.some.inj hj
      exact ⟨hn, hc2, owner, other, hkeep _ _ ho, hnew, hfit⟩
  · intro r r' c' hr hr' hj hj'
    rcases (hb r).mp hr with hr | rfl <;> rcases (hb r').mp hr' with hr' | rfl
    · exact h.unique r r' c' hr hr' hj hj'
    · rw [hc] at hj'
      exact absurd (hj.trans hj'.symm) (hfresh r hr)
    · rw [hc] at hj
      exact absurd (hj'.trans hj.symm) (hfresh r' hr')
    · rfl
  · intro m o h2 hm
    rcases hback m o hm with ⟨rfl, -⟩ | hm
    · exact ⟨s, c, rfl, (hb s).mpr (.inr rfl), hc⟩
    · obtain ⟨r, u, hu, hr, hj⟩ := h.owned m o h2 hm
      exact ⟨r, u, hu, (hb r).mpr (.inl hr), hj⟩
  · intro ws hws m o hm
    rcases hback m o hm with ⟨rfl, rfl⟩ | hm
    · obtain ⟨-, -, other', hcd, hf⟩ := hws.refs s c owner hc (h.agrees ws hws _ owner ho)
      rw [hcd, ownerFits_unique hf hfit]
    · exact h.agrees ws hws m o hm
  · rw [h.rows, countP_set_owner hc2 hno, he]
    omega

/-- A reference to a part that cannot have its owner: the request is not well formed. -/
theorem own_fault {s : Ref} {c : Usize} {owner : evaluation.intake.Owner}
    {owners : List (Option evaluation.intake.Owner)} {rows : Nat}
    (h : Progress p limits request s owners rows) (hc : refOf request s = some c)
    (ho : owners[s.part]? = some (some owner))
    (hx : ¬ (s.part < c.val ∧ owners[c.val]? = some none)) :
    ¬ PartsFit p limits request := by
  rintro ⟨ws, hws⟩
  obtain ⟨h1, h2, other, hcd, -⟩ := hws.refs s c owner hc (h.agrees ws hws _ owner ho)
  have hl : c.val < owners.length := by
    rw [h.length, ← hws.length]
    exact (List.getElem?_eq_some_iff.mp hcd).1
  refine hx ⟨h1, ?_⟩
  cases hg : owners[c.val] with
  | none => rw [List.getElem?_eq_getElem hl, hg]
  | some o =>
    obtain ⟨r, u, hu, hr, hj⟩ := h.owned c.val o h2 (by rw [List.getElem?_eq_getElem hl, hg])
    obtain rfl : u = c := by scalar_tac
    obtain rfl := hws.unique r s u hj hc
    exact absurd hr (before_self r)

/-- A part without an owner: the request is not well formed. -/
theorem no_owner {n : Nat} {owners : List (Option evaluation.intake.Owner)} {rows : Nat}
    (h : Progress p limits request (.child n 0) owners rows)
    (hn : n < request.parts.val.length) (ho : owners[n]? = some none) :
    ¬ PartsFit p limits request := by
  rintro ⟨ws, hws⟩
  have h2 : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with hl | hl
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · rw [h.first] at ho; cases ho
      · rw [h.second] at ho; cases ho
    · exact hl
  obtain ⟨u, rfl⟩ := exists_index request.parts hn
  obtain ⟨r, hr⟩ := hws.owned u h2 hn
  have hml : r.part < ws.length := by
    rw [hws.length]
    exact ref_part hr
  obtain ⟨hlt, -⟩ := hws.refs r u ws[r.part] hr (List.getElem?_eq_getElem hml)
  obtain ⟨-, -, o, other, -, hcd, -⟩ := h.refs r u (before_part hlt) hr
  rw [ho] at hcd
  cases hcd

/-- A part that does not fit: the request is not well formed. -/
theorem not_fitting {s : Ref} {n : Nat} {part : Part} {owner : evaluation.intake.Owner}
    {owners : List (Option evaluation.intake.Owner)} {rows : Nat}
    (h : Progress p limits request s owners rows) (hp : request.parts.val[n]? = some part)
    (ho : owners[n]? = some (some owner)) (hf : ¬ PartFits p owner part) :
    ¬ PartsFit p limits request := by
  rintro ⟨ws, hws⟩
  exact hf (hws.fits n part owner hp (h.agrees ws hws n owner ho))

/-! ## The functions -/

theorem applications_of_spec {owner : evaluation.intake.Owner} (hv : Valid p owner) {k : Usize}
    (hk : k.val < (ownApplications p owner).length) :
    evaluation.intake.applications_of p owner k
      ⦃ e => (ownApplications p owner)[k.val]? = some e ⦄ := by
  unfold evaluation.intake.applications_of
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

theorem own_applications_premise (hpre : Premises p) {owner : evaluation.intake.Owner} :
    ∀ e ∈ ownApplications p owner, ∃ node application, p.terms.val[e.val]? = some node ∧
      node.term = .Apply application ∧
      application.definition.val < p.definitions.val.length := by
  unfold ownApplications
  split
  · exact hpre.listed
  · split
    · next h => exact hpre.nested _ (List.mem_of_getElem? h)
    · simp

theorem own_spec (checking : evaluation.intake.Checking) (n c : Usize) (owner : evaluation.intake.Owner) :
    evaluation.intake.own checking n c owner ⦃ r =>
      if n.val < c.val ∧ checking.owners.val[c.val]? = some none
      then r.fault = checking.fault ∧ r.rows = checking.rows ∧
        r.owners.val = checking.owners.val.set c.val (some owner)
      else r.fault ≠ none ⦄ := by
  unfold evaluation.intake.own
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
        rw [ite_eq_left ⟨h1.mp hn, ho'⟩]
        simp [hback]
      | some o => simp [ho']
    · rw [ite_eq_right hc]
      have hc' : checking.owners.val[c.val]? = none :=
        List.getElem?_eq_none (Nat.le_of_not_lt (mt h2.mpr hc))
      simp [hc']
  · rw [ite_eq_right hn]
    have hn' := mt h1.mpr hn
    simp [hn']

/-- The state of checking a part that fits: how far it is, within the limit. -/
structure Checked (p : Program) (limits : planning.Limits) (request : Request)
    (owner : evaluation.intake.Owner) (s : Ref) (checking : evaluation.intake.Checking) : Prop where
  progress : Progress p limits request s checking.owners.val checking.rows.val
  within : checking.rows.val ≤ limits.rows.val
  owner : checking.owners.val[s.part]? = some (some owner)

/-- The same references are before another reference. -/
theorem Checked.move {owner : evaluation.intake.Owner} {s t : Ref} {checking : evaluation.intake.Checking}
    (h : Checked p limits request owner s checking) (hp : t.part = s.part)
    (he : elementsBefore request t = elementsBefore request s)
    (hb : ∀ r c, refOf request r = some c → (Before t r ↔ Before s r)) :
    Checked p limits request owner t checking :=
  ⟨h.progress.move hp he hb, h.within, hp ▸ h.owner⟩

/-- What is referred to gets its owner, when its row is counted. -/
theorem own_ref_spec {checking : evaluation.intake.Checking} {s t : Ref} {n c : Usize}
    {owner other : evaluation.intake.Owner} {rows : Nat} (hfault : checking.fault = none)
    (h : Progress p limits request s checking.owners.val rows) (hs : s.part = n.val)
    (hrows : checking.rows.val = rows + if other.application = none then 1 else 0)
    (hwithin : checking.rows.val ≤ limits.rows.val) (hc : refOf request s = some c)
    (ho : checking.owners.val[s.part]? = some (some owner)) (hfit : OwnerFits p owner s other)
    (hv : Valid p other) (ht : t.part = s.part)
    (he : elementsBefore request t = elementsBefore request s)
    (hb : ∀ r, Before t r ↔ Before s r ∨ r = s) :
    evaluation.intake.own checking n c other
      ⦃ Outcome (Checked p limits request owner t) (¬ PartsFit p limits request) ⦄ := by
  refine spec_mono (own_spec checking n c other) fun r hr => ?_
  rw [← hs] at hr
  split_ifs at hr with hx
  · obtain ⟨hrf, hrr, hro⟩ := hr
    refine .inl ⟨hrf.trans hfault, ?_, ?_, ?_⟩
    · rw [hro, hrr, hrows]
      exact progress_own h hc ho hfit hv hx.1 hx.2 ht he hb
    · rw [hrr]; exact hwithin
    · have : c.val ≠ s.part := by omega
      rw [hro, ht, List.getElem?_set_ne this, ho]
  · exact .inr ⟨hr, own_fault h hc ho hx⟩

theorem own_child_spec (hpre : Premises p) {part : Part} {owner : evaluation.intake.Owner} {n k : Usize}
    {checking : evaluation.intake.Checking} (hfault : checking.fault = none)
    (h : Checked p limits request owner (.child n.val k.val) checking)
    (hp : request.parts.val[n.val]? = some part) (hf : PartFits p owner part)
    (hk : k.val < part.children.val.length) :
    evaluation.intake.own_child p part owner n k checking
      ⦃ Outcome (Checked p limits request owner (.child n.val (k.val + 1)))
        (¬ PartsFit p limits request) ⦄ := by
  have hv := h.progress.valid _ _ h.owner
  unfold evaluation.intake.own_child
  step as ⟨o, hchild⟩
  have hch : refOf request (.child n.val k.val) = o := by
    rw [refOf, childOf_eq hp, List.getElem?_eq_getElem hk, ← hchild]
    rfl
  cases o with
  | none =>
    simp only [spec_ok]
    refine .inl ⟨hfault, h.move rfl rfl fun r c hc => ?_⟩
    rw [before_child]
    refine or_iff_left ?_
    rintro rfl
    rw [hch] at hc
    cases hc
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
    have hown : evaluation.intake.owner_of node' e ⦃ o => o = ⟨some application.definition, some e⟩ ⦄ := by
      simp [evaluation.intake.owner_of, hterm]
    step with hown as ⟨o, hoo⟩
    subst hoo
    refine own_ref_spec hfault h.progress rfl (by simp) h.within hch h.owner
      ⟨e, application.definition, he, hd, rfl⟩ ⟨?_, ?_⟩ rfl rfl fun r => before_child
    · rintro d' hd'; obtain rfl := Option.some.inj hd'; exact hdl
    · rintro e' he'; obtain rfl := Option.some.inj he'; exact hel

theorem own_children_spec (hpre : Premises p) {part : Part} {owner : evaluation.intake.Owner} {n : Usize}
    {checking : evaluation.intake.Checking} (hfault : checking.fault = none)
    (h : Checked p limits request owner (.child n.val 0) checking)
    (hp : request.parts.val[n.val]? = some part) (hf : PartFits p owner part) :
    evaluation.intake.own_children p part owner n checking
      ⦃ Outcome (Checked p limits request owner (.row n.val 0 0))
        (¬ PartsFit p limits request) ⦄ := by
  unfold evaluation.intake.own_children evaluation.intake.own_children_loop
  refine spec_mono (checking_loop_spec (alloc.vec.Vec.len part.children)
    (fun c k => evaluation.intake.own_child p part owner n k c)
    (P := fun k => Checked p limits request owner (.child n.val k))
    (fun c k hk hc hs => own_child_spec hpre hc hs hp hf (by simpa using hk))
    (evaluation.intake.own_children_loop.body p part owner n) (fun _ _ => rfl) checking
    (.inl ⟨hfault, h⟩)) fun r hr => ?_
  rcases hr with ⟨hx, hr⟩ | hr
  · refine .inl ⟨hx, hr.move rfl elementsBefore_first fun s c hc => ?_⟩
    cases s with
    | child m j =>
      have hj : m = n.val → j < (alloc.vec.Vec.len part.children).val := by
        rintro rfl
        simpa using ref_child hp hc
      simp only [Before]
      omega
    | row m y i => simp only [Before]; omega
  · exact .inr hr

/-- A row gets its owner, or there are too many. -/
theorem own_row_spec {owner : evaluation.intake.Owner} {n j c : Usize} {x : Nat}
    {d : Usize} {checking : evaluation.intake.Checking} (hfault : checking.fault = none)
    (h : Checked p limits request owner (.row n.val x j.val) checking)
    (hc : refOf request (.row n.val x j.val) = some c)
    (hfit : OwnerFits p owner (.row n.val x j.val) ⟨some d, none⟩)
    (hd : d.val < p.definitions.val.length) :
    evaluation.intake.own_row limits.rows n c d checking
      ⦃ Outcome (Checked p limits request owner (.row n.val x (j.val + 1)))
        (¬ PartsFit p limits request) ⦄ := by
  have hv : Valid p ⟨some d, none⟩ := by
    refine ⟨?_, by simp⟩
    rintro d' hd'
    obtain rfl := Option.some.inj hd'
    exact hd
  unfold evaluation.intake.own_row
  split_ifs with hl
  · have hl' : checking.rows.val < limits.rows.val := by scalar_tac
    step as ⟨m, hm⟩
    exact own_ref_spec (checking := { checking with rows := m }) (t := .row n.val x (j.val + 1))
      hfault h.progress rfl (by simp [hm]) (by simp only; omega) hc h.owner hfit hv rfl rfl
      fun r => before_row
  · simp only [evaluation.intake.with_fault, spec_ok]
    refine .inr ⟨by simp, fun hw => ?_⟩
    by_cases hx : n.val < c.val ∧ checking.owners.val[c.val]? = some none
    · have hnext := progress_own (t := .row n.val x (j.val + 1)) h.progress hc h.owner hfit hv
        hx.1 hx.2 rfl rfl fun r => before_row
      have hle := rows_le hnext hw
      simp only [ite_true] at hle
      scalar_tac
    · exact own_fault h.progress hc h.owner hx hw

/-- A row of a parameter gets its owner. One of a parameter that has no rows is part of no instance. -/
theorem own_row_of_spec {owner : evaluation.intake.Owner} {definition : Definition}
    {parameter : Parameter} {n x j : Usize} {rows : Slice Usize} {d : Usize}
    {checking : evaluation.intake.Checking} (hpre : Premises p) (hfault : checking.fault = none)
    (h : Checked p limits request owner (.row n.val x.val j.val) checking)
    (hrows : rowsIn request n.val x.val = rows.val) (hj : j.val < rows.val.length)
    (hd : owner.definition = some d) (hdef : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some parameter) :
    evaluation.intake.own_row_of limits.rows n rows (rowDefinition parameter.declared) j checking
      ⦃ Outcome (Checked p limits request owner (.row n.val x.val (j.val + 1)))
        (¬ PartsFit p limits request) ⦄ := by
  have hc : refOf request (.row n.val x.val j.val) = some rows.val[j.val] := by
    rw [refOf, hrows, List.getElem?_eq_getElem hj]
  unfold evaluation.intake.own_row_of
  cases hr : rowDefinition parameter.declared with
  | none =>
    simp only
    step
    simp only [evaluation.intake.with_fault, spec_ok]
    refine .inr ⟨by simp, ?_⟩
    rintro ⟨ws, hws⟩
    obtain ⟨-, -, other, -, d', definition', parameter', r, hd', hdef', hx', hr', -⟩ :=
      hws.refs _ _ owner hc (h.progress.agrees ws hws _ owner h.owner)
    obtain rfl := Option.some.inj (hd.symm.trans hd')
    obtain rfl := Option.some.inj (hdef.symm.trans hdef')
    obtain rfl := Option.some.inj (hx.symm.trans hx')
    simp [hr] at hr'
  | some r =>
    simp only
    step as ⟨c, hcr⟩
    exact own_row_spec hfault h (hcr ▸ hc) ⟨d, definition, parameter, r, hd, hdef, hx, hr, rfl⟩
      (hpre.rows definition (List.mem_of_getElem? hdef) parameter (List.mem_of_getElem? hx) r hr)

/-- The next parameter, when the rows of one are checked. -/
theorem Checked.next_value {owner : evaluation.intake.Owner} {n x : Nat} {checking : evaluation.intake.Checking}
    (h : Checked p limits request owner (.row n x (rowsIn request n x).length) checking)
    {part : Part} (hp : request.parts.val[n]? = some part) {o : Option Given}
    (ho : part.values.val[x]? = some o) (hc : elementCount o = 0) :
    Checked p limits request owner (.row n (x + 1) 0) checking := by
  refine h.move rfl (by rw [elementsBefore_next hp ho (j := 0), hc]; rfl) fun s c hc => ?_
  cases s with
  | child m j => simp only [Before]
  | row m y i =>
    have hi : m = n → y = x → i < (rowsIn request n x).length := by
      rintro rfl rfl
      exact (List.getElem?_eq_some_iff.mp hc).1
    simp only [Before]
    omega

/-- The next parameter, when the elements of a list are counted. -/
theorem Checked.count {owner : evaluation.intake.Owner} {n x : Nat} {checking : evaluation.intake.Checking}
    (h : Checked p limits request owner (.row n x 0) checking) {part : Part}
    (hp : request.parts.val[n]? = some part) {g : Given}
    (hg : ∀ rows, g ≠ .Rows rows) (ho : part.values.val[x]? = some (some g)) {rows : Usize}
    (hr : rows.val = checking.rows.val + elementCount (some g)) (hl : rows.val ≤ limits.rows.val) :
    Checked p limits request owner (.row n (x + 1) 0) { checking with rows := rows } := by
  have hrows : rowsIn request n x = [] := by
    rw [rowsIn_eq hp ho]
    cases g with
    | Rows rows => exact absurd rfl (hg rows)
    | _ => rfl
  have hb : ∀ r c, refOf request r = some c →
      (Before (.row n (x + 1) 0) r ↔ Before (.row n x 0) r) := by
    intro r c hc
    cases r with
    | child m j => simp only [Before]
    | row m y i =>
      have hi : m = n → y ≠ x := by
        rintro rfl rfl
        rw [refOf, hrows] at hc
        simp at hc
      simp only [Before]
      omega
  have hp' := h.progress
  refine ⟨⟨hp'.length, hp'.first, hp'.second, hp'.valid, hp'.fits, ?_, ?_, ?_, hp'.agrees, ?_⟩, hl,
    h.owner⟩
  · intro r c hr hc
    exact hp'.refs r c ((hb r c hc).mp hr) hc
  · intro r r' c hr hr' hc hc'
    exact hp'.unique r r' c ((hb r c hc).mp hr) ((hb r' c hc').mp hr') hc hc'
  · intro c o h2 hc
    obtain ⟨r, u, hu, hr', hj⟩ := hp'.owned c o h2 hc
    exact ⟨r, u, hu, (hb r u hj).mpr hr', hj⟩
  · rw [hr, hp'.rows, elementsBefore_next hp ho (j := 0)]
    dsimp only
    omega

/-- The elements of a list are counted, or there are too many. -/
theorem count_elements_spec {owner : evaluation.intake.Owner} {n x count : Usize} {part : Part}
    {g : Given} {checking : evaluation.intake.Checking} (hfault : checking.fault = none)
    (h : Checked p limits request owner (.row n.val x.val 0) checking)
    (hp : request.parts.val[n.val]? = some part) (hg : ∀ rows, g ≠ .Rows rows)
    (ho : part.values.val[x.val]? = some (some g)) (hcount : elementCount (some g) = count.val) :
    evaluation.intake.count_elements limits.rows count checking
      ⦃ Outcome (Checked p limits request owner (.row n.val (x.val + 1) 0))
        (¬ PartsFit p limits request) ⦄ := by
  unfold evaluation.intake.count_elements
  have hw := h.within
  step as ⟨i, hi⟩
  split_ifs with hc
  · step as ⟨m, hm⟩
    exact .inl ⟨hfault, h.count hp hg ho (by rw [hm, hcount]) (by scalar_tac)⟩
  · simp only [evaluation.intake.with_fault, spec_ok]
    refine .inr ⟨by simp, fun hwf => ?_⟩
    obtain ⟨ws, hws⟩ := hwf
    have hlt : limits.rows.val < checking.rows.val + count.val := by scalar_tac
    have hpr := h.progress
    have h1 := hpr.rows
    have hw' := hws.rows
    rw [← List.countP_eq_length_filter] at hw'
    have h2 : (checking.owners.val.drop 2).countP isRow ≤
        (ws.drop 2).countP fun o => decide (o.application = none) := by
      refine countP_le _ _ (by simp [hpr.length, hws.length]) fun i o hi ho => ?_
      rw [List.getElem?_drop] at hi ⊢
      cases o with
      | none => simp [isRow] at ho
      | some o => exact ⟨o, hpr.agrees ws hws _ o hi, ho⟩
    have h3 := elementsBefore_le request (.row n.val (x.val + 1) 0)
    rw [elementsBefore_next hp ho (j := 0), hcount] at h3
    omega

theorem own_value_spec (hpre : Premises p) {part : Part} {definition : Definition}
    {owner : evaluation.intake.Owner} {d n x : Usize} {checking : evaluation.intake.Checking}
    (hfault : checking.fault = none)
    (h : Checked p limits request owner (.row n.val x.val 0) checking)
    (hp : request.parts.val[n.val]? = some part) (hf : PartFits p owner part)
    (hd : owner.definition = some d) (hdef : p.definitions.val[d.val]? = some definition)
    (hx : x.val < part.values.val.length) :
    evaluation.intake.own_value limits.rows part definition n x checking
      ⦃ Outcome (Checked p limits request owner (.row n.val (x.val + 1) 0))
        (¬ PartsFit p limits request) ⦄ := by
  obtain ⟨-, hf⟩ := hf
  simp only [hd, hdef, Option.some.injEq, exists_eq_left'] at hf
  obtain ⟨hlen, -⟩ := hf
  unfold evaluation.intake.own_value
  step as ⟨o, ho⟩
  have ho' : part.values.val[x.val]? = some o := by
    rw [ho]; exact List.getElem?_eq_getElem hx
  have hrows := rowsIn_eq hp ho'
  have hnone : rowsIn request n.val x.val = [] → elementCount o = 0 →
      Checked p limits request owner (.row n.val (x.val + 1) 0) checking := by
    intro hr hz
    refine Checked.next_value ?_ hp ho' hz
    rw [hr]
    exact h
  match o with
  | none =>
    simp only [spec_ok]
    exact .inl ⟨hfault, hnone hrows rfl⟩
  | some (.Item _) =>
    simp only [spec_ok]
    exact .inl ⟨hfault, hnone hrows rfl⟩
  | some (.List items) =>
    exact count_elements_spec hfault h hp (by simp) ho' (by simp [elementCount])
  | some (.Invalid count) => exact count_elements_spec hfault h hp (by simp) ho' rfl
  | some (.Rows rows) =>
    simp only
    have hxl : x.val < definition.parameters.val.length := by omega
    step as ⟨parameter, hparameter⟩
    have hparameter' : definition.parameters.val[x.val]? = some parameter := by
      rw [hparameter]; exact List.getElem?_eq_getElem hxl
    step with row_definition_spec as ⟨r, hr⟩
    subst hr
    have hrows' : rowsIn request n.val x.val = (alloc.vec.Vec.deref rows).val := by
      rw [hrows, deref_val]
    unfold evaluation.intake.own_rows evaluation.intake.own_rows_loop
    refine spec_mono (checking_loop_spec (Slice.len (alloc.vec.Vec.deref rows))
      (fun c j => evaluation.intake.own_row_of limits.rows n (alloc.vec.Vec.deref rows)
        (rowDefinition parameter.declared) j c)
      (P := fun j => Checked p limits request owner (.row n.val x.val j))
      (fun c j hj hc hs => own_row_of_spec hpre hc hs hrows' (by simpa using hj) hd hdef hparameter')
      (evaluation.intake.own_rows_loop.body limits.rows n (alloc.vec.Vec.deref rows)
        (rowDefinition parameter.declared))
      (fun _ _ => rfl) checking (.inl ⟨hfault, h⟩)) fun r hr => ?_
    rcases hr with ⟨hx, hr⟩ | hr
    · refine .inl ⟨hx, Checked.next_value ?_ hp ho' rfl⟩
      rw [hrows']
      simpa using hr
    · exact .inr hr

/-- The state between two parts. -/
def Passed (p : Program) (limits : planning.Limits) (request : Request) (n : Nat)
    (checking : evaluation.intake.Checking) : Prop :=
  Progress p limits request (.child n 0) checking.owners.val checking.rows.val ∧
    checking.rows.val ≤ limits.rows.val

theorem Checked.passed {part : Part} {owner : evaluation.intake.Owner} {n x : Nat}
    {checking : evaluation.intake.Checking} (h : Checked p limits request owner (.row n x 0) checking)
    (hp : request.parts.val[n]? = some part) (hf : PartFits p owner part)
    (hx : part.values.val.length ≤ x) : Passed p limits request (n + 1) checking :=
  ⟨progress_next h.progress hp hx h.owner hf, h.within⟩

theorem own_part_spec (hpre : Premises p) {part : Part} {owner : evaluation.intake.Owner} {n : Usize}
    {checking : evaluation.intake.Checking} (hv : Valid p owner)
    (h : Outcome (Checked p limits request owner (.row n.val 0 0))
      (¬ PartsFit p limits request) checking)
    (hp : request.parts.val[n.val]? = some part) (hf : PartFits p owner part) :
    evaluation.intake.own_part p limits.rows part owner n checking
      ⦃ Outcome (Passed p limits request (n.val + 1)) (¬ PartsFit p limits request) ⦄ := by
  unfold evaluation.intake.own_part
  cases hd : owner.definition with
  | none =>
    have hvalues : part.values.val = [] := by
      have := hf.2
      simpa only [hd] using this
    simp only [spec_ok]
    rcases h with ⟨hx, h⟩ | h
    · exact .inl ⟨hx, h.passed hp hf (by simp [hvalues])⟩
    · exact .inr h
  | some d =>
    have hd' := hv.1 d hd
    simp only
    step as ⟨definition, hdef⟩
    have hdef' : p.definitions.val[d.val]? = some definition := by
      rw [hdef]; exact List.getElem?_eq_getElem hd'
    unfold evaluation.intake.own_values evaluation.intake.own_values_loop
    refine spec_mono (checking_loop_spec (alloc.vec.Vec.len part.values)
      (fun c x => evaluation.intake.own_value limits.rows part definition n x c)
      (P := fun x => Checked p limits request owner (.row n.val x 0))
      (fun c x hx hc hs => own_value_spec hpre hc hs hp hf hd hdef' (by simpa using hx))
      (evaluation.intake.own_values_loop.body limits.rows part definition n)
      (fun _ _ => rfl) checking h) fun r hr => ?_
    rcases hr with ⟨hx, hr⟩ | hr
    · exact .inl ⟨hx, hr.passed hp hf (by simp)⟩
    · exact .inr hr

theorem check_next_spec (hpre : Premises p) {n : Usize} {checking : evaluation.intake.Checking}
    (hn : n.val < request.parts.val.length) (hfault : checking.fault = none)
    (h : Passed p limits request n.val checking) :
    evaluation.intake.check_next p limits.rows (alloc.vec.Vec.deref request.parts) n checking
      ⦃ Outcome (Passed p limits request (n.val + 1)) (¬ PartsFit p limits request) ⦄ := by
  obtain ⟨h, hwithin⟩ := h
  unfold evaluation.intake.check_next
  have hl : n.val < checking.owners.val.length := by rw [h.length]; exact hn
  step as ⟨o, ho⟩
  have ho' : checking.owners.val[n.val]? = some o := by
    rw [ho]; exact List.getElem?_eq_getElem hl
  cases o with
  | none =>
    simp only [evaluation.intake.with_fault, spec_ok]
    exact .inr ⟨by simp, no_owner h hn ho'⟩
  | some owner =>
    simp only
    step with Slice.index_usize_spec (alloc.vec.Vec.deref request.parts) n (by simpa using hn)
      as ⟨part, hpart⟩
    have hp : request.parts.val[n.val]? = some part := by
      rw [hpart, List.getElem?_eq_getElem hn]
      simp
    unfold evaluation.intake.check_owned
    step with check_part_spec hpre (h.valid _ _ ho') part n as ⟨f, hf⟩
    cases f with
    | none =>
      simp only [Option.isNone_none, ite_true]
      step with own_children_spec hpre hfault ⟨h, hwithin, ho'⟩ hp (hf.mp rfl) as ⟨r, hr⟩
      exact own_part_spec hpre (h.valid _ _ ho') hr hp (hf.mp rfl)
    | some f =>
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, evaluation.intake.with_fault, spec_ok]
      exact .inr ⟨by simp, not_fitting h hp ho' fun hc => by simp at hf; exact hf hc⟩

theorem first_owners_spec (p : Program) :
    evaluation.intake.first_owners p ⦃ v =>
      v.val = [some ⟨none, none⟩, some ⟨some p.root, none⟩] ⦄ := by
  unfold evaluation.intake.first_owners math.vectors.pushed
  step as ⟨v, hv⟩
  step as ⟨w, hw⟩
  simp [hw, hv]

theorem no_owners_spec (owners : alloc.vec.Vec (Option evaluation.intake.Owner)) (count : Usize)
    (hl : owners.val.length ≤ count.val) :
    evaluation.intake.no_owners owners count ⦃ v =>
      v.val = owners.val ++ List.replicate (count.val - owners.val.length) none ⦄ := by
  unfold evaluation.intake.no_owners evaluation.intake.no_owners_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option evaluation.intake.Owner)) => count.val - q.val.length)
    (inv := fun q => q.val.length ≤ count.val ∧
      ∃ k, q.val = owners.val ++ List.replicate k none)
  · rintro q ⟨h1, k, h2⟩
    have hk : q.val.length = owners.val.length + k := by rw [h2]; simp
    unfold evaluation.intake.no_owners_loop.body math.vectors.pushed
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
    Progress p limits request (.child 0 0) ([some ⟨none, none⟩, some ⟨some p.root, none⟩] ++
      List.replicate (request.parts.val.length - 2) none) 0 := by
  have hcase : ∀ (c : Nat) o, ([some ⟨none, none⟩, some ⟨some p.root, none⟩] ++
      List.replicate (request.parts.val.length - 2) none :
        List (Option evaluation.intake.Owner))[c]? = some (some o) →
      (c = 0 ∧ o = ⟨none, none⟩) ∨ (c = 1 ∧ o = ⟨some p.root, none⟩) := by
    intro c o hc
    match c with
    | 0 => left; simpa using hc.symm
    | 1 => right; simpa using hc.symm
    | c + 2 => simp [List.getElem?_replicate] at hc
  have hno : ∀ r, ¬ Before (.child 0 0) r := by
    intro r hr
    cases r <;> simp only [Before] at hr <;> omega
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · intro c o hc
    rcases hcase c o hc with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨by simp, by simp⟩
    · refine ⟨?_, by simp⟩
      rintro d hd
      obtain rfl := Option.some.inj hd
      exact hpre.root
  · intro m hm; simp only [Ref.part] at hm; omega
  · intro r c hr; exact absurd hr (hno r)
  · intro r r' c hr; exact absurd hr (hno r)
  · intro c o h2 hc
    rcases hcase c o hc with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · intro ws hws c o hc
    rcases hcase c o hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hws.first
    · exact hws.second
  · simp [List.countP_replicate, isRow, elementsBefore]

theorem check_parts_spec (hpre : Premises p) (hl : 2 ≤ request.parts.val.length) :
    evaluation.intake.check_parts p limits.rows (alloc.vec.Vec.deref request.parts) ⦃ r =>
      (r.fault = none ∧ ∃ ws, Witness p limits request ws ∧ r.owners.val = ws.map some) ∨
      (r.fault ≠ none ∧ ¬ PartsFit p limits request) ⦄ := by
  unfold evaluation.intake.check_parts
  step with first_owners_spec as ⟨v, hv⟩
  have hlen : (Slice.len (alloc.vec.Vec.deref request.parts)).val =
      request.parts.val.length := by simp
  step with no_owners_spec v _ (by rw [hlen, hv]; exact hl) as ⟨w, hw⟩
  unfold evaluation.intake.check_parts_loop
  refine spec_mono (checking_loop_spec (Slice.len (alloc.vec.Vec.deref request.parts))
    (fun c n => evaluation.intake.check_next p limits.rows (alloc.vec.Vec.deref request.parts) n c)
    (P := Passed p limits request)
    (fun c n hn hc hs => check_next_spec hpre (by simpa using hn) hc hs)
    (evaluation.intake.check_parts_loop.body p limits.rows (alloc.vec.Vec.deref request.parts))
    (fun _ _ => rfl) _ (.inl ⟨rfl, ?_, by simp⟩)) fun r hr => ?_
  · simp only [hw, hv, hlen]
    exact progress_start hpre hl
  · rcases hr with ⟨hx, hr, hwithin⟩ | hr
    · rw [hlen] at hr
      exact .inl ⟨hx, progress_done hr hwithin⟩
    · exact .inr hr

/-! ## Marks -/

/-- The type of a parameter of the owner of a part. -/
def TypeAt (p : Program) (ws : List evaluation.intake.Owner) (m y : Nat) (T : Ty) : Prop :=
  ∃ owner d definition parameter, ws[m]? = some owner ∧ owner.definition = some d ∧
    p.definitions.val[d.val]? = some definition ∧ definition.parameters.val[y]? = some parameter ∧
    parameter.declared = T

theorem TypeAt.unique {ws : List evaluation.intake.Owner} {m y : Nat} {T T' : Ty}
    (h : TypeAt p ws m y T) (h' : TypeAt p ws m y T') : T = T' := by
  obtain ⟨owner, d, definition, parameter, h1, h2, h3, h4, rfl⟩ := h
  obtain ⟨owner', d', definition', parameter', h1', h2', h3', h4', rfl⟩ := h'
  obtain rfl := Option.some.inj (h1.symm.trans h1')
  obtain rfl := Option.some.inj (h2.symm.trans h2')
  obtain rfl := Option.some.inj (h3.symm.trans h3')
  obtain rfl := Option.some.inj (h4.symm.trans h4')
  rfl

/-- The parts of a request, of which the values at some keys are as they are accepted. -/
structure Marked (p : Program) (ws : List evaluation.intake.Owner) (sent : List Part)
    (done : Nat → Nat → Prop) (parts : List Part) : Prop where
  length : parts.length = sent.length
  children : ∀ (m : Nat) a b, sent[m]? = some a → parts[m]? = some b →
    b.children = a.children ∧ b.values.val.length = a.values.val.length
  marked : ∀ (m : Nat) a b (y : Nat) T, sent[m]? = some a → parts[m]? = some b →
    TypeAt p ws m y T → done m y →
    b.values.val[y]? = (a.values.val[y]?).map (·.map (accepted p T))
  rest : ∀ (m : Nat) a b (y : Nat), sent[m]? = some a → parts[m]? = some b → ¬ done m y →
    b.values.val[y]? = a.values.val[y]?

/-- Other keys are marked, but for what is no parameter. -/
theorem Marked.move {ws : List evaluation.intake.Owner} {sent parts : List Part}
    {D E : Nat → Nat → Prop} (h : Marked p ws sent D parts)
    (hmore : ∀ m y, D m y → E m y) (hfew : ∀ m y T, TypeAt p ws m y T → E m y → D m y) :
    Marked p ws sent E parts where
  length := h.length
  children := h.children
  marked m a b y T ha hb ht hd := h.marked m a b y T ha hb ht (hfew m y T ht hd)
  rest m a b y ha hb hd := h.rest m a b y ha hb fun hx => hd (hmore m y hx)

/-- The keys before one. -/
def KeyBefore (n x m y : Nat) : Prop := m < n ∨ (m = n ∧ y < x)

theorem with_invalid_spec (parts : alloc.vec.Vec Part) (n x : Usize) {part : Part}
    (hp : parts.val[n.val]? = some part) (hx : x.val < part.values.val.length) :
    evaluation.intake.with_invalid parts n x ⦃ r => ∃ b, r.val = parts.val.set n.val b ∧
      b.children = part.children ∧
      b.values.val = part.values.val.set x.val (some (.Invalid 0#usize)) ⦄ := by
  unfold evaluation.intake.with_invalid
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  step as ⟨q, back, hq, hback⟩
  subst hq
  step as ⟨o, back', ho, hback'⟩
  refine ⟨⟨back' (some (.Invalid 0#usize)), parts.val[n.val].children⟩, ?_, rfl, ?_⟩
  · rw [hback]
    simp
  · rw [hback']
    simp

theorem value_has_shape_spec (p : Program) (value : Option Given) (parameter : Parameter) :
    evaluation.intake.value_has_shape p value parameter
      ⦃ b => b = true ↔ ∀ g, value = some g → Shape p g parameter.declared ⦄ := by
  unfold evaluation.intake.value_has_shape
  cases value with
  | none => simp
  | some g =>
    refine spec_mono (has_shape_spec p g parameter.declared) fun b hb => ?_
    simp [hb]

/-- A value is marked when it has not the shape of its parameter. -/
theorem mark_value_spec {ws : List evaluation.intake.Owner} {sent : List Part}
    {parts : alloc.vec.Vec Part} {n x : Usize} {parameter : Parameter} {a : Part}
    (h : Marked p ws sent (KeyBefore n.val x.val) parts.val) (ha : sent[n.val]? = some a)
    (hx : x.val < a.values.val.length) (ht : TypeAt p ws n.val x.val parameter.declared) :
    evaluation.intake.mark_value p parameter parts n x
      ⦃ r => Marked p ws sent (KeyBefore n.val (x.val + 1)) r.val ⦄ := by
  have hn : n.val < parts.val.length := by
    rw [h.length]
    exact (List.getElem?_eq_some_iff.mp ha).1
  have hb := List.getElem?_eq_getElem hn
  obtain ⟨hchildren, hlength⟩ := h.children _ _ _ ha hb
  have hvalue := h.rest _ _ _ x.val ha hb (by simp [KeyBefore])
  have hnext : ∀ m y, KeyBefore n.val (x.val + 1) m y ↔
      KeyBefore n.val x.val m y ∨ (m = n.val ∧ y = x.val) := by
    intro m y
    simp only [KeyBefore]
    omega
  unfold evaluation.intake.mark_value
  step as ⟨b, hbe⟩
  step as ⟨o, ho⟩
  have hbx : x.val < b.values.val.length := by rw [hbe, hlength]; exact hx
  rw [← hbe] at hb hlength hchildren hvalue
  have ho' : a.values.val[x.val]? = some o := by
    rw [← hvalue, ho]
    exact List.getElem?_eq_getElem hbx
  step with value_has_shape_spec p o parameter as ⟨s, hs⟩
  split_ifs with hshape
  · simp only [spec_ok]
    refine ⟨h.length, h.children, ?_, fun m a b y hm hm' hd =>
      h.rest m a b y hm hm' fun hk => hd ((hnext m y).mpr (.inl hk))⟩
    intro m a' b' y T hm hm' hty hd
    rcases (hnext m y).mp hd with hd | ⟨rfl, rfl⟩
    · exact h.marked m a' b' y T hm hm' hty hd
    · obtain rfl := Option.some.inj (ha.symm.trans hm)
      obtain rfl := Option.some.inj (hb.symm.trans hm')
      obtain rfl := ht.unique hty
      rw [hvalue, ho']
      cases o with
      | none => rfl
      | some g => simp [accepted, hs.mp hshape g rfl]
  · refine spec_mono (with_invalid_spec parts n x hb hbx) fun r ⟨c, hr, hc, hv⟩ => ?_
    rw [hr]
    have hcase : ∀ {m : Nat} {b' : Part}, (parts.val.set n.val c)[m]? = some b' →
        (m = n.val ∧ b' = c) ∨ (m ≠ n.val ∧ parts.val[m]? = some b') := by
      intro m b' hm
      by_cases hmn : n.val = m
      · subst hmn
        rw [List.getElem?_set_self hn] at hm
        exact .inl ⟨rfl, (Option.some.inj hm).symm⟩
      · rw [List.getElem?_set_ne hmn] at hm
        exact .inr ⟨fun hx => hmn hx.symm, hm⟩
    refine ⟨by rw [List.length_set]; exact h.length, ?_, ?_, ?_⟩
    · intro m a' b' hm hm'
      rcases hcase hm' with ⟨rfl, rfl⟩ | ⟨-, hm'⟩
      · obtain rfl := Option.some.inj (ha.symm.trans hm)
        exact ⟨hc.trans hchildren, by rw [hv, List.length_set, hlength]⟩
      · exact h.children m a' b' hm hm'
    · intro m a' b' y T hm hm' hty hd
      rcases hcase hm' with ⟨rfl, rfl⟩ | ⟨hne, hm'⟩
      · obtain rfl := Option.some.inj (ha.symm.trans hm)
        by_cases hy : x.val = y
        · subst hy
          obtain rfl := ht.unique hty
          rw [hv, List.getElem?_set_self hbx, ho']
          cases o with
          | none => simp [hs] at hshape
          | some g =>
            have hg : ¬ Shape p g parameter.declared := fun hg => hshape (hs.mpr (by simpa using hg))
            simp [accepted, hg]
        · rw [hv, List.getElem?_set_ne hy]
          exact h.marked _ _ _ y T ha hb hty
            (((hnext _ y).mp hd).resolve_right fun hx => hy hx.2.symm)
      · exact h.marked m a' b' y T hm hm' hty
          (((hnext m y).mp hd).resolve_right fun hx => hne hx.1)
    · intro m a' b' y hm hm' hd
      have hd' : ¬ KeyBefore n.val x.val m y := fun hk => hd ((hnext m y).mpr (.inl hk))
      rcases hcase hm' with ⟨rfl, rfl⟩ | ⟨-, hm'⟩
      · obtain rfl := Option.some.inj (ha.symm.trans hm)
        have hy : x.val ≠ y := fun hx => hd ((hnext _ y).mpr (.inr ⟨rfl, hx.symm⟩))
        rw [hv, List.getElem?_set_ne hy]
        exact h.rest _ _ _ y ha hb hd'
      · exact h.rest m a' b' y hm hm' hd'

/-- The values of a part are marked. -/
theorem mark_owned_spec {ws : List evaluation.intake.Owner} {sent : Request}
    (hw : Witness p limits sent ws) {owners : Slice (Option evaluation.intake.Owner)}
    (ho : owners.val = ws.map some) {parts : alloc.vec.Vec Part} {n : Usize}
    (hn : n.val < sent.parts.val.length)
    (h : Marked p ws sent.parts.val (KeyBefore n.val 0) parts.val) :
    evaluation.intake.mark_owned p owners parts n
      ⦃ r => Marked p ws sent.parts.val (KeyBefore (n.val + 1) 0) r.val ⦄ := by
  have hnw : n.val < ws.length := by rw [hw.length]; exact hn
  have hno : n.val < owners.val.length := by rw [ho, List.length_map]; exact hnw
  have howner := List.getElem?_eq_getElem hnw
  have hpart := List.getElem?_eq_getElem hn
  have hfit := (hw.fits _ _ _ hpart howner).2
  unfold evaluation.intake.mark_owned
  step as ⟨o, hoe⟩
  obtain rfl : o = some ws[n.val] := by simp [hoe, ho]
  simp only
  unfold evaluation.intake.mark_part
  cases hd : ws[n.val].definition with
  | none =>
    simp only [spec_ok]
    refine h.move (fun m y hk => ?_) fun m y T hty hk => ?_
    · simp only [KeyBefore] at hk ⊢
      omega
    · obtain ⟨owner, d, _, _, h1, h2, -⟩ := hty
      rcases Nat.lt_or_ge m n.val with hl | hl
      · exact .inl hl
      · obtain rfl : m = n.val := by simp only [KeyBefore] at hk; omega
        obtain rfl := Option.some.inj (howner.symm.trans h1)
        simp [hd] at h2
  | some d =>
    simp only [hd] at hfit ⊢
    obtain ⟨definition, hdef, hlen, -⟩ := hfit
    obtain ⟨hdl, rfl⟩ := List.getElem?_eq_some_iff.mp hdef
    step as ⟨definition, hdefinition⟩
    rw [← hdefinition] at hlen hdef
    unfold evaluation.intake.mark_values evaluation.intake.mark_values_loop
    refine spec_mono (build_loop_spec (alloc.vec.Vec.len definition.parameters)
      (fun all x => do
        let parameter ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Parameter)
          definition.parameters x
        evaluation.intake.mark_value p parameter all n x)
      (fun x all => Marked p ws sent.parts.val (KeyBefore n.val x) all.val) parts h ?_
      (evaluation.intake.mark_values_loop.body p definition n) ?_) fun r hr => ?_
    · intro all x hx hm
      have hx' : x.val < definition.parameters.val.length := by simpa using hx
      step as ⟨parameter, hparameter⟩
      exact mark_value_spec hm hpart (by omega) ⟨_, d, definition, parameter, howner, hd, hdef,
        by rw [hparameter]; exact List.getElem?_eq_getElem hx', rfl⟩
    · intro all x
      simp only [evaluation.intake.mark_values_loop.body, Std.bind_assoc]
    · refine hr.move (fun m y hk => ?_) fun m y T hty hk => ?_
      · simp only [KeyBefore] at hk ⊢
        omega
      · obtain ⟨owner, d', definition', parameter, h1, h2, h3, h4, -⟩ := hty
        rcases Nat.lt_or_ge m n.val with hl | hl
        · exact .inl hl
        · obtain rfl : m = n.val := by simp only [KeyBefore] at hk; omega
          obtain rfl := Option.some.inj (howner.symm.trans h1)
          obtain rfl := Option.some.inj (hd.symm.trans h2)
          obtain rfl := Option.some.inj (hdef.symm.trans h3)
          exact .inr ⟨rfl, by simpa using (List.getElem?_eq_some_iff.mp h4).1⟩

/-- A request that is accepted: what has not the shape of its parameter is marked. -/
theorem accept_spec (plan : planning.Plan) (hplan : plan.program = p)
    (sent : Request) {ws : List evaluation.intake.Owner} (hw : Witness p limits sent ws)
    (owners : Slice (Option evaluation.intake.Owner)) (ho : owners.val = ws.map some) :
    evaluation.intake.accept plan sent owners ⦃ a => a.plan = plan ∧
      Accepted p ws sent a.request ⦄ := by
  subst hplan
  have hl : owners.val.length = sent.parts.val.length := by rw [ho, List.length_map, hw.length]
  have hmarks : evaluation.intake.mark_parts plan.program owners sent.parts ⦃ r =>
      Marked plan.program ws sent.parts.val (KeyBefore sent.parts.val.length 0) r.val ⦄ := by
    unfold evaluation.intake.mark_parts evaluation.intake.mark_parts_loop
    refine spec_mono (build_loop_spec (Slice.len owners)
      (fun all n => evaluation.intake.mark_owned plan.program owners all n)
      (fun n all => Marked plan.program ws sent.parts.val (KeyBefore n 0) all.val) sent.parts
      ?_ (fun all n hn hm => mark_owned_spec hw ho (by simpa [hl] using hn) hm)
      (evaluation.intake.mark_parts_loop.body plan.program owners) fun _ _ => rfl) fun r hr => ?_
    · refine ⟨rfl, fun m a b ha hb => ?_, fun m a b y T _ _ _ hd => ?_, fun m a b y ha hb _ => ?_⟩
      · obtain rfl := Option.some.inj (ha.symm.trans hb)
        exact ⟨rfl, rfl⟩
      · simp [KeyBefore] at hd
      · obtain rfl := Option.some.inj (ha.symm.trans hb)
        rfl
    · simpa [hl] using hr
  unfold evaluation.intake.accept
  step with hmarks as ⟨v, hv⟩
  refine ⟨rfl, hv.length, fun n a b ha hb => (hv.children n a b ha hb).1,
    fun n a b ha hb => ⟨(hv.children n a b ha hb).2, ?_⟩⟩
  intro owner d definition x parameter h1 h2 h3 h4
  exact hv.marked n a b x parameter.declared ha hb
    ⟨owner, d, definition, parameter, h1, h2, h3, h4, rfl⟩ (.inl (List.getElem?_eq_some_iff.mp ha).1)

/-- A value of a request that is accepted is one that is sent, as it is accepted. -/
theorem accepted_value {sent request : Request} {ws : List evaluation.intake.Owner}
    (hw : Witness p limits sent ws) (h : Accepted p ws sent request) {n x : Nat} {part' : Part}
    {o' : Option Given} (hp : request.parts.val[n]? = some part')
    (ho : part'.values.val[x]? = some o') :
    ∃ part o, ∃ parameter : Parameter, sent.parts.val[n]? = some part ∧ part.values.val[x]? = some o ∧
      o' = o.map (accepted p parameter.declared) ∧ TypeAt p ws n x parameter.declared := by
  have hn : n < sent.parts.val.length := by
    rw [← h.length]
    exact (List.getElem?_eq_some_iff.mp hp).1
  have hpart := List.getElem?_eq_getElem hn
  have hnw : n < ws.length := by rw [hw.length]; exact hn
  have howner := List.getElem?_eq_getElem hnw
  obtain ⟨hlen, hvalues⟩ := h.values _ _ _ hpart hp
  have hx := (List.getElem?_eq_some_iff.mp ho).1
  rw [hlen] at hx
  have hfit := (hw.fits _ _ _ hpart howner).2
  cases hd : ws[n].definition with
  | none =>
    simp only [hd] at hfit
    simp [hfit] at hx
  | some d =>
    simp only [hd] at hfit
    obtain ⟨definition, hdef, hparameters, -⟩ := hfit
    have hparameter := List.getElem?_eq_getElem
      (hparameters ▸ hx : x < definition.parameters.val.length)
    have hvalue := hvalues _ d definition x _ howner hd hdef hparameter
    have hs := List.getElem?_eq_getElem hx
    rw [ho, hs] at hvalue
    exact ⟨_, _, _, hpart, hs, Option.some.inj hvalue, _, d, definition, _, howner, hd, hdef,
      hparameter, rfl⟩

/-- A reference of a request that is accepted is one of what is sent. -/
theorem accepted_ref {sent request : Request} {ws : List evaluation.intake.Owner}
    (hw : Witness p limits sent ws) (h : Accepted p ws sent request) {r : Ref} {c : Usize}
    (hr : refOf request r = some c) : refOf sent r = some c := by
  have hn := ref_part hr
  obtain ⟨part', hp'⟩ : ∃ part', request.parts.val[r.part]? = some part' :=
    ⟨_, List.getElem?_eq_getElem hn⟩
  have hp := List.getElem?_eq_getElem (h.length ▸ hn : r.part < sent.parts.val.length)
  cases r with
  | child n k =>
    simp only [Ref.part] at hp hp'
    rw [refOf, childOf_eq hp'] at hr
    rw [refOf, childOf_eq hp, ← h.children _ _ _ hp hp', hr]
  | row n x j =>
    simp only [Ref.part] at hp'
    obtain ⟨o', hx⟩ : ∃ o', part'.values.val[x]? = some o' :=
      ⟨_, List.getElem?_eq_getElem (ref_row hp' hr)⟩
    obtain ⟨part, o, parameter, hs, ho, rfl, -⟩ := accepted_value hw h hp' hx
    simp only [refOf, rowsIn, hp', hx] at hr
    simp only [refOf, rowsIn, hs, ho]
    cases o with
    | none => simp at hr
    | some g =>
      by_cases hg : Shape p g parameter.declared
      · simpa [accepted, hg] using hr
      · simp [accepted, hg] at hr

theorem sum_le_sum : ∀ {l l' : List Nat}, l.length = l'.length →
    (∀ (i : Nat) a b, l[i]? = some a → l'[i]? = some b → a ≤ b) → l.sum ≤ l'.sum
  | [], [], _, _ => le_rfl
  | a :: l, b :: l', hl, h => by
    have h0 := h 0 a b rfl rfl
    have hrest := sum_le_sum (l := l) (l' := l') (by simpa using hl) fun i x y hx hy =>
      h (i + 1) x y hx hy
    simp only [List.sum_cons]
    omega

/-- There are no more elements than are sent. -/
theorem accepted_elements {sent request : Request} {ws : List evaluation.intake.Owner}
    (hw : Witness p limits sent ws) (h : Accepted p ws sent request) :
    elementsIn request ≤ elementsIn sent := by
  refine sum_le_sum (by simp [h.length]) fun n a b ha hb => ?_
  rw [List.getElem?_map, Option.map_eq_some_iff] at ha
  obtain ⟨part', hp', rfl⟩ := ha
  rw [List.getElem?_map, Option.map_eq_some_iff] at hb
  obtain ⟨part, hp, rfl⟩ := hb
  refine sum_le_sum (by simp [(h.values _ _ _ hp hp').1]) fun x a b ha hb => ?_
  rw [List.getElem?_map, Option.map_eq_some_iff] at ha
  obtain ⟨o', ho', rfl⟩ := ha
  rw [List.getElem?_map, Option.map_eq_some_iff] at hb
  obtain ⟨o, ho, rfl⟩ := hb
  obtain ⟨part₁, o₁, parameter, hp₁, ho₁, rfl, -⟩ := accepted_value hw h hp' ho'
  obtain rfl := Option.some.inj (hp.symm.trans hp₁)
  obtain rfl := Option.some.inj (ho.symm.trans ho₁)
  cases o with
  | none => exact le_rfl
  | some g =>
    by_cases hg : Shape p g parameter.declared <;> simp [accepted, hg, elementCount]

/-- The request that is accepted fits the owners, and its values have their shapes, or are invalid. -/
theorem owners_ok {sent request : Request} {ws : List evaluation.intake.Owner}
    (hw : Witness p limits sent ws) (h : Accepted p ws sent request) :
    OwnersOk p limits.rows.val request ws where
  length := hw.length.trans h.length.symm
  root := hw.first
  instance' := hw.second
  fits n part' owner hp' howner := by
    have hn := (List.getElem?_eq_some_iff.mp hp').1
    have hp := List.getElem?_eq_getElem (h.length ▸ hn : n < sent.parts.val.length)
    obtain ⟨h1, h2⟩ := hw.fits _ _ _ hp howner
    refine ⟨h.children _ _ _ hp hp' ▸ h1, ?_⟩
    cases hd : owner.definition with
    | none =>
      simp only [hd] at h2 ⊢
      exact List.eq_nil_of_length_eq_zero (by rw [(h.values _ _ _ hp hp').1, h2]; rfl)
    | some d =>
      simp only [hd] at h2 ⊢
      obtain ⟨definition, hdef, hlen, hopen⟩ := h2
      refine ⟨definition, hdef, (h.values _ _ _ hp hp').1.trans hlen, ?_⟩
      intro x parameter g hx hg
      obtain ⟨part, o, parameter', hs, ho, he, -⟩ := accepted_value hw h hp' hg
      obtain rfl := Option.some.inj (hp.symm.trans hs)
      cases o with
      | none => simp at he
      | some g' => exact hopen x parameter g' hx ho
  shaped n part' owner d definition x parameter g hp' howner hd hdef hx hg := by
    obtain ⟨part, o, parameter', hs, ho, he, ht⟩ := accepted_value hw h hp' hg
    have hT := ht.unique ⟨owner, d, definition, parameter, howner, hd, hdef, hx, rfl⟩
    cases o with
    | none => simp at he
    | some g' =>
      simp only [Option.map_some, Option.some.injEq, hT] at he
      subst he
      by_cases hg' : Shape p g' parameter.declared
      · exact .inr (by simp [accepted, hg'])
      · exact .inl ⟨0#usize, by simp [accepted, hg']⟩
  ref r c owner hr howner := hw.refs r c owner (accepted_ref hw h hr) howner
  once r r' c hr hr' := hw.unique r r' c (accepted_ref hw h hr) (accepted_ref hw h hr')
  rows := le_trans (Nat.add_le_add_left (accepted_elements hw h) _) hw.rows

end Intake

/-- 7.2: `intake` always answers, and accepts exactly the well formed requests, as they are
accepted. -/
theorem intake_law_of_premises (plan : planning.Plan)
    (h : Premises plan.program) (sent : Request) :
    (∃ owners request, WellFormed plan.program plan.limits sent owners ∧
      Accepted plan.program owners sent request ∧
      evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩)) ∨
    ((∀ owners, ¬ WellFormed plan.program plan.limits sent owners) ∧
      ∃ f, evaluation.intake.intake plan sent = ok (.Rejected f)) := by
  simp only [Intake.wellFormed_iff]
  unfold evaluation.intake.intake
  simp only
  split_ifs with hl
  · right
    have hl' : sent.parts.val.length < 2 := by scalar_tac
    refine ⟨?_, _, rfl⟩
    rintro owners ⟨-, h⟩
    have := (List.getElem?_eq_some_iff.mp h.second).1
    have := h.length
    omega
  · have hl' : 2 ≤ sent.parts.val.length := by scalar_tac
    obtain ⟨b, hb, hv⟩ := spec_imp_exists (Calendar.is_valid_date_spec sent.instant)
    simp only [hb, bind_ok]
    split_ifs with hd
    · obtain ⟨c, hc, hr⟩ := spec_imp_exists
        (Intake.check_parts_spec (limits := plan.limits) (Intake.premises_of h) hl')
      simp only [hc, bind_ok]
      unfold evaluation.intake.intake_checked
      rcases hr with ⟨hf, ws, hw, hws⟩ | ⟨hf, hw⟩
      · obtain ⟨a, ha, hpl, hacc⟩ := spec_imp_exists (Intake.accept_spec plan rfl sent hw
          (alloc.vec.Vec.deref c.owners) (by simpa using hws))
        left
        refine ⟨ws, a.request, ⟨hv.mp hd, hw⟩, hacc, ?_⟩
        rw [hf]
        simp only [ha, bind_ok]
        rw [← hpl]
      · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hf
        exact .inr ⟨fun ws hw' => hw ⟨ws, hw'.2⟩, f, by rw [hf]⟩
    · exact .inr ⟨fun _ hw => hd (hv.mpr hw.1), _, rfl⟩

end Lemma.Proofs
