import Proofs.Checking

/-! The types of terms (6.3), with those of measures (`core/src/planning/typing.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open ir.program evaluation.request Specification

/-- What a type is well formed in, in a scope. -/
theorem type_within_spec {p : Program} (hp : Sized p) (scope : Usize) :
    planning.typing.within p scope ⦃ w => IsWithin p scope w ⦄ := by
  unfold planning.typing.within
  simp only
  step as ⟨o, ho⟩
  have hf : planning.typing.scope_fields p scope ⦃ n => n.val = fieldsIn p scope ⦄ := by
    unfold planning.typing.scope_fields fieldsIn
    step as ⟨o, ho⟩
    rw [← ho]
    cases h : o with
    | none => simp
    | some d =>
      obtain ⟨definition, hd, -⟩ := definitionIn_some (ho.symm.trans h)
      simp only [hd]
      rw [index_usize_eq hd, bind_ok]
      exact field_count_spec (Sized.fields hp hd)
  step with hf as ⟨n, hn⟩
  step with variable_count_spec as ⟨k, hk⟩
  exact ⟨by simp, by simp, ho, hn, hk⟩

/-! ## Paths (3.3) -/

/-- The operand of a projection of a label. -/
def projectedOf (p : Program) (e label : Usize) : Option Usize :=
  (p.terms.val[e.val]?).bind fun node => match node.term with
    | .Project a other _ => if other = label then some a else none
    | _ => none

/-- What is left of a term when labels, the last first, are taken from it. -/
def peel (p : Program) : List Usize → Option Usize → Option Usize
  | [], o => o
  | l :: ls, o => peel p ls (o.bind fun e => projectedOf p e l)

theorem peel_none (p : Program) (ls : List Usize) : peel p ls none = none := by
  induction ls with
  | nil => rfl
  | cons l ls ih => exact ih

/-- The term reads the root of a path. -/
def ReadsRoot (node : Node) : Root → Prop
  | .Own => node.term = .Own
  | .Field l => node.term = .Read l
  | .Variable k => node.term = .Binder k

theorem projectedOf_eq {p : Program} {e label a : Usize} :
    projectedOf p e label = some a ↔ ∃ node ds, p.terms.val[e.val]? = some node ∧
      node.term = .Project a label ds := by
  unfold projectedOf
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨node, hn, h⟩
    refine ⟨node, ?_⟩
    cases ht : node.term with
    | Project b other ds =>
      rw [ht] at h
      simp only at h
      split_ifs at h with hl
      obtain rfl := Option.some.inj h
      exact ⟨ds, hn, hl ▸ rfl⟩
    | _ => simp [ht] at h
  · rintro ⟨node, ds, hn, ht⟩
    exact ⟨node, hn, by simp [ht]⟩

theorem spells_iff {p : Program} {e : Usize} {root : Root} {ls : List Usize} :
    Spells p e root ls ↔ ∃ r node, peel p ls.reverse (some e) = some r ∧
      p.terms.val[r.val]? = some node ∧ ReadsRoot node root := by
  constructor
  · intro h
    induction h with
    | own hn ht => exact ⟨_, _, rfl, hn, ht⟩
    | field hn ht => exact ⟨_, _, rfl, hn, ht⟩
    | «variable» hn ht => exact ⟨_, _, rfl, hn, ht⟩
    | project hn ht _ ih =>
      obtain ⟨r, node, hr, hg, hread⟩ := ih
      refine ⟨r, node, ?_, hg, hread⟩
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, peel,
        Option.bind_some, projectedOf_eq.mpr ⟨_, _, hn, ht⟩]
      exact hr
  · rintro ⟨r, node, hr, hn, hread⟩
    generalize hm : ls.reverse = m at hr
    induction m generalizing ls e with
    | nil =>
      obtain rfl := List.reverse_eq_nil_iff.mp hm
      obtain rfl := Option.some.inj hr
      cases root with
      | Own => exact .own hn hread
      | Field l => exact .field hn hread
      | Variable k => exact .«variable» hn hread
    | cons l m ih =>
      rw [peel, Option.bind_some] at hr
      cases ho : projectedOf p e l with
      | none => rw [ho, peel_none] at hr; simp at hr
      | some a =>
        rw [ho] at hr
        obtain ⟨parent, ds, hg, ht⟩ := projectedOf_eq.mp ho
        have he : ls = m.reverse ++ [l] := by
          rw [← List.reverse_cons, ← hm, List.reverse_reverse]
        rw [he]
        exact .project hg ht (ih (List.reverse_reverse m) hr)

theorem projected_at_spec (p : Program) (e label : Usize) :
    planning.paths.projected_at p e label ⦃ r => r = projectedOf p e label ⦄ := by
  unfold planning.paths.projected_at projectedOf
  simp only
  split_ifs with h
  · have hi : e.val < p.terms.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    rw [index_eq hg, bind_ok, hg, Option.bind_some]
    unfold planning.paths.projected
    cases p.terms.val[e.val].term with
    | Project a other ds =>
      simp only
      split_ifs <;> simp
    | _ => simp
  · have hi : p.terms.val.length ≤ e.val := by scalar_tac
    simp [List.getElem?_eq_none hi]

theorem spell_labels_spec (p : Program) (e : Usize) (labels : Slice Usize) (count : Usize)
    (hc : count.val ≤ labels.val.length) : planning.paths.spell_labels p e labels count
      ⦃ r => r = peel p (labels.val.take count.val).reverse (some e) ⦄ := by
  unfold planning.paths.spell_labels planning.paths.spell_labels_loop
  apply loop.spec_decr_nat (measure := fun (q : planning.paths.Spelling) => q.count.val)
    (inv := fun q => q.count.val ≤ labels.val.length ∧
      peel p (labels.val.take q.count.val).reverse q.term =
        peel p (labels.val.take count.val).reverse (some e))
  · rintro ⟨term, n⟩ ⟨hn, h⟩
    simp only at hn h ⊢
    unfold planning.paths.spell_labels_loop.body
    simp only
    split_ifs with hpos
    · have hs : planning.paths.spell_label p labels ⟨term, n⟩ ⦃ q => q.count.val + 1 = n.val ∧
          ∃ hi : q.count.val < labels.val.length,
          q.term = term.bind fun e => projectedOf p e labels.val[q.count.val] ⦄ := by
        unfold planning.paths.spell_label
        simp only
        step as ⟨i, hi⟩
        step as ⟨l, hl⟩
        have hlt : i.val < labels.val.length := by scalar_tac
        cases term with
        | none =>
          simp only [spec_ok]
          exact ⟨by scalar_tac, hlt, rfl⟩
        | some e =>
          simp only
          step with projected_at_spec as ⟨o, ho⟩
          exact ⟨by scalar_tac, hlt, by rw [ho, hl]; rfl⟩
      step with hs as ⟨q, hq, hlt, ht⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [← h, ← hq, List.take_succ_eq_append_getElem hlt, List.reverse_append,
        List.reverse_singleton, List.singleton_append, peel, ht]
    · have hz : n.val = 0 := by scalar_tac
      rw [hz] at h
      simpa [peel] using h
  · exact ⟨hc, rfl⟩

theorem reads_root_spec (node : Node) (root : Root) :
    planning.paths.reads_root node root ⦃ b => b = true ↔ ReadsRoot node root ⦄ := by
  unfold planning.paths.reads_root planning.paths.is_field_root planning.paths.is_variable_root ReadsRoot
  cases node.term <;> cases root <;> simp [eq_comm]

/-- 3.3: the term spells the path up to a number of its labels. -/
theorem spells_spec (p : Program) (e : Usize) (path : Path) (count : Usize)
    (hc : count.val ≤ path.labels.val.length) : planning.paths.spells p e path count
      ⦃ b => b = true ↔ Spells p e path.root (path.labels.val.take count.val) ⦄ := by
  unfold planning.paths.spells
  have h := spell_labels_spec p e (alloc.vec.Vec.deref path.labels) count (by simpa using hc)
  rw [deref_val] at h
  simp only
  step with h as ⟨o, ho⟩
  rw [spells_iff, ← ho]
  cases o with
  | none => simp
  | some r =>
    refine spec_mono (at_spec p.terms r fun node _ => reads_root_spec node path.root)
      fun b hb => ?_
    rw [hb]
    simp

/-- The last labels of the first are the second. -/
theorem ends_with_spec (a : Slice Usize) (k : Usize) (b : Slice Usize)
    (h : k.val + b.val.length = a.val.length) :
    planning.typing.ends_with a k b ⦃ r => r = true ↔ a.val.drop k.val = b.val ⦄ := by
  unfold planning.typing.ends_with
  refine spec_mono (all_loop_spec (Slice.len b) (planning.typing.same_label_from a k b)
    (P := fun i => a.val[k.val + i]? = b.val[i]?) (fun i hi => ?_)) fun r hr => ?_
  · have hb : i.val < b.val.length := by scalar_tac
    have ha : k.val + i.val < a.val.length := by omega
    unfold planning.typing.same_label_from
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, ← hy]
    simp [hx, hj]
  · rw [hr]
    constructor
    · intro hi
      refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_drop]
      rcases Nat.lt_or_ge i b.val.length with hl | hl
      · exact hi i (by simpa using hl)
      · rw [List.getElem?_eq_none hl, List.getElem?_eq_none (by omega)]
    · intro he i _
      rw [← he, List.getElem?_drop]

/-- The path is the term and then the labels. -/
theorem joins_labels_spec (p : Program) (e : Usize) (labels : Slice Usize) (path : Path) :
    planning.typing.joins_labels p e labels path ⦃ r => r = true ↔ ∃ before,
      path.labels.val = before ++ labels.val ∧ Spells p e path.root before ⦄ := by
  unfold planning.typing.joins_labels
  simp only
  split_ifs with hc
  · have hle : labels.val.length ≤ path.labels.val.length := by scalar_tac
    step as ⟨k, hk⟩
    have hk' : k.val = path.labels.val.length - labels.val.length := by scalar_tac
    have h1 := ends_with_spec (alloc.vec.Vec.deref path.labels) k labels (by simp; omega)
    rw [deref_val] at h1
    refine spec_mono (and_spec h1
      (Q := Spells p e path.root (path.labels.val.take k.val)) fun _ => ?_) fun r hr => ?_
    · step as ⟨n, hn⟩
      have hn' : n.val = k.val := by scalar_tac
      rw [← hn']
      exact spells_spec p e path n (by omega)
    rw [hr]
    constructor
    · rintro ⟨hd, hs⟩
      exact ⟨_, by rw [← hd, List.take_append_drop], hs⟩
    · rintro ⟨before, he, hs⟩
      have hl : k.val = before.length := by rw [hk', he, List.length_append]; omega
      rw [he, hl, List.drop_left, List.take_left]
      exact ⟨rfl, hs⟩
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨before, he, -⟩
    have := congrArg List.length he
    rw [List.length_append] at this
    scalar_tac

/-- The path is the term, then the label and the labels. -/
theorem joins_label_spec (p : Program) (e label : Usize) (labels : Slice Usize) (path : Path) :
    planning.typing.joins_label p e label labels path ⦃ r => r = true ↔ ∃ before,
      path.labels.val = before ++ label :: labels.val ∧ Spells p e path.root before ⦄ := by
  unfold planning.typing.joins_label
  simp only
  split_ifs with hc
  · have hle : labels.val.length < path.labels.val.length := by scalar_tac
    step as ⟨k, hk⟩
    have hk' : k.val = path.labels.val.length - labels.val.length := by scalar_tac
    have h1 := ends_with_spec (alloc.vec.Vec.deref path.labels) k labels (by simp; omega)
    rw [deref_val] at h1
    refine spec_mono (and_spec h1 (Q := path.labels.val[k.val - 1]? = some label ∧
      Spells p e path.root (path.labels.val.take (k.val - 1))) fun _ => ?_) fun r hr => ?_
    · step as ⟨k', hk1⟩
      step as ⟨n, hn⟩
      have hn' : n.val = k.val - 1 := by scalar_tac
      have hi : n.val < path.labels.val.length := by omega
      have hg := List.getElem?_eq_getElem hi
      rw [index_usize_eq hg, bind_ok, ← hn', hg, Option.some.injEq]
      refine guard_spec fun _ => ?_
      step as ⟨k2, hk2⟩
      step as ⟨n2, hn2⟩
      have hn3 : n2.val = n.val := by scalar_tac
      rw [← hn3]
      exact spells_spec p e path n2 (by omega)
    · rw [hr]
      constructor
      · rintro ⟨hd, hg, hs⟩
        refine ⟨_, ?_, hs⟩
        obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp hg
        have hd' : path.labels.val.drop (k.val - 1) = label :: labels.val := by
          rw [List.drop_eq_getElem_cons hi, hx, show k.val - 1 + 1 = k.val by omega, hd]
        rw [← hd', List.take_append_drop]
      · rintro ⟨before, he, hs⟩
        have hl : k.val = before.length + 1 := by
          rw [hk', he, List.length_append, List.length_cons]
          omega
        rw [he, hl, Nat.add_sub_cancel, List.take_left]
        refine ⟨?_, by simp, hs⟩
        rw [List.drop_append]
        simp
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨before, he, -⟩
    have := congrArg List.length he
    rw [List.length_append, List.length_cons] at this
    scalar_tac

/-! ## Projections (6.3) -/

/-- The path is the term and then the path of a definition. -/
theorem joins_spec (p : Program) (e : Usize) {definition : Definition}
    (hd : FieldsSized definition) (inner path : Path) :
    planning.typing.joins p e definition inner path ⦃ r => r = true ↔ ∃ before after,
      joined definition inner = some after ∧ path.labels.val = before ++ after ∧
      Spells p e path.root before ⦄ := by
  unfold planning.typing.joins planning.paths.root_label joined
  cases inner.root with
  | Own =>
    have h := joins_labels_spec p e (alloc.vec.Vec.deref inner.labels) path
    rw [deref_val] at h
    simpa using h
  | Variable k => simp
  | Field l =>
    simp only
    obtain ⟨n, hn, hv⟩ := field_count_eq hd
    rw [hn, bind_ok]
    split_ifs with hl
    · have hl' : l.val < (fields definition).length := by scalar_tac
      have hg := List.getElem?_eq_getElem hl'
      obtain ⟨t, ht, htv⟩ := spec_imp_exists (field_label_spec hg)
      simp only [ht, bind_ok]
      have h := joins_label_spec p e t (alloc.vec.Vec.deref inner.labels) path
      rw [deref_val] at h
      refine spec_mono h fun r hr => ?_
      rw [hr, hg, htv]
      simp
    · have hl' : (fields definition).length ≤ l.val := by scalar_tac
      simp [List.getElem?_eq_none hl']

/-- 6.3: `lift` of an origin. -/
theorem lifted_owned_fits_spec (p : Program) (e : Usize) {definition : Definition}
    (hd : FieldsSized definition) (inner owned : Owned) :
    planning.typing.lifted_owned_fits p e definition inner owned
      ⦃ r => r = true ↔ LiftOwned p e definition inner owned ⦄ := by
  unfold planning.typing.lifted_owned_fits LiftOwned
  cases inner with
  | None => exact owned_fits_spec _ _
  | Several => exact owned_fits_spec _ _
  | By inner =>
    unfold planning.typing.lifted_path_fits
    cases owned with
    | None => simp
    | Several => simp
    | By path =>
      have h1 := is_subset_spec (alloc.vec.Vec.deref inner.definitions)
        (alloc.vec.Vec.deref path.definitions)
      rw [deref_val, deref_val] at h1
      refine spec_mono (and_spec h1 fun _ => joins_spec p e hd inner path) fun r hr => ?_
      rw [hr]
      constructor
      · rintro ⟨hs, before, after, hj, hl, hp⟩
        exact .inr ⟨path, before, after, rfl, hs, hj, hl, hp⟩
      · rintro (h | ⟨path', before, after, h, hs, hj, hl, hp⟩)
        · simp at h
        · injection h with h
          subst h
          exact ⟨hs, before, after, hj, hl, hp⟩

theorem lifted_measure_fits_spec (p : Program) (e : Usize) {definition : Definition}
    (hd : FieldsSized definition) (m : MeasureType) (T : Ty) :
    planning.typing.lifted_measure_fits p e definition m T ⦃ r => r = true ↔ ∃ m',
      measureOf T = some m' ∧ UnitsFit m m' ∧ LiftOwned p e definition m.owned m'.owned ⦄ := by
  unfold planning.typing.lifted_measure_fits
  step as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp
  | some m' =>
    refine spec_mono (and_spec (units_fit_spec m m') fun _ =>
      lifted_owned_fits_spec p e hd m.owned m'.owned) fun r hr => ?_
    simp [hr]

/-- 6.3: `lift_e(T) ≼ T'`. -/
theorem lifted_fits_spec (p : Program) (e : Usize) {definition : Definition}
    (hd : FieldsSized definition) (T T' : Ty) : planning.typing.lifted_fits p e definition T T'
      ⦃ r => r = true ↔ LiftFits p e definition T T' ⦄ := by
  have plain : (do
      let b ← ir.types.fits T T'
      if b = true then do
        let b1 ← ir.types.is_row T'
        ok (decide ¬ b1 = true)
      else ok false) ⦃ r => r = true ↔ Specification.Subtype T T' ∧ Rowless T' ⦄ := by
    refine and_spec (type_fits_spec T T') fun _ => ?_
    step as ⟨b, hb⟩
    cases b <;> simp_all
  have lifted (m : MeasureType) : (do
      let b ← ir.types.list_fits T.list T'.list
      if b = true then do
        let b1 ← ir.types.is_range T.base
        let b2 ← ir.types.is_range T'.base
        if b1 = b2 then planning.typing.lifted_measure_fits p e definition m T' else ok false
      else ok false) ⦃ r => r = true ↔ ListFits T.list T'.list ∧
        ((∃ x, T.base = .Range x) ↔ ∃ x, T'.base = .Range x) ∧ ∃ m', measureOf T' = some m' ∧
          UnitsFit m m' ∧ LiftOwned p e definition m.owned m'.owned ⦄ := by
    refine and_spec (list_fits_spec _ _) fun _ => ?_
    step with is_range_spec T.base as ⟨b1, h1⟩
    step with is_range_spec T'.base as ⟨b2, h2⟩
    refine spec_mono (guard_spec fun _ => lifted_measure_fits_spec p e hd m T') fun r hr => ?_
    rw [hr, ← h1, ← h2, Bool.eq_iff_iff]
  unfold planning.typing.lifted_fits LiftFits
  cases hb : T.base with
  | Measure m =>
    rw [base_measure_eq, bind_ok]
    refine spec_mono (hb ▸ lifted m) fun r hr => ?_
    rw [hr]
    unfold measureOf
    cases T'.base <;> simp
  | Range x =>
    rw [base_measure_eq, bind_ok]
    cases x with
    | Measure m =>
      refine spec_mono (hb ▸ lifted m) fun r hr => ?_
      rw [hr]
      unfold measureOf
      cases T'.base with
      | Range y => cases y <;> simp
      | _ => simp
    | _ => exact plain
  | _ =>
    rw [base_measure_eq, bind_ok]
    exact plain

theorem exists_field_iff {α β : Type} {P : α → Prop} {Q R : α → β → Prop} :
    (∃ a, P a ∧ ∃ b, Q a b ∧ R a b) ↔ ∃ a b, P a ∧ Q a b ∧ R a b := by
  constructor
  · rintro ⟨a, ha, b, hb⟩; exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b, ha, hb⟩; exact ⟨a, ha, b, hb⟩

theorem fields_typed_spec {p : Program} (hp : Sized p) (e : Usize) (ds : Slice Usize)
    (label : Usize) (T : Ty) :
    planning.typing.fields_typed p e ds label T ⦃ b => b = true ↔ ∀ d ∈ ds.val, ∃ definition f,
      p.definitions.val[d.val]? = some definition ∧ fieldOf definition label = some f ∧
      LiftFits p e definition f.2.1 T ⦄ := by
  unfold planning.typing.fields_typed
  simp only [← exists_field_iff]
  refine each_spec ds _ (fun d _ => at_spec p.definitions d fun definition hd =>
      label_check_spec (Sized.fields hp hd) label fun l g hg => ?_)
  step with field_type_spec hg as ⟨t, ht⟩
  rw [← ht]
  exact lifted_fits_spec p e (Sized.fields hp hd) t T

/-! ## Owners and units (6.3) -/

/-- 6.3: the term is an instance that the path evaluates to. -/
theorem owner_spells_spec (p : Program) (e : Usize) (path : Path) :
    planning.paths.owner_spells p e path ⦃ b => b = true ↔ OwnerSpells p e path ⦄ := by
  refine spec_mono (at_spec p.terms e fun node _ =>
    and_spec (is_instance_of_spec node.ty path.definitions) fun _ =>
      spells_spec p e path (alloc.vec.Vec.len path.labels) (by simp)) fun b hb => ?_
  rw [hb, OwnerSpells]
  simp only [alloc.vec.Vec.len_val, List.take_length]
  constructor
  · rintro ⟨node, hn, h1, h2⟩; exact ⟨⟨node, hn, h1⟩, h2⟩
  · rintro ⟨⟨node, hn, h1⟩, h2⟩; exact ⟨node, hn, h1, h2⟩

theorem is_several_spec (a : Owned) : planning.paths.is_several a ⦃ r => r = true ↔ a = .Several ⦄ := by
  cases a <;> simp [planning.paths.is_several]

theorem is_origin_of_spec (p : Program) (e : Usize) (owned : Owned) :
    planning.paths.is_origin_of p e owned ⦃ b => b = true ↔ OriginOf p (some e) owned ⦄ := by
  unfold planning.paths.is_origin_of OriginOf
  cases owned with
  | By path =>
    refine spec_mono (owner_spells_spec p e path) fun b hb => ?_
    rw [hb]
    simp
  | _ => simp

/-- 6.3: the origin of an owner. -/
theorem is_origin_spec (p : Program) (owner : Option Usize) (owned : Owned) :
    planning.paths.is_origin p owner owned ⦃ b => b = true ↔ OriginOf p owner owned ⦄ := by
  unfold planning.paths.is_origin
  cases owner with
  | none => exact or_spec (is_unowned_spec owned) fun _ => is_several_spec owned
  | some e => exact is_origin_of_spec p e owned

/-- 6.3: values of the type are written and read in the unit. -/
theorem is_unit_of_spec (p : Program) (m : MeasureType) (u : Usize) :
    planning.operands.is_unit_of p m u ⦃ b => b = true ↔ UnitOfType p m u ⦄ := by
  have h1 := is_among_spec (alloc.vec.Vec.deref m.units) u
  rw [deref_val] at h1
  refine spec_mono (guard_spec (Q := u ∈ m.units.val ∧
    (IsBy m.owned ∨ IsLiteralUnit p m.family u)) fun hf => and_spec h1 fun _ =>
      or_spec (is_by_spec m.owned) fun _ => ?_) fun b hb => ?_
  · have hi : m.family.val < p.families.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    rw [index_eq hg, bind_ok, isLiteralUnit_iff hg]
    exact is_literal_unit_spec _ u
  · rw [hb, UnitOfType]
    simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val]
    exact and_left_comm

/-- What is checked of the measure type of a type. -/
theorem measure_check_spec (T : Ty) {f : MeasureType → Result Bool} {P : MeasureType → Prop}
    (hf : ∀ m, f m ⦃ b => b = true ↔ P m ⦄) :
    (do
      let o ← ir.types.measure_of T
      match o with
      | none => ok false
      | some m => f m) ⦃ b => b = true ↔ ∃ m, IsMeasure T m ∧ P m ⦄ := by
  step with measure_of_spec as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨m, hm, -⟩
    simpa using (ho m).mpr hm
  | some m =>
    refine spec_mono (hf m) fun b hb => ?_
    rw [hb]
    constructor
    · exact fun h => ⟨m, (ho m).mp rfl, h⟩
    · rintro ⟨n, hn, h⟩
      rwa [Option.some.inj ((ho n).mpr hn)]

/-- What is checked of the measure type of a term. -/
theorem operand_check_spec (p : Program) (e : Usize) {f : MeasureType → Result Bool}
    {P : MeasureType → Prop} (hf : ∀ m, f m ⦃ b => b = true ↔ P m ⦄) :
    (do
      let o ← planning.operands.operand_measure p e
      match o with
      | none => ok false
      | some m => f m) ⦃ b => b = true ↔ HasMeasure p e P ⦄ := by
  unfold planning.operands.operand_measure HasMeasure
  simp only
  split_ifs with h
  · have hi : e.val < p.terms.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    rw [index_eq hg, bind_ok]
    refine spec_mono (measure_check_spec _ hf) fun b hb => ?_
    rw [hb, hg]
    simp
  · have hi : p.terms.val.length ≤ e.val := by scalar_tac
    simp [List.getElem?_eq_none hi]

/-- 6.3: a measure literal. -/
theorem quantity_typed_spec (p : Program) (q : Quantity) (T : Ty) :
    planning.operands.quantity_typed p q T ⦃ b => b = true ↔ ∃ m, IsMeasure T m ∧ Exact q.number ∧
      m.family = q.family ∧ UnitOfType p m q.unit ∧ OriginOf p q.owner m.owned ⦄ :=
  measure_check_spec T fun m => and_spec (is_exact_spec q.number) fun _ =>
    guard_spec fun _ => and_spec (is_unit_of_spec p m q.unit) fun _ =>
      is_origin_spec p q.owner m.owned

/-- 6.3: a magnitude in a unit. -/
theorem magnitude_typed_spec (p : Program) (x : Magnitude) (T : Ty) :
    planning.operands.magnitude_typed p x T ⦃ b => b = true ↔ kindOfType T = some .Number ∧
      HasMeasure p x.measure fun m => m.family = x.family ∧ UnitOfType p m x.unit ⦄ := by
  unfold planning.operands.magnitude_typed HasMeasure
  simp only
  split_ifs with h
  · have hi : x.measure.val < p.terms.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    refine and_spec (is_spec T _) fun _ => ?_
    rw [index_eq hg, bind_ok]
    refine spec_mono (measure_check_spec _ fun m => guard_spec (c := m.family = x.family)
      fun _ => is_unit_of_spec p m x.unit) fun b hb => ?_
    rw [hb, hg]
    simp
  · have hi : p.terms.val.length ≤ x.measure.val := by scalar_tac
    simp [List.getElem?_eq_none hi]

/-! ## Primitives on measures (6.3) -/

theorem is_scaling_spec (op : Operator) :
    planning.operands.is_scaling op ⦃ b => b = true ↔ Scaling op ⦄ := by
  cases op <;> simp [planning.operands.is_scaling, Scaling]

/-- 4.2: two measure types have a unit to meet at. -/
theorem measures_meet_spec (p : Program) (a b : MeasureType) :
    planning.operands.measures_meet p a b ⦃ r => r = true ↔ Meet p a b ⦄ := by
  refine spec_mono (guard_spec (c := a.family = b.family) fun _ => guard_spec
    (Q := ∃ u ∈ a.units.val, u ∈ b.units.val ∧
      ((IsBy a.owned ∧ IsBy b.owned) ∨ IsLiteralUnit p a.family u)) fun hf => ?_) fun r hr => ?_
  · have hi : a.family.val < p.families.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    rw [index_eq hg, bind_ok]
    unfold planning.operands.share_unit
    refine some_vec_spec a.units (fun u => do
        let r ← ir.types.is_among (alloc.vec.Vec.deref b.units) u
        if r = true then do
          let r1 ← ir.types.is_by a.owned
          if r1 = true then do
            let r2 ← ir.types.is_by b.owned
            if r2 = true then ok true
            else ir.types.is_literal_unit p.families.val[a.family.val] u
          else ir.types.is_literal_unit p.families.val[a.family.val] u
        else ok false) (fun u _ => ?_)
    have h1 := is_among_spec (alloc.vec.Vec.deref b.units) u
    rw [deref_val] at h1
    refine and_spec h1 fun _ => ?_
    have h2 := is_literal_unit_spec p.families.val[a.family.val] u
    rw [← isLiteralUnit_iff hg] at h2
    step as ⟨c, hc⟩
    split_ifs with hca
    · refine spec_mono (or_spec (is_by_spec b.owned) fun _ => h2) fun r hr => ?_
      rw [hr]
      simp [hc.mp hca]
    · have hn : ¬ IsBy a.owned := fun hn => hca (hc.mpr hn)
      refine spec_mono h2 fun r hr => ?_
      rw [hr]
      simp [hn]
  · rw [hr, Meet]
    simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val]

/-- The two operands, when there are two. -/
theorem pair_iff {es : List Usize} {P : Usize → Usize → Prop} {x y : Usize} (h : es = [x, y]) :
    (∃ a b, es = [a, b] ∧ P a b) ↔ P x y := by
  subst h
  constructor
  · rintro ⟨a, b, he, hp⟩
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hp
  · exact fun hp => ⟨x, y, rfl, hp⟩

/-- What is checked of two operands. -/
theorem pair_spec (es : Slice Usize) {f : Result Bool} {P : Usize → Usize → Prop}
    (hf : ∀ a b, es.val = [a, b] → f ⦃ r => r = true ↔ P a b ⦄) :
    (if Slice.len es = 2#usize then f else ok false)
      ⦃ r => r = true ↔ ∃ a b, es.val = [a, b] ∧ P a b ⦄ := by
  split_ifs with h
  · have hl : es.val.length = 2 := by scalar_tac
    obtain ⟨a, b, ha⟩ := List.length_eq_two.mp hl
    refine spec_mono (hf a b ha) fun r hr => ?_
    rw [hr, pair_iff ha]
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨a, b, ha, -⟩
    have : es.val.length = 2 := by rw [ha]; rfl
    scalar_tac

theorem index_first {es : Slice Usize} {a b : Usize} (h : es.val = [a, b]) :
    Slice.index_usize es 0#usize = ok a := by
  have hs : Slice.index_usize es 0#usize ⦃ x => x = a ⦄ := by
    step as ⟨x, hx⟩
    simpa [h] using hx
  obtain ⟨x, hx, rfl⟩ := spec_imp_exists hs
  exact hx

theorem index_second {es : Slice Usize} {a b : Usize} (h : es.val = [a, b]) :
    Slice.index_usize es 1#usize = ok b := by
  have hs : Slice.index_usize es 1#usize ⦃ x => x = b ⦄ := by
    step as ⟨x, hx⟩
    simpa [h] using hx
  obtain ⟨x, hx, rfl⟩ := spec_imp_exists hs
  exact hx

/-- 6.3: a comparison of measures. -/
theorem comparison_typed_spec (p : Program) (es : Slice Usize) (T : Ty) :
    planning.operands.comparison_typed p es T ⦃ r => r = true ↔ ∃ a b, es.val = [a, b] ∧
      kindOfType T = some .Boolean ∧
      HasMeasure p a fun m => HasMeasure p b fun n => Meet p m n ⦄ := by
  refine pair_spec es fun a b ha => ?_
  simp only [index_first ha, index_second ha, bind_ok]
  split_ifs with h1 h2
  · have hi : a.val < p.terms.val.length := by scalar_tac
    have hj : b.val < p.terms.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    have hk := List.getElem?_eq_getElem hj
    refine and_spec (is_spec T _) fun _ => ?_
    rw [index_eq hg, bind_ok, index_eq hk, bind_ok]
    unfold planning.operands.types_meet planning.operands.meets_measure
    refine spec_mono (measure_check_spec _ fun m => measure_check_spec _ fun n =>
      measures_meet_spec p m n) fun r hr => ?_
    rw [hr]
    simp [HasMeasure, hg, hk]
  · have hj : p.terms.val.length ≤ b.val := by scalar_tac
    simp [HasMeasure, List.getElem?_eq_none hj]
  · have hi : p.terms.val.length ≤ a.val := by scalar_tac
    simp [HasMeasure, List.getElem?_eq_none hi]

open Classical in
/-- The kind of the base of the values of a term, when it has one. -/
noncomputable def baseKindAt (p : Program) (e : Usize) : Option Kind :=
  if HasMeasure p e fun _ => True then some .Number else kindAt p e

theorem hasBase_iff {p : Program} {e : Usize} {k : Kind} :
    HasBase p e k ↔ baseKindAt p e = some k := by
  unfold HasBase baseKindAt
  split_ifs with h
  · simp only [h, and_true, Option.some.injEq]
    constructor
    · rintro (hk | rfl)
      · obtain ⟨node, m, hn, ⟨-, hb⟩, -⟩ := h
        obtain ⟨node', hn', hk⟩ := hk
        rw [hn] at hn'
        obtain rfl := Option.some.inj hn'
        simp [kindOfType, hb, baseKind] at hk
      · rfl
    · exact fun hk => .inr hk.symm
  · simp [h, hasKind_iff]

theorem operand_base_spec (p : Program) (e : Usize) :
    planning.operands.operand_base p e ⦃ r => r = baseKindAt p e ⦄ := by
  unfold planning.operands.operand_base baseKindAt HasMeasure kindAt
  simp only
  split_ifs with h hm hm
  · have hi : e.val < p.terms.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    rw [index_eq hg, bind_ok]
    unfold planning.operands.base_kind_of
    step with measure_of_spec as ⟨o, ho⟩
    obtain ⟨node, m, hn, hm, -⟩ := hm
    rw [hg] at hn
    obtain rfl := Option.some.inj hn
    rw [(ho m).mpr hm]
    simp
  · have hi : e.val < p.terms.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    rw [index_eq hg, bind_ok, hg]
    unfold planning.operands.base_kind_of
    step with measure_of_spec as ⟨o, ho⟩
    cases o with
    | none => simp
    | some m => exact absurd ⟨_, m, hg, (ho m).mp rfl, trivial⟩ hm
  · have hi : p.terms.val.length ≤ e.val := by scalar_tac
    simp [List.getElem?_eq_none hi] at hm
  · have hi : p.terms.val.length ≤ e.val := by scalar_tac
    simp [List.getElem?_eq_none hi]

theorem is_number_spec (o : Option Kind) :
    planning.operands.is_number o ⦃ b => b = true ↔ o = some .Number ⦄ := by
  unfold planning.operands.is_number
  cases o <;> simp

/-- The operator takes the base kinds of the operands to a number. -/
theorem scales_to_number_spec (p : Program) (op : Operator) (a b : Usize) :
    planning.operands.scales_to_number p op a b ⦃ r => r = true ↔ ∃ k l, HasBase p a k ∧ HasBase p b l ∧
      Row op [k, l] .Number ⦄ := by
  unfold planning.operands.scales_to_number
  simp only [hasBase_iff, row_iff]
  step with operand_base_spec p a as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp
  | some k =>
    simp only
    step with operand_base_spec p b as ⟨o', ho'⟩
    rw [← ho']
    cases o' with
    | none => simp
    | some l =>
      simp only [lift, bind_ok]
      step with row_spec as ⟨o1, ho1⟩
      refine spec_mono (is_number_spec o1) fun r hr => ?_
      rw [hr, ho1]
      simp

theorem scalesToNumber_iff {p : Program} {op : Operator} {es : List Usize} :
    ScalesToNumber p op es ↔ ∃ a b, es = [a, b] ∧ ∃ k l, HasBase p a k ∧ HasBase p b l ∧
      Row op [k, l] .Number := by
  unfold ScalesToNumber
  constructor
  · rintro ⟨a, b, k, l, he, h⟩; exact ⟨a, b, he, k, l, h⟩
  · rintro ⟨a, b, he, k, l, h⟩; exact ⟨a, b, k, l, he, h⟩

/-- 6.3: a product or a quotient of measures and numbers, as a number. -/
theorem scaling_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (T : Ty) :
    planning.operands.scaling_typed p op es T ⦃ r => r = true ↔ kindOfType T = some .Number ∧
      ScalesToNumber p op es.val ⦄ := by
  refine spec_mono (pair_spec es (P := fun a b => kindOfType T = some .Number ∧ ∃ k l,
    HasBase p a k ∧ HasBase p b l ∧ Row op [k, l] .Number) fun a b ha => ?_) fun r hr => ?_
  · refine and_spec (is_spec T _) fun _ => ?_
    rw [index_first ha, bind_ok, index_second ha, bind_ok]
    exact scales_to_number_spec p op a b
  · rw [hr, scalesToNumber_iff]
    constructor
    · rintro ⟨a, b, he, hk, h⟩; exact ⟨hk, a, b, he, h⟩
    · rintro ⟨hk, a, b, he, h⟩; exact ⟨a, b, he, hk, h⟩

/-- 6.3: a primitive on measures whose result is none. -/
theorem measures_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (T : Ty) :
    planning.operands.measures_typed p op es T ⦃ r => r = true ↔ MeasuresTyped p op es.val T ⦄ := by
  unfold planning.operands.measures_typed MeasuresTyped
  step with is_comparison_spec as ⟨c, hc⟩
  split_ifs with h
  · have hop := hc.mp h
    have hs : ¬ Scaling op := by
      intro hs
      unfold Scaling at hs
      unfold Comparison at hop
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hop
      rcases hs with rfl | rfl | rfl <;> simp at hop
    refine spec_mono (comparison_typed_spec p es T) fun r hr => ?_
    rw [hr]
    simp only [hop, hs, true_and, false_and, or_false]
    constructor
    · rintro ⟨a, b, he, hk, h⟩; exact ⟨hk, a, b, he, h⟩
    · rintro ⟨hk, a, b, he, h⟩; exact ⟨a, b, he, hk, h⟩
  · have hop : ¬ Comparison op := fun hop => h (hc.mpr hop)
    simp only [hop, false_and, false_or]
    exact and_spec (is_scaling_spec op) fun _ => scaling_typed_spec p op es T

theorem plain_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (T : Ty) :
    planning.operands.plain_typed p op es T ⦃ b => b = true ↔
      (∃ ks k, List.Forall₂ (HasKind p) es.val ks ∧ Row op ks k ∧ kindOfType T = some k) ∨
        MeasuresTyped p op es.val T ⦄ :=
  or_spec (table_typed_spec p op es T) fun _ => measures_typed_spec p op es T

end Lemma.Proofs
