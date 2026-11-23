import LemmaVerified.Checking

/-! The types of terms (6.3), with those of measures (`core/src/checking.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open programs Rules

/-- What a type is well formed in, in a scope. -/
theorem type_within_spec {p : Program} (hp : Sized p) (scope : Usize) :
    checking.within p scope ⦃ w => IsWithin p scope w ⦄ := by
  unfold checking.within
  simp only
  step as ⟨o, ho⟩
  have hf : checking.scope_fields p scope ⦃ n => n.val = fieldsIn p scope ⦄ := by
    unfold checking.scope_fields fieldsIn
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
    checking.projected_at p e label ⦃ r => r = projectedOf p e label ⦄ := by
  unfold checking.projected_at projectedOf
  simp only
  split_ifs with h
  · have hi : e.val < p.terms.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    rw [index_eq hg, bind_ok, hg, Option.bind_some]
    unfold checking.projected
    cases p.terms.val[e.val].term with
    | Project a other ds =>
      simp only
      split_ifs <;> simp
    | _ => simp
  · have hi : p.terms.val.length ≤ e.val := by scalar_tac
    simp [List.getElem?_eq_none hi]

theorem spell_labels_spec (p : Program) (e : Usize) (labels : Slice Usize) (count : Usize)
    (hc : count.val ≤ labels.val.length) : checking.spell_labels p e labels count
      ⦃ r => r = peel p (labels.val.take count.val).reverse (some e) ⦄ := by
  unfold checking.spell_labels checking.spell_labels_loop
  apply loop.spec_decr_nat (measure := fun (q : checking.Spelling) => q.count.val)
    (inv := fun q => q.count.val ≤ labels.val.length ∧
      peel p (labels.val.take q.count.val).reverse q.term =
        peel p (labels.val.take count.val).reverse (some e))
  · rintro ⟨term, n⟩ ⟨hn, h⟩
    simp only at hn h ⊢
    unfold checking.spell_labels_loop.body
    simp only
    split_ifs with hpos
    · have hs : checking.spell_label p labels ⟨term, n⟩ ⦃ q => q.count.val + 1 = n.val ∧
          ∃ hi : q.count.val < labels.val.length,
          q.term = term.bind fun e => projectedOf p e labels.val[q.count.val] ⦄ := by
        unfold checking.spell_label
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
    checking.reads_root node root ⦃ b => b = true ↔ ReadsRoot node root ⦄ := by
  unfold checking.reads_root checking.is_field_root checking.is_variable_root ReadsRoot
  cases node.term <;> cases root <;> simp [eq_comm]

/-- 3.3: the term spells the path up to a number of its labels. -/
theorem spells_spec (p : Program) (e : Usize) (path : Path) (count : Usize)
    (hc : count.val ≤ path.labels.val.length) : checking.spells p e path count
      ⦃ b => b = true ↔ Spells p e path.root (path.labels.val.take count.val) ⦄ := by
  unfold checking.spells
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
    checking.ends_with a k b ⦃ r => r = true ↔ a.val.drop k.val = b.val ⦄ := by
  unfold checking.ends_with checking.ends_with_loop
  refine spec_mono (all_loop_spec (Slice.len b) (checking.same_label_from a k b)
    (P := fun i => a.val[k.val + i]? = b.val[i]?) (fun i hi => ?_)
    (checking.ends_with_loop.body a k b) fun _ _ => rfl) fun r hr => ?_
  · have hb : i.val < b.val.length := by scalar_tac
    have ha : k.val + i.val < a.val.length := by omega
    unfold checking.same_label_from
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
    checking.joins_labels p e labels path ⦃ r => r = true ↔ ∃ before,
      path.labels.val = before ++ labels.val ∧ Spells p e path.root before ⦄ := by
  unfold checking.joins_labels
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
    checking.joins_label p e label labels path ⦃ r => r = true ↔ ∃ before,
      path.labels.val = before ++ label :: labels.val ∧ Spells p e path.root before ⦄ := by
  unfold checking.joins_label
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
    checking.joins p e definition inner path ⦃ r => r = true ↔ ∃ before after,
      joined definition inner = some after ∧ path.labels.val = before ++ after ∧
      Spells p e path.root before ⦄ := by
  unfold checking.joins checking.root_label joined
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
    checking.lifted_owned_fits p e definition inner owned
      ⦃ r => r = true ↔ LiftOwned p e definition inner owned ⦄ := by
  unfold checking.lifted_owned_fits LiftOwned
  cases inner with
  | None => exact owned_fits_spec _ _
  | Several => exact owned_fits_spec _ _
  | By inner =>
    unfold checking.lifted_path_fits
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

theorem measureOf_iff {T : Ty} {m : MeasureType} : measureOf T = some m ↔ T.base = .Measure m := by
  unfold measureOf
  cases T.base <;> simp

/-- 6.3: `lift_e(T) ≼ T'`. -/
theorem lifted_fits_spec (p : Program) (e : Usize) {definition : Definition}
    (hd : FieldsSized definition) (T T' : Ty) : checking.lifted_fits p e definition T T'
      ⦃ r => r = true ↔ LiftFits p e definition T T' ⦄ := by
  unfold checking.lifted_fits LiftFits
  cases hb : T.base with
  | Measure m =>
    simp only [types.base_measure, bind_ok]
    refine and_spec (list_fits_spec _ _) fun _ => ?_
    unfold checking.lifted_measure_fits
    cases hb' : T'.base with
    | Measure m' =>
      simp only [types.base_measure, bind_ok]
      refine spec_mono (and_spec (units_fit_spec m m') fun _ =>
        lifted_owned_fits_spec p e hd m.owned m'.owned) fun r hr => ?_
      rw [hr]
      simp
    | _ => simp [types.base_measure]
  | _ =>
    simp only [types.base_measure, bind_ok]
    refine and_spec (type_fits_spec T T') fun _ => ?_
    step as ⟨b, hb⟩
    cases b <;> simp_all

theorem exists_field_iff {α β : Type} {P : α → Prop} {Q R : α → β → Prop} :
    (∃ a, P a ∧ ∃ b, Q a b ∧ R a b) ↔ ∃ a b, P a ∧ Q a b ∧ R a b := by
  constructor
  · rintro ⟨a, ha, b, hb⟩; exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b, ha, hb⟩; exact ⟨a, ha, b, hb⟩

theorem fields_typed_spec {p : Program} (hp : Sized p) (e : Usize) (ds : Slice Usize)
    (label : Usize) (T : Ty) :
    checking.fields_typed p e ds label T ⦃ b => b = true ↔ ∀ d ∈ ds.val, ∃ definition f,
      p.definitions.val[d.val]? = some definition ∧ fieldOf definition label = some f ∧
      LiftFits p e definition f.2.1 T ⦄ := by
  unfold checking.fields_typed checking.fields_typed_loop
  simp only [← exists_field_iff]
  refine each_spec ds _ (fun d _ => at_spec p.definitions d fun definition hd =>
      label_check_spec (Sized.fields hp hd) label fun l g hg => ?_)
    (checking.field_typed p e ds label T) (fun _ => rfl)
    (checking.fields_typed_loop.body p e ds label T) fun _ _ => rfl
  step with field_type_spec hg as ⟨t, ht⟩
  rw [← ht]
  exact lifted_fits_spec p e (Sized.fields hp hd) t T

/-! ## Owners and units (6.3) -/

/-- 6.3: the term is an instance that the path evaluates to. -/
theorem owner_spells_spec (p : Program) (e : Usize) (path : Path) :
    checking.owner_spells p e path ⦃ b => b = true ↔ OwnerSpells p e path ⦄ := by
  refine spec_mono (at_spec p.terms e fun node _ =>
    and_spec (is_instance_of_spec node.ty path.definitions) fun _ =>
      spells_spec p e path (alloc.vec.Vec.len path.labels) (by simp)) fun b hb => ?_
  rw [hb, OwnerSpells]
  simp only [alloc.vec.Vec.len_val, List.take_length]
  constructor
  · rintro ⟨node, hn, h1, h2⟩; exact ⟨⟨node, hn, h1⟩, h2⟩
  · rintro ⟨⟨node, hn, h1⟩, h2⟩; exact ⟨node, hn, h1, h2⟩

theorem is_several_spec (a : Owned) : checking.is_several a ⦃ r => r = true ↔ a = .Several ⦄ := by
  cases a <;> simp [checking.is_several]

theorem is_origin_of_spec (p : Program) (e : Usize) (owned : Owned) :
    checking.is_origin_of p e owned ⦃ b => b = true ↔ OriginOf p (some e) owned ⦄ := by
  unfold checking.is_origin_of OriginOf
  cases owned with
  | By path =>
    refine spec_mono (owner_spells_spec p e path) fun b hb => ?_
    rw [hb]
    simp
  | _ => simp

/-- 6.3: the origin of an owner. -/
theorem is_origin_spec (p : Program) (owner : Option Usize) (owned : Owned) :
    checking.is_origin p owner owned ⦃ b => b = true ↔ OriginOf p owner owned ⦄ := by
  unfold checking.is_origin
  cases owner with
  | none => exact or_spec (is_unowned_spec owned) fun _ => is_several_spec owned
  | some e => exact is_origin_of_spec p e owned

/-- 6.3: values of the type are written and read in the unit. -/
theorem is_unit_of_spec (p : Program) (m : MeasureType) (u : Usize) :
    checking.is_unit_of p m u ⦃ b => b = true ↔ UnitOfType p m u ⦄ := by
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
      let o ← types.measure_of T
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
      let o ← checking.operand_measure p e
      match o with
      | none => ok false
      | some m => f m) ⦃ b => b = true ↔ HasMeasure p e P ⦄ := by
  unfold checking.operand_measure HasMeasure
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
    checking.quantity_typed p q T ⦃ b => b = true ↔ ∃ m, IsMeasure T m ∧ Exact q.number ∧
      m.family = q.family ∧ UnitOfType p m q.unit ∧ OriginOf p q.owner m.owned ⦄ :=
  measure_check_spec T fun m => and_spec (is_exact_spec q.number) fun _ =>
    guard_spec fun _ => and_spec (is_unit_of_spec p m q.unit) fun _ =>
      is_origin_spec p q.owner m.owned

/-- 6.3: a magnitude in a unit. -/
theorem magnitude_typed_spec (p : Program) (x : Magnitude) (T : Ty) :
    checking.magnitude_typed p x T ⦃ b => b = true ↔ kindOfType T = some .Number ∧
      HasMeasure p x.measure fun m => m.family = x.family ∧ UnitOfType p m x.unit ⦄ := by
  unfold checking.magnitude_typed HasMeasure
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

theorem is_comparison_spec (op : Operator) :
    checking.is_comparison op ⦃ b => b = true ↔ Comparison op ⦄ := by
  cases op <;> simp [checking.is_comparison, Comparison]

theorem is_scaling_spec (op : Operator) :
    checking.is_scaling op ⦃ b => b = true ↔ Scaling op ⦄ := by
  cases op <;> simp [checking.is_scaling, Scaling]

/-- 4.2: two measure types have a unit to meet at. -/
theorem measures_meet_spec (p : Program) (a b : MeasureType) :
    checking.measures_meet p a b ⦃ r => r = true ↔ Meet p a b ⦄ := by
  refine spec_mono (guard_spec (c := a.family = b.family) fun _ => guard_spec
    (Q := ∃ u ∈ a.units.val, u ∈ b.units.val ∧
      ((IsBy a.owned ∧ IsBy b.owned) ∨ IsLiteralUnit p a.family u)) fun hf => ?_) fun r hr => ?_
  · have hi : a.family.val < p.families.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    rw [index_eq hg, bind_ok]
    unfold checking.share_unit checking.share_unit_loop
    refine some_vec_spec a.units (fun u => do
        let r ← types.is_among (alloc.vec.Vec.deref b.units) u
        if r = true then do
          let r1 ← types.is_by a.owned
          if r1 = true then do
            let r2 ← types.is_by b.owned
            if r2 = true then ok true
            else types.is_literal_unit p.families.val[a.family.val] u
          else types.is_literal_unit p.families.val[a.family.val] u
        else ok false) (fun u _ => ?_) (checking.is_shared _ a b) (fun _ => rfl)
      (checking.share_unit_loop.body _ a b) fun _ _ => rfl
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
    checking.comparison_typed p es T ⦃ r => r = true ↔ ∃ a b, es.val = [a, b] ∧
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
    unfold checking.types_meet checking.meets_measure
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
    checking.operand_base p e ⦃ r => r = baseKindAt p e ⦄ := by
  unfold checking.operand_base baseKindAt HasMeasure kindAt
  simp only
  split_ifs with h hm hm
  · have hi : e.val < p.terms.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    rw [index_eq hg, bind_ok]
    unfold checking.base_kind_of
    step with measure_of_spec as ⟨o, ho⟩
    obtain ⟨node, m, hn, hm, -⟩ := hm
    rw [hg] at hn
    obtain rfl := Option.some.inj hn
    rw [(ho m).mpr hm]
    simp
  · have hi : e.val < p.terms.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    rw [index_eq hg, bind_ok, hg]
    unfold checking.base_kind_of
    step with measure_of_spec as ⟨o, ho⟩
    cases o with
    | none => simp
    | some m => exact absurd ⟨_, m, hg, (ho m).mp rfl, trivial⟩ hm
  · have hi : p.terms.val.length ≤ e.val := by scalar_tac
    simp [List.getElem?_eq_none hi] at hm
  · have hi : p.terms.val.length ≤ e.val := by scalar_tac
    simp [List.getElem?_eq_none hi]

theorem is_number_spec (o : Option Kind) :
    checking.is_number o ⦃ b => b = true ↔ o = some .Number ⦄ := by
  unfold checking.is_number
  cases o <;> simp

/-- The operator takes the base kinds of the operands to a number. -/
theorem scales_to_number_spec (p : Program) (op : Operator) (a b : Usize) :
    checking.scales_to_number p op a b ⦃ r => r = true ↔ ∃ k l, HasBase p a k ∧ HasBase p b l ∧
      Row op [k, l] .Number ⦄ := by
  unfold checking.scales_to_number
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
    checking.scaling_typed p op es T ⦃ r => r = true ↔ kindOfType T = some .Number ∧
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
    checking.measures_typed p op es T ⦃ r => r = true ↔ MeasuresTyped p op es.val T ⦄ := by
  unfold checking.measures_typed MeasuresTyped
  step with is_comparison_spec as ⟨c, hc⟩
  split_ifs with h
  · have hop := hc.mp h
    have hs : ¬ Scaling op := by
      intro hs
      unfold Scaling at hs
      unfold Comparison at hop
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hop
      rcases hs with rfl | rfl <;> simp at hop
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
    checking.plain_typed p op es T ⦃ b => b = true ↔
      (∃ ks k, List.Forall₂ (HasKind p) es.val ks ∧ Row op ks k ∧ kindOfType T = some k) ∨
        MeasuresTyped p op es.val T ⦄ :=
  or_spec (table_typed_spec p op es T) fun _ => measures_typed_spec p op es T

/-- 6.3, primitive, `++` and `top`. -/
theorem primitive_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (T : Ty) :
    checking.primitive_typed p op es T ⦃ b => b = true ↔ PrimitiveTyped p op es.val T ⦄ := by
  unfold checking.primitive_typed
  cases op with
  | Append => exact append_typed_spec p es T
  | Top => exact top_typed_spec p es T
  | _ => exact plain_typed_spec p _ es T

/-! ## Primitives whose results are measures (6.3) -/

theorem forall_operands_spec (p : Program) (es : Slice Usize) {g : MeasureType → Result Bool}
    {P : MeasureType → Prop} (hg : ∀ m, g m ⦃ b => b = true ↔ P m ⦄) (f : Usize → Result Bool)
    (hf : ∀ i, f i = do
      let e ← Slice.index_usize es i
      let o ← checking.operand_measure p e
      match o with
      | none => ok false
      | some m => g m)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ all i, body all i =
      if i < Slice.len es then
        if all = true then do
          let all1 ← f i
          let i1 ← i + 1#usize
          ok (cont (all1, i1))
        else ok (done all)
      else ok (done all)) :
    loop (fun x => match x with | (all, i) => body all i) (true, 0#usize)
      ⦃ r => r = true ↔ ∀ e ∈ es.val, HasMeasure p e P ⦄ :=
  each_spec es (fun e => do
    let o ← checking.operand_measure p e
    match o with
    | none => ok false
    | some m => g m) (fun e _ => operand_check_spec p e hg) f hf body hbody

theorem all_keep_spec (p : Program) (es : Slice Usize) (m : MeasureType) :
    checking.all_keep p es m ⦃ b => b = true ↔ ∀ e ∈ es.val, HasMeasure p e fun a =>
      UnitsFit a m ∧ (a.owned = .None ∨ OwnedFits a.owned m.owned) ⦄ := by
  unfold checking.all_keep checking.all_keep_loop
  exact forall_operands_spec p es (fun a => and_spec (units_fit_spec a m) fun _ =>
      is_owned_as_spec a.owned m.owned)
    (checking.keeps_at p es m) (fun _ => rfl) (checking.all_keep_loop.body p es m) fun _ _ => rfl

theorem all_units_kept_spec (p : Program) (es : Slice Usize) (m : MeasureType) :
    checking.all_units_kept p es m ⦃ b => b = true ↔ ∀ e ∈ es.val, HasMeasure p e fun a =>
      UnitsFit a m ⦄ := by
  unfold checking.all_units_kept checking.all_units_kept_loop
  exact forall_operands_spec p es (fun a => units_fit_spec a m)
    (checking.units_kept p es m) (fun _ => rfl)
    (checking.all_units_kept_loop.body p es m) fun _ _ => rfl

theorem is_kept_spec (p : Program) (e : Usize) (m : MeasureType) :
    checking.is_kept p e m ⦃ b => b = true ↔ HasMeasure p e fun a => MeasureFits a m ⦄ :=
  operand_check_spec p e fun a => measure_fits_spec a m

theorem is_of_family_spec (op : Operator) (n : Usize) :
    checking.is_of_family op n ⦃ b => b = true ↔ OfFamily op n.val ⦄ := by
  have h1 : n = 1#usize ↔ n.val = 1 := by scalar_tac
  have h2 : n = 2#usize ↔ n.val = 2 := by scalar_tac
  unfold checking.is_of_family OfFamily checking.is_additive checking.is_rounding
  simp only [h1, h2]
  cases op <;> simp <;> split_ifs <;> simp_all

theorem is_numeric_operand_spec (p : Program) (e : Usize) :
    checking.is_numeric_operand p e ⦃ b => b = true ↔ NumericTerm p e ⦄ :=
  or_spec (has_kind_spec p e _) fun _ => has_kind_spec p e _

theorem scales_kept_spec (p : Program) (op : Operator) (es : Slice Usize) (j : Usize)
    (hj : j.val < 2) : checking.scales_kept p op es j ⦃ r => r = true ↔ ∃ a b, es.val = [a, b] ∧
      ((j.val = 0 ∧ Scaling op ∧ NumericTerm p b) ∨
        (j.val = 1 ∧ op = .Multiply ∧ NumericTerm p a)) ⦄ := by
  refine pair_spec es fun a b ha => ?_
  have hcase : j = 0#usize ∨ j = 1#usize := by scalar_tac
  cases op with
  | Multiply =>
    simp only
    rcases hcase with rfl | rfl
    · step as ⟨i, hi⟩
      obtain rfl : i = 1#usize := by scalar_tac
      rw [index_second ha, bind_ok]
      refine spec_mono (is_numeric_operand_spec p b) fun r hr => ?_
      rw [hr]
      simp [Scaling]
    · step as ⟨i, hi⟩
      obtain rfl : i = 0#usize := by scalar_tac
      rw [index_first ha, bind_ok]
      refine spec_mono (is_numeric_operand_spec p a) fun r hr => ?_
      rw [hr]
      simp
  | Divide =>
    rcases hcase with rfl | rfl
    · simp only [ite_true]
      rw [index_second ha, bind_ok]
      refine spec_mono (is_numeric_operand_spec p b) fun r hr => ?_
      rw [hr]
      simp [Scaling]
    · simp
  | _ => simp [Scaling]

/-- 6.3, `keep`. -/
theorem keep_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (j : Usize)
    (m : MeasureType) :
    checking.keep_typed p op es j m ⦃ b => b = true ↔ KeepTyped p op es.val j m ⦄ := by
  unfold checking.keep_typed KeepTyped
  step with is_several_spec as ⟨s, hs⟩
  by_cases h : s = true
  · simp [h, hs.mp h]
  · have hn : m.owned ≠ .Several := fun hn => h (hs.mpr hn)
    simp only [h, hn, ne_eq, not_false_eq_true, true_and, Bool.false_eq_true, ite_false]
    by_cases hc : j < Slice.len es
    · have hi : j.val < es.val.length := by scalar_tac
      have hg := List.getElem?_eq_getElem hi
      simp only [hc, ite_true]
      step as ⟨e, he⟩
      rw [← he] at hg
      simp only [hg, Option.some.injEq, exists_eq_left']
      refine and_spec (is_kept_spec p e m) fun _ => ?_
      have hk : (if j < 2#usize then checking.scales_kept p op es j else ok false) ⦃ r =>
          r = true ↔ ∃ a b, es.val = [a, b] ∧ ((j.val = 0 ∧ Scaling op ∧ NumericTerm p b) ∨
            (j.val = 1 ∧ op = .Multiply ∧ NumericTerm p a)) ⦄ := by
        split_ifs with h2
        · exact scales_kept_spec p op es j (by scalar_tac)
        · have h0 : j.val ≠ 0 := by scalar_tac
          have h1 : j.val ≠ 1 := by scalar_tac
          simp [h0, h1]
      have hl : (Slice.len es).val = es.val.length := by scalar_tac
      step with is_of_family_spec as ⟨f, hf⟩
      rw [hl] at hf
      by_cases hff : f = true
      · simp only [hff, hf.mp hff, true_and, ite_true]
        exact or_spec (all_keep_spec p es m) fun _ => hk
      · have hnf : ¬ OfFamily op es.val.length := fun hnf => hff (hf.mpr hnf)
        simp only [hff, hnf, false_and, false_or, Bool.false_eq_true, ite_false]
        exact hk
    · have hi : es.val.length ≤ j.val := by scalar_tac
      simp [hc, List.getElem?_eq_none hi]

/-- 6.3, `loose` and `fresh`. -/
theorem fresh_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (owner : Option Usize)
    (m : MeasureType) :
    checking.fresh_typed p op es owner m ⦃ b => b = true ↔ FreshTyped p op es.val owner m ⦄ := by
  have hk : (do
      let b ← checking.is_scaling op
      if b = true then
        if Slice.len es = 2#usize then do
          let i1 ← Slice.index_usize es 0#usize
          let i2 ← Slice.index_usize es 1#usize
          let b3 ← checking.scales_to_number p op i1 i2
          if b3 = true then checking.is_origin p owner m.owned else ok false
        else ok false
      else ok false) ⦃ b => b = true ↔
        Scaling op ∧ ScalesToNumber p op es.val ∧ OriginOf p owner m.owned ⦄ := by
    refine and_spec (is_scaling_spec op) fun _ => ?_
    refine spec_mono (pair_spec es (P := fun a b => (∃ k l, HasBase p a k ∧ HasBase p b l ∧
      Row op [k, l] .Number) ∧ OriginOf p owner m.owned) fun a b ha => ?_) fun r hr => ?_
    · rw [index_first ha, bind_ok, index_second ha, bind_ok]
      exact and_spec (scales_to_number_spec p op a b) fun _ => is_origin_spec p owner m.owned
    · rw [hr, scalesToNumber_iff]
      constructor
      · rintro ⟨a, b, he, h, ho⟩; exact ⟨⟨a, b, he, h⟩, ho⟩
      · rintro ⟨⟨a, b, he, h⟩, ho⟩; exact ⟨a, b, he, h, ho⟩
  unfold checking.fresh_typed FreshTyped
  simp only [isNone_iff]
  have hl : (Slice.len es).val = es.val.length := by scalar_tac
  step with is_several_spec as ⟨s, hs⟩
  by_cases h : s = true
  · simp only [h, hs.mp h, true_and, ite_true]
    by_cases ho : owner = none
    · simp only [ho, true_and, ite_true] at hk ⊢
      step with is_of_family_spec as ⟨f, hf⟩
      rw [hl] at hf
      by_cases hff : f = true
      · simp only [hff, hf.mp hff, true_and, ite_true]
        exact or_spec (all_units_kept_spec p es m) fun _ => hs.mp h ▸ hk
      · have hnf : ¬ OfFamily op es.val.length := fun hnf => hff (hf.mpr hnf)
        simp only [hff, hnf, false_and, false_or, Bool.false_eq_true, ite_false]
        exact hs.mp h ▸ hk
    · simp only [ho, false_and, false_or, ite_false]
      exact hs.mp h ▸ hk
  · have hn : m.owned ≠ .Several := fun hn => h (hs.mpr hn)
    simp only [h, hn, false_and, false_or, Bool.false_eq_true, ite_false]
    exact hk

/-- 6.3: a primitive whose result is a measure. -/
theorem sized_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (sizing : Sizing)
    (T : Ty) :
    checking.sized_typed p op es sizing T ⦃ b => b = true ↔ SizedTyped p op es.val sizing T ⦄ := by
  refine measure_check_spec T fun m => ?_
  unfold checking.sizing_typed
  cases sizing with
  | Keep j => exact keep_typed_spec p op es j m
  | Fresh family owner => exact guard_spec fun _ => fresh_typed_spec p op es owner m

/-! ## Lists and list operators (6.3) -/

/-- 6.3: a list literal. -/
theorem list_typed_spec (p : Program) (es : Slice Usize) (T : Ty) :
    checking.list_typed p es T ⦃ b => b = true ↔ T.list ≠ none ∧ es.val.length ≤ lengthOf T ∧
      ∀ e ∈ es.val, ∃ n, p.terms.val[e.val]? = some n ∧ ItemFits n.ty T ⦄ := by
  have h : checking.items_typed p es T ⦃ b => b = true ↔
      ∀ e ∈ es.val, ∃ n, p.terms.val[e.val]? = some n ∧ ItemFits n.ty T ⦄ := by
    unfold checking.items_typed checking.items_typed_loop
    exact each_spec es _ (fun e _ => at_spec p.terms e fun n _ => is_item_of_spec n.ty T)
      (checking.item_typed p es T) (fun _ => rfl)
      (checking.items_typed_loop.body p es T) fun _ _ => rfl
  refine spec_mono (and_spec (fits_in_spec (Slice.len es) T) fun _ => h) fun b hb => ?_
  rw [hb]
  simp [and_assoc]

theorem variables_typed_spec (outer inner : Slice Variable) :
    checking.variables_typed outer inner ⦃ b => b = true ↔
      Alike (fun v w => Rules.Subtype v.declared w.declared) outer.val inner.val ⦄ := by
  unfold checking.variables_typed checking.variables_typed_loop
  exact alike_spec outer inner (fun v w => types.fits v.declared w.declared)
    (fun v w => type_fits_spec v.declared w.declared)
    (checking.variable_typed outer inner) (fun _ => rfl)
    (checking.variables_typed_loop.body outer inner) fun _ _ => rfl

theorem last_typed_spec (T : Ty) (inner : Slice Variable) :
    checking.last_typed T inner ⦃ b => b = true ↔ ∃ w, inner.val.getLast? = some w ∧
      ElementFits T w.declared ⦄ :=
  last_spec inner (fun w => types.element_fits T w.declared) fun w =>
    element_fits_spec T w.declared

theorem body_typed_spec (p : Program) (T : Ty) (outer scope : Usize) :
    checking.body_typed p T outer scope ⦃ b => b = true ↔
      outer.val < p.variables.val.length ∧ scope.val < p.variables.val.length ∧
      Alike (fun v w => Rules.Subtype v.declared w.declared) (variablesOf p outer)
        (variablesOf p scope) ∧
      ∃ w, (variablesOf p scope).getLast? = some w ∧ ElementFits T w.declared ⦄ :=
  body_check_spec p outer scope variables_typed_spec (last_typed_spec T)

theorem amount_kind_eq (a : Amount) : checking.amount_kind a = ok (amountKind a) := by
  cases a <;> rfl

theorem has_order_spec (p : Program) (e : Usize) : checking.has_order p e
    ⦃ b => b = true ↔ (∃ k, Ordered k ∧ HasKind p e k) ∨ HasMeasure p e fun _ => True ⦄ := by
  have hm : checking.operand_measure p e
      ⦃ o => o ≠ none ↔ HasMeasure p e fun _ => True ⦄ := by
    unfold checking.operand_measure HasMeasure
    simp only
    split_ifs with h
    · have hi : e.val < p.terms.val.length := by scalar_tac
      have hg := List.getElem?_eq_getElem hi
      rw [index_eq hg, bind_ok, hg]
      step with measure_of_spec as ⟨o, ho⟩
      simp [← ho, Option.ne_none_iff_exists']
    · have hi : p.terms.val.length ≤ e.val := by scalar_tac
      simp [List.getElem?_eq_none hi]
  refine spec_mono (or_spec (is_numeric_operand_spec p e)
    (Q := HasMeasure p e fun _ => True) fun _ => ?_) fun b hb => ?_
  · step with hm as ⟨o, ho⟩
    rw [← ho]
    cases o <;> simp
  rw [hb, NumericTerm]
  simp [Ordered, or_and_right, exists_or]

theorem amount_typed_spec (p : Program) (amount : Amount) (body : Usize) (T : Ty) :
    checking.amount_typed p amount body T ⦃ b => b = true ↔
      kindOfType T = some (amountKind amount) ∧ HasKind p body (amountKind amount) ⦄ := by
  unfold checking.amount_typed
  rw [amount_kind_eq, bind_ok]
  exact and_spec (is_spec T _) fun _ => has_kind_spec p body _

/-- 6.3: a sum. -/
theorem sum_typed_spec (p : Program) (total : Total) (body : Usize) (T : Ty) :
    checking.sum_typed p total body T ⦃ b => b = true ↔
      match total with
      | .Amount kind => kindOfType T = some (amountKind kind) ∧ HasKind p body (amountKind kind)
      | .Loose family => ∃ m, IsMeasure T m ∧ m.family = family ∧ m.owned = .Several ∧
          HasMeasure p body fun a => UnitsFit a m
      | .Owned family o => ∃ m, IsMeasure T m ∧ m.family = family ∧
          OriginOf p (some o) m.owned ∧ HasMeasure p body fun a => MeasureFits a m ⦄ := by
  unfold checking.sum_typed checking.total_typed
  cases total with
  | Amount kind => exact amount_typed_spec p kind body T
  | Loose family =>
    refine measure_check_spec T fun m => guard_spec (c := m.family = family) fun _ =>
      and_spec (is_several_spec m.owned) fun _ => ?_
    simp only [lift, bind_ok]
    unfold checking.units_kept
    step as ⟨e, he⟩
    obtain rfl : e = body := by simpa using he
    exact operand_check_spec p e fun a => units_fit_spec a m
  | Owned family o =>
    exact measure_check_spec T fun m => guard_spec (c := m.family = family) fun _ =>
      and_spec (is_origin_of_spec p o m.owned) fun _ => is_kept_spec p body m

/-- 6.3: a list operator, for its list and its body. -/
theorem operator_typed_spec {p : Program} (op : ListOperator) (list : Ty) {body : Usize}
    (T : Ty) (hb : body.val < p.terms.val.length) :
    checking.operator_typed p op list body T
      ⦃ b => b = true ↔ OperatorTyped p op list body T ⦄ := by
  unfold checking.operator_typed OperatorTyped
  cases op with
  | Map =>
    have hg := List.getElem?_eq_getElem hb
    simp only
    rw [index_eq hg, bind_ok, hg]
    step with length_spec as ⟨n, hn⟩
    refine spec_mono (listed_fits_spec _ n T) fun b hb => ?_
    rw [hb, hn]
    simp
  | Filter => exact and_spec (type_fits_spec _ _) fun _ => has_kind_spec p body _
  | «Sort» descending => exact and_spec (type_fits_spec _ _) fun _ => has_order_spec p body
  | Find y => exact and_spec (has_type_spec p y T) fun _ => has_kind_spec p body _
  | Junction β => exact and_spec (is_spec T _) fun _ => has_kind_spec p body _
  | Sum total =>
    refine spec_mono (sum_typed_spec p total body T) fun b hb => ?_
    rw [hb]
    cases total <;> exact Iff.rfl
  | Product amount => exact amount_typed_spec p amount body T

theorem OperatorTyped.body {p : Program} {op : ListOperator} {list : Ty} {body : Usize} {T : Ty}
    (h : OperatorTyped p op list body T) : body.val < p.terms.val.length := by
  have hk : ∀ {k}, HasKind p body k → body.val < p.terms.val.length := by
    rintro k ⟨node, hn, -⟩
    exact (List.getElem?_eq_some_iff.mp hn).1
  have hm : ∀ {P}, HasMeasure p body P → body.val < p.terms.val.length := by
    rintro P ⟨node, m, hn, -⟩
    exact (List.getElem?_eq_some_iff.mp hn).1
  cases op with
  | Map =>
    obtain ⟨node, hn, -⟩ := h
    exact (List.getElem?_eq_some_iff.mp hn).1
  | «Sort» descending =>
    obtain ⟨-, ⟨k, -, h⟩ | h⟩ := h
    · exact hk h
    · exact hm h
  | Sum total =>
    cases total with
    | Amount kind => exact hk h.2
    | Loose family =>
      obtain ⟨m, -, -, -, h⟩ := h
      exact hm h
    | Owned family o =>
      obtain ⟨m, -, -, -, h⟩ := h
      exact hm h
  | _ => exact hk h.2

/-- 6.3: a list operator. -/
theorem each_typed_spec {p : Program} {e : Usize} {node : Node} {each : Each}
    (ht : node.term = .Each each) : checking.each_typed p node each
      ⦃ b => Scoped p e node → (b = true ↔ EachTyped p node each) ⦄ := by
  have hm : checking.each_typed p node each ⦃ b => b = true ↔
      each.list.val < p.terms.val.length ∧ each.body.val < p.terms.val.length ∧
      ∃ list, p.terms.val[each.list.val]? = some list ∧ list.ty.list ≠ none ∧
        (node.scope.val < p.variables.val.length ∧ each.scope.val < p.variables.val.length ∧
          Alike (fun v w => Rules.Subtype v.declared w.declared) (variablesOf p node.scope)
            (variablesOf p each.scope) ∧
          ∃ w, (variablesOf p each.scope).getLast? = some w ∧
            ElementFits list.ty w.declared) ∧
        OperatorTyped p each.operator list.ty each.body node.ty ⦄ := by
    unfold checking.each_typed
    simp only [isSome_iff]
    refine spec_mono (guard_spec fun h1 => guard_spec (Q := ∃ list,
        p.terms.val[each.list.val]? = some list ∧ list.ty.list ≠ none ∧
        (node.scope.val < p.variables.val.length ∧ each.scope.val < p.variables.val.length ∧
          Alike (fun v w => Rules.Subtype v.declared w.declared) (variablesOf p node.scope)
            (variablesOf p each.scope) ∧
          ∃ w, (variablesOf p each.scope).getLast? = some w ∧
            ElementFits list.ty w.declared) ∧
        OperatorTyped p each.operator list.ty each.body node.ty) fun h2 => ?_) fun b hb => ?_
    · have hg := List.getElem?_eq_getElem (show each.list.val < p.terms.val.length by scalar_tac)
      rw [index_eq hg, bind_ok, hg]
      refine spec_mono (guard_spec fun _ => and_spec (body_typed_spec p _ node.scope each.scope)
        fun _ => operator_typed_spec each.operator _ node.ty (by scalar_tac)) fun b hb => ?_
      rw [hb]
      simp
    · rw [hb]
      simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val]
  refine spec_mono hm fun b hb hs => ?_
  obtain ⟨ho, hl⟩ := Scoped.each hs ht
  rw [hb, EachTyped]
  simp only [body_iff ho hl]
  constructor
  · rintro ⟨-, -, list, h1, h2, ⟨h3, h4⟩, h5⟩; exact ⟨list, h1, h2, h3, h4, h5⟩
  · rintro ⟨list, h1, h2, h3, h4, h5⟩
    exact ⟨(List.getElem?_eq_some_iff.mp h1).1, OperatorTyped.body h5, list, h1, h2, ⟨h3, h4⟩, h5⟩

theorem operands_boolean_spec (p : Program) (es : Slice Usize) :
    checking.operands_boolean p es ⦃ b => b = true ↔ ∀ e ∈ es.val, HasKind p e .Boolean ⦄ := by
  unfold checking.operands_boolean checking.operands_boolean_loop
  exact each_spec es _ (fun e _ => has_kind_spec p e .Boolean)
    (checking.operand_boolean p es) (fun _ => rfl)
    (checking.operands_boolean_loop.body p es) fun _ _ => rfl

theorem branches_typed_spec (p : Program) (bs : Slice Branch) (T : Ty) :
    checking.branches_typed p bs T ⦃ b => b = true ↔ ∀ a ∈ bs.val,
      HasKind p a.condition .Boolean ∧ HasType p a.body T ⦄ := by
  unfold checking.branches_typed checking.branches_typed_loop
  exact each_spec bs _
    (fun a _ => and_spec (has_kind_spec p a.condition .Boolean) fun _ => has_type_spec p a.body T)
    (checking.branch_typed p bs T) (fun _ => rfl)
    (checking.branches_typed_loop.body p bs T) fun _ _ => rfl

/-- 6.3, for what a term whose names are in scope is. -/
theorem term_typed_spec {p : Program} (hp : Sized p) (e : Usize) (node : Node) :
    checking.term_typed p node ⦃ b => Scoped p e node → (b = true ↔ Typed p node) ⦄ := by
  have always {P : Prop} {x : Result Bool} (h : x ⦃ b => b = true ↔ P ⦄) :
      x ⦃ b => Scoped p e node → (b = true ↔ P) ⦄ := spec_mono h fun _ hb _ => hb
  unfold checking.term_typed Typed
  cases ht : node.term with
  | Boolean b => exact always (is_spec _ _)
  | Number r => exact always (and_spec (is_spec _ _) fun _ => is_exact_spec r)
  | Ratio r => exact always (and_spec (is_spec _ _) fun _ => is_exact_spec r)
  | Parameter x =>
    unfold checking.own_typed
    have h := own_check_spec p node.scope x fun a => type_fits_spec a.declared node.ty
    exact always h
  | Given x =>
    unfold checking.own_typed
    have h := own_check_spec p node.scope x fun a => type_fits_spec a.declared node.ty
    exact always h
  | Read l =>
    unfold checking.read_typed
    have h := read_check_spec hp node.scope l
      (f := fun d => do
        let t ← checking.field_type d l
        types.fits t node.ty)
      (P := fun f => Rules.Subtype f.2.1 node.ty) fun d g hg => by
        step with field_type_spec hg as ⟨t, ht⟩
        rw [← ht]
        exact type_fits_spec t node.ty
    exact always h
  | Binder k =>
    unfold checking.binder_typed
    have h := variable_check_spec p node.scope k fun v => type_fits_spec v.declared node.ty
    exact always h
  | Implicit g =>
    exact always (at_spec p.implicits g fun i _ => type_fits_spec i.declared node.ty)
  | Project a label ds =>
    have h1 := operand_is_instance_spec p a ds
    have h2 := fields_typed_spec hp a (alloc.vec.Vec.deref ds) label node.ty
    rw [deref_val] at h2
    exact always (and_spec h1 fun _ => h2)
  | Apply a => exact always (apply_typed_spec p a node.ty)
  | Primitive op es =>
    have h := primitive_typed_spec p op (alloc.vec.Vec.deref es) node.ty
    rw [deref_val] at h
    exact always h
  | Junction β es =>
    have h := operands_boolean_spec p (alloc.vec.Vec.deref es)
    rw [deref_val] at h
    exact always (and_spec (is_spec _ _) fun _ => h)
  | Choose d bs =>
    have h := branches_typed_spec p (alloc.vec.Vec.deref bs) node.ty
    rw [deref_val] at h
    exact always (and_spec (has_type_spec p d node.ty) fun _ => h)
  | Veto k m => simp
  | Probe a => exact always (and_spec (is_spec _ _) fun _ => by simp)
  | List es =>
    have h := list_typed_spec p (alloc.vec.Vec.deref es) node.ty
    rw [deref_val] at h
    exact always h
  | Each each => exact each_typed_spec ht
  | End last list =>
    exact always (at_spec p.terms list fun n _ => element_fits_spec n.ty node.ty)
  | Own =>
    refine always ?_
    simp only
    unfold checking.own_instance_typed
    step as ⟨o, ho⟩
    rw [← ho]
    cases o with
    | none => simp
    | some d =>
      refine spec_mono (has_instance_spec node.ty d) fun b hb => ?_
      rw [hb]
      simp
  | Quantity q => exact always (quantity_typed_spec p q node.ty)
  | Magnitude m => exact always (magnitude_typed_spec p m node.ty)
  | Sized op es sizing =>
    have h := sized_typed_spec p op (alloc.vec.Vec.deref es) sizing node.ty
    rw [deref_val] at h
    exact always h

/-- 6.3, for one term whose names are in scope. -/
@[step]
theorem is_typed_spec {p : Program} (hp : Sized p) {e : Usize} {node : Node}
    (he : p.terms.val[e.val]? = some node) :
    checking.is_typed p e ⦃ b => Scoped p e node →
      (b = true ↔ WellFormedType p node.scope node.ty ∧ Typed p node) ⦄ := by
  unfold checking.is_typed
  rw [index_eq he, bind_ok]
  obtain ⟨w, hw, hwithin⟩ := spec_imp_exists (type_within_spec hp node.scope)
  rw [hw, bind_ok]
  step with is_well_formed_spec hwithin node.ty as ⟨b, hb⟩
  split_ifs with h
  · refine spec_mono (term_typed_spec hp e node) fun c hc hs => ?_
    rw [hc hs]
    simp [hb.mp h]
  · have : ¬ WellFormedType p node.scope node.ty := fun hf => h (hb.mpr hf)
    simp [this]

end Lemma.Proofs
