module
public import Proofs.Math.Symbolic
public import Proofs.Math.NumericView
public import Proofs.Steps.KeyedOverlap

@[expose] public section

namespace Lemma.Ir

open Classical

theorem linCmp_swap {α : Type} [LinearOrder α] (a b : α) : compare a b = (compare b a).swap := by
  rcases lt_trichotomy a b with h | h | h
  · simp [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr h]
  · subst h; simp
  · simp [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr h]

theorem Ordering.le_iff {o : Ordering} : (o = .lt ∨ o = .eq) ↔ o ≠ .gt := by
  cases o <;> simp

theorem cmp_lt_iff {α : Type} [LinearOrder α] (p q : α) :
    (some (compare p q) = some .lt) ↔ p < q := by
  simpa using compare_lt_iff_lt

theorem cmp_le_iff {α : Type} [LinearOrder α] (p q : α) :
    (some (compare p q) = some .lt ∨ some (compare p q) = some .eq) ↔ p ≤ q := by
  simp only [Option.some.injEq]
  rw [Ordering.le_iff]
  constructor
  · intro h; by_contra hc; exact h (compare_gt_iff_gt.mpr (not_le.mp hc))
  · intro h hc; exact absurd h (not_le.mpr (compare_gt_iff_gt.mp hc))

theorem cmp_gt_iff {α : Type} [LinearOrder α] (p q : α) :
    (some (compare p q) = some .gt) ↔ q < p := by
  simpa using compare_gt_iff_gt

theorem cmp_ge_iff {α : Type} [LinearOrder α] (p q : α) :
    (some (compare p q) = some .gt ∨ some (compare p q) = some .eq) ↔ q ≤ p := by
  rw [← cmp_le_iff q p]
  have h := linCmp_swap p q
  rw [h]
  cases compare q p <;> simp

theorem decide_congr' {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : decide P = decide Q :=
  decide_eq_decide.mpr h

theorem ofElem_boolean {v : Value} : v.OfElem .boolean ↔ ∃ b, v = .bool b := by
  cases v <;> simp [Value.OfElem]

theorem ofElem_text {v : Value} : v.OfElem .text ↔ ∃ s, v = .text s ∧ s.length < 2 ^ bits ∧
    ∀ x ∈ s, x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000) := by
  cases v <;> simp [Value.OfElem]

set_option maxHeartbeats 2400000 in
theorem comparisonsDefined (δ : Precision) : ComparisonsDefined δ := by
  intro E x y hx hy
  cases E
  case boolean =>
    obtain ⟨p,rfl⟩ := ofElem_boolean.mp hx
    obtain ⟨q,rfl⟩ := ofElem_boolean.mp hy
    unfold Op.apply
    simp [Elem.Ordered,view,holds,opCmp,scOf,Sc.cmp]
  case text =>
    obtain ⟨p,rfl,-⟩ := ofElem_text.mp hx
    obtain ⟨q,rfl,-⟩ := ofElem_text.mp hy
    unfold Op.apply
    simp [Elem.Ordered,view,holds,opCmp,scOf,Sc.cmp]
  case' number =>
    rcases ofElem_number.mp hx with ⟨_,rfl,-⟩ | ⟨_,rfl,-⟩ <;>
      rcases ofElem_number.mp hy with ⟨_,rfl,-⟩ | ⟨_,rfl,-⟩
  case' measure m =>
    cases m
    case' ratio =>
      obtain ⟨_,rfl,-⟩ := ofElem_ratio.mp hx
      obtain ⟨_,rfl,-⟩ := ofElem_ratio.mp hy
    case' dimension d =>
      rcases ofElem_measure.mp hx with ⟨_,rfl,-⟩ | ⟨_,_,h,rfl,-⟩ <;>
        rcases ofElem_measure.mp hy with ⟨_,rfl,-⟩ | ⟨_,_,k,rfl,-⟩
      all_goals try cases h
      all_goals try cases k
  all_goals
    try simp [Elem.HasOrder,Elem.Ordered]; done
  all_goals
    unfold Op.apply
    simp [Elem.HasOrder,Elem.Ordered,view,holds,opCmp,scOf,Sc.cmp,compareReal,
      compare_lt_iff_lt,compare_gt_iff_gt,le_iff_lt_or_eq]; simp [eq_comm]

theorem cmp_sound (δ : Precision) {op : Op} (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    {a : Elem} (ha : a.Ordered) {v₁ v₂ : Value} (h₁ : v₁.OfElem a) (h₂ : v₂.OfElem a) :
    ∃ r, Op.apply δ op [v₁, v₂] = some r ∧ ∀ v, r = .ok v → v.OfElem .boolean := by
  obtain ⟨hl,hle,hg,hge⟩ := (comparisonsDefined δ a v₁ v₂ h₁ h₂).1 ha
  rcases hop with rfl | rfl | rfl | rfl
  · exact ⟨_,hl,fun v hv => by cases hv; trivial⟩
  · exact ⟨_,hle,fun v hv => by cases hv; trivial⟩
  · exact ⟨_,hg,fun v hv => by cases hv; trivial⟩
  · exact ⟨_,hge,fun v hv => by cases hv; trivial⟩

theorem is_sound (δ : Precision) {a : Elem}
    (ha : a = .boolean ∨ a = .text ∨ a.Ordered) {v₁ v₂ : Value} (h₁ : v₁.OfElem a)
    (h₂ : v₂.OfElem a) :
    ∃ r, Op.apply δ .is [v₁, v₂] = some r ∧ ∀ v, r = .ok v → v.OfElem .boolean := by
  have kind : a.HasOrder := by unfold Elem.HasOrder; tauto
  exact ⟨_,(comparisonsDefined δ a v₁ v₂ h₁ h₂).2 kind,fun v hv => by cases hv; trivial⟩

/-- A primitive equality succeeds precisely for equal key values. Both
operands must have the same ordered type, hence the same dimension. -/
theorem is_iff_key (δ : Precision) {E : Elem} {x y : Value}
    (kind : E.HasOrder) (hx : x.OfElem E) (hy : y.OfElem E)
    {a b : Sc} (ha : scOf x = some a) (hb : scOf y = some b) :
    Op.apply δ .is [x,y] = some (.ok (.bool true)) ↔
      Lemma.Proofs.scalarKey a = Lemma.Proofs.scalarKey b := by
  rw [(comparisonsDefined δ E x y hx hy).2 kind]
  simp [opCmp,ha,hb,Lemma.Proofs.kd_sc_cmp_eq]

theorem is_structural (δ : Precision) {E : Elem} {x y : Value}
    (kind : E = .boolean ∨ E = .text) (hx : x.OfElem E) (hy : y.OfElem E) :
    Op.apply δ .is [x,y] = some (.ok (.bool (decide (x = y)))) := by
  have he : E.HasOrder := by unfold Elem.HasOrder; tauto
  rw [(comparisonsDefined δ E x y hx hy).2 he]
  rcases kind with rfl | rfl
  · obtain ⟨_,rfl⟩ := ofElem_boolean.mp hx
    obtain ⟨_,rfl⟩ := ofElem_boolean.mp hy
    simp [opCmp,scOf,view,Sc.cmp]
  · obtain ⟨_,rfl,-⟩ := ofElem_text.mp hx
    obtain ⟨_,rfl,-⟩ := ofElem_text.mp hy
    simp [opCmp,scOf,view,Sc.cmp]

end Lemma.Ir
