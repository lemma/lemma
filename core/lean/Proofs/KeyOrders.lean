import Proofs.Orders
import Specification.Typing

/-! The order of keys (`CORE.md` 7.10). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request Specification

/-! ## Total preorders -/

theorem order_swap {L : Type} [LinearOrder L] (a b : L) : (compare b a).swap = compare a b :=
  (Std.OrientedCmp.eq_swap (cmp := compare)).symm

/-- Of things that have an order, the orders are a total preorder; having an order is an
equivalence. -/
structure Laws {α : Type} (S : α → Prop) (cmp : α → α → Option Ordering) : Prop where
  refl : ∀ x, S x → cmp x x = some .eq
  swap : ∀ x y, S x → S y → cmp y x = (cmp x y).map Ordering.swap
  trans : ∀ x y z o o', S x → S y → S z → cmp x y = some o → cmp y z = some o' →
    ∃ o'', cmp x z = some o'' ∧ (o ≠ .gt → o' ≠ .gt → o'' ≠ .gt)

section

variable {α : Type} {S : α → Prop} {cmp : α → α → Option Ordering}

theorem Laws.flip (h : Laws S cmp) {x y : α} (hx : S x) (hy : S y) {o : Ordering}
    (ho : cmp x y = some o) : cmp y x = some o.swap := by
  rw [h.swap x y hx hy, ho]
  rfl

theorem Laws.ordered (h : Laws S cmp) {x y z : α} (hx : S x) (hy : S y) (hz : S z)
    (hxy : cmp x y ≠ none) (hxz : cmp x z ≠ none) : cmp y z ≠ none := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hxy
  obtain ⟨o', ho'⟩ := Option.ne_none_iff_exists'.mp hxz
  obtain ⟨o'', h'', -⟩ := h.trans y x z _ _ hy hx hz (h.flip hx hy ho) ho'
  rw [h'']
  simp

/-- What is between two equal things is equal to them. -/
theorem Laws.between (h : Laws S cmp) {x y z : α} (hx : S x) (hy : S y) (hz : S z) {o o' : Ordering}
    (hxy : cmp x y = some o) (hyz : cmp y z = some o') (ho : o ≠ .gt) (ho' : o' ≠ .gt)
    (hxz : cmp x z = some .eq) : o = .eq ∧ o' = .eq := by
  have hzx := h.flip hx hz hxz
  constructor
  · obtain ⟨q, hq, hq'⟩ := h.trans y z x _ _ hy hz hx hyz hzx
    rw [h.flip hx hy hxy] at hq
    have := hq' ho' (by simp)
    cases o <;> simp_all
  · obtain ⟨q, hq, hq'⟩ := h.trans z x y _ _ hz hx hy hzx hxy
    rw [h.flip hy hz hyz] at hq
    have := hq' (by simp) ho
    cases o' <;> simp_all

/-- A thing is less than another that is after one that it is not after. -/
theorem Laws.before (h : Laws S cmp) {x y z : α} (hx : S x) (hy : S y) (hz : S z) {o : Ordering}
    (hxy : cmp x y = some o) (ho : o ≠ .gt) (hyz : cmp y z = some .lt) : cmp x z = some .lt := by
  obtain ⟨q, hq, hq'⟩ := h.trans x y z _ _ hx hy hz hxy hyz
  have h1 := hq' ho (by simp)
  cases q with
  | lt => exact hq
  | eq => exact absurd (h.between hx hy hz hxy hyz ho (by simp) hq).2 (by simp)
  | gt => exact absurd rfl h1

theorem Laws.before' (h : Laws S cmp) {x y z : α} (hx : S x) (hy : S y) (hz : S z) {o : Ordering}
    (hxy : cmp x y = some .lt) (hyz : cmp y z = some o) (ho : o ≠ .gt) : cmp x z = some .lt := by
  obtain ⟨q, hq, hq'⟩ := h.trans x y z _ _ hx hy hz hxy hyz
  have h1 := hq' (by simp) ho
  cases q with
  | lt => exact hq
  | eq => exact absurd (h.between hx hy hz hxy hyz (by simp) ho hq).1 (by simp)
  | gt => exact absurd rfl h1

theorem Laws.mono {S' : α → Prop} (h : Laws S cmp) (hs : ∀ x, S' x → S x) : Laws S' cmp :=
  ⟨fun x hx => h.refl x (hs x hx), fun x y hx hy => h.swap x y (hs x hx) (hs y hy),
    fun x y z o o' hx hy hz => h.trans x y z o o' (hs x hx) (hs y hy) (hs z hz)⟩

/-- The order of what things stand for in a linear order. -/
theorem laws_of {L : Type} [LinearOrder L] (g : α → L)
    (h : ∀ x y, S x → S y → cmp x y = some (compare (g x) (g y))) : Laws S cmp where
  refl x hx := by rw [h x x hx hx, compare_eq_iff_eq.mpr rfl]
  swap x y hx hy := by
    rw [h y x hy hx, h x y hx hy, Option.map_some, ← order_swap]
  trans x y z o o' hx hy hz hxy hyz := by
    rw [h x y hx hy] at hxy
    rw [h y z hy hz] at hyz
    obtain rfl := Option.some.inj hxy
    obtain rfl := Option.some.inj hyz
    refine ⟨_, h x z hx hz, fun h1 h2 => ?_⟩
    rw [ne_eq, compare_gt_iff_gt, not_lt] at *
    exact h1.trans h2

theorem then_ne_gt {a b : Ordering} : a.then b ≠ .gt ↔ a ≠ .gt ∧ (a = .eq → b ≠ .gt) := by
  cases a <;> cases b <;> decide

theorem thenOrder_some {a b : Option Ordering} {o : Ordering} (h : thenOrder a b = some o) :
    ∃ p q, a = some p ∧ b = some q ∧ o = p.then q := by
  cases a with
  | none => simp [thenOrder] at h
  | some p => cases b with
    | none => simp [thenOrder] at h
    | some q => exact ⟨p, q, rfl, rfl, (Option.some.inj h).symm⟩

/-- One order, and then another. -/
theorem Laws.then {cmp' : α → α → Option Ordering} (h : Laws S cmp) (h' : Laws S cmp') :
    Laws S fun x y => thenOrder (cmp x y) (cmp' x y) where
  refl x hx := by simp [h.refl x hx, h'.refl x hx, thenOrder]
  swap x y hx hy := by
    simp only [h.swap x y hx hy, h'.swap x y hx hy]
    cases cmp x y <;> cases cmp' x y <;> simp [thenOrder, Ordering.swap_then]
  trans x y z o o' hx hy hz hxy hyz := by
    obtain ⟨p, q, hp, hq, rfl⟩ := thenOrder_some hxy
    obtain ⟨p', q', hp', hq', rfl⟩ := thenOrder_some hyz
    obtain ⟨p'', hp'', h1⟩ := h.trans x y z _ _ hx hy hz hp hp'
    obtain ⟨q'', hq'', h2⟩ := h'.trans x y z _ _ hx hy hz hq hq'
    refine ⟨p''.then q'', by simp [hp'', hq'', thenOrder], fun hg hg' => ?_⟩
    rw [then_ne_gt] at hg hg' ⊢
    refine ⟨h1 hg.1 hg'.1, fun he => ?_⟩
    subst he
    obtain ⟨rfl, rfl⟩ := h.between hx hy hz hp hp' hg.1 hg'.1 hp''
    exact h2 (hg.2 rfl) (hg'.2 rfl)

end

/-! ## Parts of keys -/

theorem compareTexts_refl (a : List U32) : compareTexts a a = .eq := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [compareTexts, ih]

theorem compareTexts_swap (a b : List U32) : compareTexts b a = (compareTexts a b).swap := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih => cases b with
    | nil => rfl
    | cons y b =>
      rw [compareTexts, compareTexts, Ordering.swap_then, ← ih b, ← order_swap]

theorem compareTexts_trans (a b c : List U32) (h : compareTexts a b ≠ .gt)
    (h' : compareTexts b c ≠ .gt) : compareTexts a c ≠ .gt := by
  induction a generalizing b c with
  | nil => cases c <;> simp [compareTexts]
  | cons x a ih => cases b with
    | nil => simp [compareTexts] at h
    | cons y b => cases c with
      | nil => simp [compareTexts] at h'
      | cons z c =>
        rw [compareTexts, then_ne_gt] at h h' ⊢
        simp only [ne_eq, compare_gt_iff_gt, not_lt, compare_eq_iff_eq] at h h' ⊢
        refine ⟨h.1.trans h'.1, fun he => ?_⟩
        have e1 : x.val = y.val := le_antisymm h.1 (he ▸ h'.1)
        have e2 : y.val = z.val := e1 ▸ he
        exact ih b c (h.2 e1) (h'.2 e2)

/-- The value that a part of a key has in the order: where a range starts. -/
def point : Val → Val
  | .range a _ => a
  | v => v

/-- The order of points, of ranges or not. -/
noncomputable def pointOrder (range : Bool) (x y : Val) : Option Ordering :=
  if range then compareVals x y else compareParts x y

/-- A value of a kind of ends. -/
inductive EndPoint : Val → KeyKind → Prop
  | number {q} : EndPoint (.number q) .Number
  | ratio {q} : EndPoint (.ratio q) .Ratio
  | date {d} : EndPoint (.date d) .Date
  | time {t} : EndPoint (.time t) .Time
  | measure {q family} : EndPoint (.number q) (.Measure family)

theorem _root_.Lemma.Specification.EndIs.point {e : End} {kind : KeyKind} (h : EndIs e kind) :
    EndPoint (endVal e) kind := by cases h <;> constructor

/-- A point of a kind of keys. -/
inductive PointIs : Val → KeyPart → Prop
  | boolean {b} : PointIs (.boolean b) ⟨.Boolean, false⟩
  | text {t} : PointIs (.text t) ⟨.Text, false⟩
  | end' {v kind r} : EndPoint v kind → PointIs v ⟨kind, r⟩

theorem PointIs.point {v : Val} {part : KeyPart} (h : PointIs v part) : point v = v := by
  cases h with
  | boolean => rfl
  | text => rfl
  | end' h => cases h <;> rfl

theorem compareVals_laws {kind : KeyKind} :
    Laws (fun v => EndPoint v kind) compareVals := by
  cases kind with
  | Boolean => exact ⟨by rintro x ⟨⟩, by rintro x y ⟨⟩, by rintro x y z _ _ ⟨⟩⟩
  | Text => exact ⟨by rintro x ⟨⟩, by rintro x y ⟨⟩, by rintro x y z _ _ ⟨⟩⟩
  | Number =>
    refine laws_of (L := ℚ) (fun v => match v with | .number q => q | _ => 0) ?_
    rintro x y ⟨⟩ ⟨⟩
    rfl
  | Ratio =>
    refine laws_of (L := ℚ) (fun v => match v with | .ratio q => q | _ => 0) ?_
    rintro x y ⟨⟩ ⟨⟩
    rfl
  | Measure f =>
    refine laws_of (L := ℚ) (fun v => match v with | .number q => q | _ => 0) ?_
    rintro x y ⟨⟩ ⟨⟩
    rfl
  | Date =>
    refine laws_of (L := ℤ) (fun v => match v with | .date d => Calendar.instant d | _ => 0) ?_
    rintro x y ⟨⟩ ⟨⟩
    rfl
  | Time =>
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨⟩
      simp [compareVals]
    · rintro x y ⟨⟩ ⟨⟩
      simp only [compareVals]
      rename_i t t'
      by_cases h : t.offset = t'.offset
      · rw [ite_eq_left h, ite_eq_left h.symm, Option.map_some, order_swap]
      · simp [h, Ne.symm h]
    · rintro x y z o o' ⟨⟩ ⟨⟩ ⟨⟩ h h'
      simp only [compareVals] at h h' ⊢
      split_ifs at h h' with h1 h2
      obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj h'
      rw [ite_eq_left (h1.trans h2)]
      refine ⟨_, rfl, fun g g' => ?_⟩
      simp only [ne_eq, compare_gt_iff_gt, not_lt] at *
      exact g.trans g'

theorem pointOrder_laws (part : KeyPart) :
    Laws (fun v => PointIs v part) (pointOrder part.range) := by
  obtain ⟨kind, range⟩ := part
  cases range with
  | true =>
    refine (compareVals_laws (kind := kind)).mono fun v hv => ?_
    cases hv with
    | end' he => exact he
  | false =>
    change Laws _ compareParts
    have hends : kind ≠ .Boolean → kind ≠ .Text → kind ≠ .Time →
        Laws (fun v => PointIs v ⟨kind, false⟩) compareParts := by
      intro h1 h2 h3
      have hl := (compareVals_laws (kind := kind))
      have heq : ∀ x y, PointIs x ⟨kind, false⟩ → PointIs y ⟨kind, false⟩ →
          compareParts x y = compareVals x y := by
        intro x y hx hy
        cases hx with
        | boolean => exact absurd rfl h1
        | text => exact absurd rfl h2
        | end' hx => cases hy with
          | boolean => exact absurd rfl h1
          | text => exact absurd rfl h2
          | end' hy => cases hx <;> cases hy <;> first | rfl | exact absurd rfl h3
      have hmem : ∀ x, PointIs x ⟨kind, false⟩ → EndPoint x kind := by
        intro x hx
        cases hx with
        | boolean => exact absurd rfl h1
        | text => exact absurd rfl h2
        | end' hx => exact hx
      refine ⟨fun x hx => ?_, fun x y hx hy => ?_, fun x y z o o' hx hy hz => ?_⟩
      · rw [heq x x hx hx]
        exact hl.refl x (hmem x hx)
      · rw [heq x y hx hy, heq y x hy hx]
        exact hl.swap x y (hmem x hx) (hmem y hy)
      · rw [heq x y hx hy, heq y z hy hz, heq x z hx hz]
        exact hl.trans x y z o o' (hmem x hx) (hmem y hy) (hmem z hz)
    cases kind with
    | Boolean =>
      refine laws_of (L := Bool) (fun v => match v with | .boolean b => b | _ => false) ?_
      rintro x y (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩)
      rfl
    | Text =>
      refine ⟨?_, ?_, ?_⟩
      · rintro x (_ | _ | ⟨⟨⟩⟩)
        simp [compareParts, compareTexts_refl]
      · rintro x y (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩)
        simp [compareParts, ← compareTexts_swap]
      · rintro x y z o o' (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) h h'
        simp only [compareParts, Option.some.injEq] at h h' ⊢
        subst h h'
        exact ⟨_, rfl, compareTexts_trans _ _ _⟩
    | Time =>
      have h1 : Laws (fun v => PointIs v ⟨.Time, false⟩) fun x y => thenOrder
          ((fun x y => match x, y with
            | .time a, .time b => some (compare a.offset.val b.offset.val)
            | _, _ => none) x y)
          ((fun x y => match x, y with
            | .time a, .time b => some (compare a.micros.val b.micros.val)
            | _, _ => none) x y) := by
        refine Laws.then ?_ ?_
        · refine laws_of (L := ℤ) (fun v => match v with | .time t => t.offset.val | _ => 0) ?_
          rintro x y (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩)
          rfl
        · refine laws_of (L := ℤ) (fun v => match v with | .time t => t.micros.val | _ => 0) ?_
          rintro x y (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩)
          rfl
      have heq : ∀ x y, PointIs x ⟨.Time, false⟩ → PointIs y ⟨.Time, false⟩ →
          compareParts x y = thenOrder
          ((fun x y => match x, y with
            | .time a, .time b => some (compare a.offset.val b.offset.val)
            | _, _ => none) x y)
          ((fun x y => match x, y with
            | .time a, .time b => some (compare a.micros.val b.micros.val)
            | _, _ => none) x y) := by
        rintro x y (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩)
        rfl
      refine ⟨fun x hx => ?_, fun x y hx hy => ?_, fun x y z o o' hx hy hz => ?_⟩
      · rw [heq x x hx hx]
        exact h1.refl x hx
      · rw [heq x y hx hy, heq y x hy hx]
        exact h1.swap x y hx hy
      · rw [heq x y hx hy, heq y z hy hz, heq x z hx hz]
        exact h1.trans x y z o o' hx hy hz
    | _ => exact hends (by simp) (by simp) (by simp)

/-! ## Keys -/

/-- The order of the points of keys. -/
noncomputable def keyOrder : List KeyPart → List Val → List Val → Option Ordering
  | part :: K, x :: a, y :: b => thenOrder (pointOrder part.range x y) (keyOrder K a b)
  | _, _, _ => some .eq

theorem keyOrder_laws (K : List KeyPart) :
    Laws (fun a => List.Forall₂ PointIs a K) (keyOrder K) := by
  induction K with
  | nil =>
    refine ⟨fun x _ => rfl, fun x y _ _ => rfl, fun x y z o o' _ _ _ h h' => ?_⟩
    simp only [keyOrder, Option.some.injEq] at h h' ⊢
    exact ⟨_, rfl, by simp⟩
  | cons part K ih =>
    have hp := pointOrder_laws part
    have hl : Laws (fun a => List.Forall₂ PointIs a (part :: K)) fun a b => thenOrder
        ((fun a b : List Val => pointOrder part.range (a.headD (.boolean false))
          (b.headD (.boolean false))) a b)
        ((fun a b : List Val => keyOrder K a.tail b.tail) a b) := by
      refine Laws.then ?_ ?_
      · refine ⟨?_, ?_, ?_⟩
        · rintro x (_ | ⟨hx, -⟩); exact hp.refl _ hx
        · rintro x y (_ | ⟨hx, -⟩) (_ | ⟨hy, -⟩); exact hp.swap _ _ hx hy
        · rintro x y z o o' (_ | ⟨hx, -⟩) (_ | ⟨hy, -⟩) (_ | ⟨hz, -⟩)
          exact hp.trans _ _ _ o o' hx hy hz
      · refine ⟨?_, ?_, ?_⟩
        · rintro x (_ | ⟨-, hx⟩); exact ih.refl _ hx
        · rintro x y (_ | ⟨-, hx⟩) (_ | ⟨-, hy⟩); exact ih.swap _ _ hx hy
        · rintro x y z o o' (_ | ⟨-, hx⟩) (_ | ⟨-, hy⟩) (_ | ⟨-, hz⟩)
          exact ih.trans _ _ _ o o' hx hy hz
    refine ⟨fun x hx => ?_, fun x y hx hy => ?_, fun x y z o o' hx hy hz => ?_⟩
    · have := hl.refl x hx
      cases hx
      exact this
    · have := hl.swap x y hx hy
      cases hx
      cases hy
      exact this
    · have := hl.trans x y z o o' hx hy hz
      cases hx
      cases hy
      cases hz
      exact this

theorem thenOrder_eq (a : Option Ordering) : thenOrder (some .eq) a = a := by
  cases a <;> rfl

theorem thenOrder_assoc (a b c : Option Ordering) :
    thenOrder (thenOrder a b) c = thenOrder a (thenOrder b c) := by
  cases a with
  | none => rfl
  | some a => cases b with
    | none => rfl
    | some b => cases c with
      | none => rfl
      | some c => cases a <;> rfl

theorem compareKeys_nil (b : List Val) : compareKeys [] b = some .eq := rfl

theorem compareKeys_cons (x y : Val) (a b : List Val) :
    compareKeys (x :: a) (y :: b) = thenOrder (compareParts x y) (compareKeys a b) := by
  unfold compareKeys
  rw [List.zip_cons_cons, List.foldl_cons, thenOrder_eq]
  have key : ∀ (l : List (Val × Val)) (o : Option Ordering),
      l.foldl (fun o x => thenOrder o (compareParts x.1 x.2)) o =
        thenOrder o (l.foldl (fun o x => thenOrder o (compareParts x.1 x.2)) (some .eq)) := by
    intro l
    induction l with
    | nil => intro o; cases o with
      | none => rfl
      | some o => cases o <;> rfl
    | cons z l ih =>
      intro o
      rw [List.foldl_cons, List.foldl_cons, ih, thenOrder_eq, ih (compareParts z.1 z.2),
        thenOrder_assoc]
  exact key _ _

/-- A part of a key: a range contains some value, when it is of a key that matches something. -/
theorem _root_.Lemma.Specification.PartIs.pointIs {x : KeyItem} {part : KeyPart} (h : PartIs x part) :
    PointIs (point (partVal x)) part := by
  cases h with
  | boolean => exact .boolean
  | text => exact .text
  | @end' e _ he =>
    have : point (endVal e) = endVal e := by cases he <;> rfl
    simp only [partVal, this]
    exact .end' he.point
  | range h1 h2 h3 => exact .end' h1.point

/-- A part of a key that a value is compared with: it is of ranges when the value is of one. -/
theorem compareParts_point {x y : KeyItem} {part part' : KeyPart} (hx : PartIs x part)
    (hy : PartIs y part') (hk : part'.kind = part.kind)
    (hr : part.range = false → part'.range = false) :
    compareParts (partVal x) (partVal y) =
      pointOrder part.range (point (partVal x)) (point (partVal y)) := by
  cases hx with
  | boolean => cases hy <;> simp_all <;> first | rfl | (rename_i h; cases h)
  | text => cases hy <;> simp_all <;> first | rfl | (rename_i h; cases h)
  | end' hx =>
    cases hy with
    | end' hy => simp only at hk; subst hk; cases hx <;> cases hy <;> rfl
    | range => simp at hr
    | boolean => simp only at hk; subst hk; cases hx
    | text => simp only at hk; subst hk; cases hx
  | @range x _ h1 h2 h3 =>
    obtain ⟨l, u⟩ := x
    simp only at h1 h2
    cases hy with
    | end' hy => simp only at hk; subst hk; cases h1 <;> cases hy <;> rfl
    | @range y _ g1 =>
      obtain ⟨l', u'⟩ := y
      simp only at g1
      simp only at hk
      subst hk
      cases h1 <;> cases g1 <;> rfl
    | boolean => simp only at hk; subst hk; cases h1
    | text => simp only at hk; subst hk; cases h1

/-- The parts of keys, with ranges of values. -/
abbrev IsKey (key : List KeyItem) (K : List KeyPart) : Prop := List.Forall₂ PartIs key K

/-- Only the last part is of ranges. -/
def RangeLast : List KeyPart → Prop
  | [] => True
  | [_] => True
  | part :: K => part.range = false ∧ RangeLast K

theorem rangeLast_tail {part : KeyPart} {K : List KeyPart} (h : RangeLast (part :: K)) :
    RangeLast K := by
  cases K with
  | nil => trivial
  | cons _ _ => exact h.2

theorem rangeLast_nil {part : KeyPart} {K : List KeyPart} (h : RangeLast (part :: K))
    (hr : part.range = true) : K = [] := by
  cases K with
  | nil => rfl
  | cons q K =>
    have := h.1
    rw [hr] at this
    exact absurd this (by simp)

theorem keyIn_rangeLast {p : Program} {K : List KeyPart} (h : KeyIn p K) : RangeLast K := by
  have key : ∀ (K' : List KeyPart), (∀ i part, K'[i]? = some part → part.range = true →
      i + 1 = K'.length) → RangeLast K' := by
    intro K'
    induction K' with
    | nil => intro _; trivial
    | cons part K' ih =>
      intro h
      have hrest : RangeLast K' := ih fun i q hi hq => by
        have := h (i + 1) q (by simpa using hi) hq
        simpa using this
      cases K' with
      | nil => trivial
      | cons q K' =>
        refine ⟨?_, hrest⟩
        cases hp : part.range with
        | false => rfl
        | true => simpa using h 0 part rfl hp
  exact key K fun i part hi hr => (h i part hi).2 hr

/-- The points of a key. -/
def points (key : List KeyItem) : List Val := key.map fun x => point (partVal x)

theorem IsKey.points {key : List KeyItem} {K : List KeyPart} (h : IsKey key K) :
    List.Forall₂ PointIs (points key) K := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons hx.pointIs ih

/-- The parts of a key that values are compared with. -/
def scalars (K : List KeyPart) : List KeyPart := K.map fun part => ⟨part.kind, false⟩

theorem compareKeys_points {a b : List KeyItem} {K K' : List KeyPart} (ha : IsKey a K)
    (hb : IsKey b K') (hK : K' = K ∨ K' = scalars K) :
    compareKeys (keyVal a) (keyVal b) = keyOrder K (points a) (points b) := by
  induction ha generalizing b K' with
  | nil =>
    rcases hK with rfl | rfl <;> cases hb <;> rfl
  | @cons x part a K hx ha ih =>
    have hcons : ∃ part' K'', K' = part' :: K'' ∧ part'.kind = part.kind ∧
        (part.range = false → part'.range = false) ∧ (K'' = K ∨ K'' = scalars K) := by
      rcases hK with rfl | rfl
      · exact ⟨_, _, rfl, rfl, id, .inl rfl⟩
      · exact ⟨_, _, rfl, rfl, fun _ => rfl, .inr rfl⟩
    obtain ⟨part', K'', rfl, hk, hr, hK'⟩ := hcons
    cases hb with
    | cons hy hb =>
      rw [keyVal, keyVal, List.map_cons, List.map_cons, compareKeys_cons]
      exact congrArg₂ thenOrder (compareParts_point hx hy hk hr) (ih hb hK')

/-- The points of values that are compared with keys of which there is one. -/
theorem value_points {k a : List KeyItem} {K : List KeyPart} (hk : IsKey k K)
    (ha : IsKey a (scalars K)) : List.Forall₂ PointIs (points a) K := by
  induction hk generalizing a with
  | nil => cases ha; exact .nil
  | @cons x part k K hx hk ih =>
    cases ha with
    | cons hy ha =>
      refine .cons ?_ (ih ha)
      have hp := hy.pointIs
      cases hx with
      | boolean => exact hp
      | text => exact hp
      | end' he => exact hp
      | @range r _ h1 h2 h3 =>
        obtain ⟨l, u⟩ := r
        simp only at h1
        cases hy with
        | boolean => cases h1
        | text => cases h1
        | @end' e _ he =>
          have : point (endVal e) = endVal e := by cases he <;> rfl
          simp only [partVal, this]
          exact .end' he.point

/-! ## Matches -/

/-- The part of a key reaches a point: it ends after it when it is a range, and is equal to it
otherwise. -/
def PartReaches : Val → Val → Prop
  | .range _ u, v => compareVals u v = some .gt
  | a, v => compareParts a v = some .eq

/-- A key reaches points. -/
def Reaches (key vs : List Val) : Prop := List.Forall₂ PartReaches key vs

theorem endVal_reaches (e : End) (v : Val) :
    PartReaches (endVal e) v ↔ compareParts (endVal e) v = some .eq := by
  cases e <;> rfl

/-- A key that is not after one that is not after points which the first reaches, reaches the
points of the second. -/
theorem reaches_between {a b : List KeyItem} {K : List KeyPart} {z : List Val}
    (hlast : RangeLast K) (ha : IsKey a K) (hb : IsKey b K) (hz : List.Forall₂ PointIs z K)
    {o o' : Ordering} (hab : keyOrder K (points a) (points b) = some o)
    (hbz : keyOrder K (points b) z = some o') (ho : o ≠ .gt) (ho' : o' ≠ .gt)
    (hr : Reaches (keyVal a) z) : Reaches (keyVal a) (points b) := by
  induction ha generalizing b z o o' with
  | nil => cases hb; exact .nil
  | @cons x part a K hx ha ih =>
    cases hb with
    | @cons y _ b _ hy hb => cases hz with
      | @cons w _ z _ hw hz =>
        obtain ⟨p, q, hp, hq, rfl⟩ := thenOrder_some hab
        obtain ⟨p', q', hp', hq', rfl⟩ := thenOrder_some hbz
        have hp : pointOrder part.range (point (partVal x)) (point (partVal y)) = some p := hp
        have hp' : pointOrder part.range (point (partVal y)) w = some p' := hp'
        rw [then_ne_gt] at ho ho'
        rw [keyVal, List.map_cons] at hr ⊢
        cases hr with
        | cons hxw hr =>
          have hl := pointOrder_laws part
          have hscalar : part.range = false → compareParts (partVal x) w = some .eq →
              point (partVal x) = partVal x →
              compareParts (partVal x) (point (partVal y)) = some .eq ∧
                Reaches (a.map partVal) (points b) := by
            intro hf he hpx
            have e1 : pointOrder part.range (point (partVal x)) w = some .eq := by
              rw [hf, hpx]
              exact he
            obtain ⟨rfl, rfl⟩ := hl.between hx.pointIs hy.pointIs hw hp hp' ho.1 ho'.1 e1
            refine ⟨?_, ih (rangeLast_tail hlast) hb hz hq hq' (ho.2 rfl) (ho'.2 rfl) hr⟩
            rw [hf, hpx] at hp
            exact hp
          cases hx with
          | boolean =>
            obtain ⟨h1, h2⟩ := hscalar rfl hxw rfl
            exact .cons h1 h2
          | text =>
            obtain ⟨h1, h2⟩ := hscalar rfl hxw rfl
            exact .cons h1 h2
          | @end' e _ he =>
            rw [partVal, endVal_reaches] at hxw
            obtain ⟨h1, h2⟩ := hscalar rfl hxw (by cases he <;> rfl)
            refine .cons ?_ h2
            rw [partVal, endVal_reaches]
            exact h1
          | @range r kind h1 h2 h3 =>
            obtain rfl := rangeLast_nil hlast rfl
            cases ha
            cases hb
            refine .cons ?_ .nil
            have hu : PointIs (endVal r.upper) ⟨kind, true⟩ := .end' h2.point
            have hwu := hl.flip hu hw hxw
            have hyu := hl.before hy.pointIs hw hu hp' ho'.1 hwu
            exact hl.flip hy.pointIs hu hyu

/-- A key that matches values reaches them, and is not after them. -/
theorem matches_iff {a : List KeyItem} {z : List Val} {K : List KeyPart} (hlast : RangeLast K)
    (ha : IsKey a K) (hz : List.Forall₂ PointIs z K) : KeyMatches (keyVal a) z ↔
      (∃ o, keyOrder K (points a) z = some o ∧ o ≠ .gt) ∧ Reaches (keyVal a) z := by
  induction ha generalizing z with
  | nil =>
    cases hz
    exact ⟨fun _ => ⟨⟨.eq, rfl, by simp⟩, .nil⟩, fun _ => .nil⟩
  | @cons x part a K hx ha ih =>
    cases hz with
    | @cons w _ z _ hw hz =>
      have ih := ih (rangeLast_tail hlast) hz
      have hscalar : part.range = false → point (partVal x) = partVal x →
          (∀ w, PartMatches (partVal x) w ↔ compareParts (partVal x) w = some .eq) →
          (∀ w, PartReaches (partVal x) w ↔ compareParts (partVal x) w = some .eq) →
          (KeyMatches (keyVal (x :: a)) (w :: z) ↔
            (∃ o, keyOrder (part :: K) (points (x :: a)) (w :: z) = some o ∧ o ≠ .gt) ∧
              Reaches (keyVal (x :: a)) (w :: z)) := by
        intro hf hpx hm hrc
        have he : keyOrder (part :: K) (points (x :: a)) (w :: z) =
            thenOrder (compareParts (partVal x) w) (keyOrder K (points a) z) := by
          change thenOrder (pointOrder part.range (point (partVal x)) w) _ = _
          rw [hf, hpx]
          rfl
        rw [he]
        constructor
        · intro h
          cases h with
          | cons h1 h2 =>
            obtain ⟨⟨o, ho, hog⟩, hr⟩ := ih.mp h2
            rw [hm] at h1
            exact ⟨⟨o, by rw [h1, thenOrder_eq, ho], hog⟩, .cons ((hrc _).mpr h1) hr⟩
        · rintro ⟨⟨o, ho, hog⟩, hr⟩
          cases hr with
          | cons h1 h2 =>
            have h1 := (hrc _).mp h1
            rw [h1, thenOrder_eq] at ho
            exact .cons ((hm _).mpr h1) (ih.mpr ⟨⟨o, ho, hog⟩, h2⟩)
      cases hx with
      | boolean => exact hscalar rfl rfl (fun _ => Iff.rfl) fun _ => Iff.rfl
      | text => exact hscalar rfl rfl (fun _ => Iff.rfl) fun _ => Iff.rfl
      | @end' e _ he =>
        exact hscalar rfl (by cases he <;> rfl) (fun _ => by cases he <;> exact Iff.rfl)
          fun _ => by cases he <;> exact Iff.rfl
      | @range r kind h1 h2 h3 =>
        obtain rfl := rangeLast_nil hlast rfl
        cases ha
        cases hz
        have e1 : keyOrder [⟨kind, true⟩] (points [.Range r]) [w] =
            compareVals (endVal r.lower) w := by
          change thenOrder (compareVals (endVal r.lower) w) (some .eq) = _
          cases compareVals (endVal r.lower) w with
          | none => rfl
          | some o => cases o <;> rfl
        rw [e1]
        constructor
        · intro h
          cases h with
          | cons h _ =>
            obtain ⟨l, hl, hlg, hu⟩ := h
            exact ⟨⟨l, hl, hlg⟩, .cons hu .nil⟩
        · rintro ⟨⟨l, hl, hlg⟩, hr⟩
          cases hr with
          | cons h _ => exact .cons ⟨l, hl, hlg, h⟩ .nil

/-- What a key matches are points. -/
theorem matched_points {a : List KeyItem} {z : List Val} {K : List KeyPart} (ha : IsKey a K)
    (h : KeyMatches (keyVal a) z) : List.Forall₂ PointIs z K := by
  induction ha generalizing z with
  | nil => cases h; exact .nil
  | @cons x part a K hx ha ih =>
    cases h with
    | @cons _ w _ z h1 h2 =>
      refine .cons ?_ (ih h2)
      have hends : ∀ {l : Val} {kind : KeyKind} {r : Bool} {o : Ordering}, EndPoint l kind →
          compareVals l w = some o → PointIs w ⟨kind, r⟩ := by
        intro l kind r o hl ho
        cases hl <;> cases w <;> simp [compareVals] at ho <;> exact .end' (by constructor)
      cases hx with
      | boolean => cases w <;> simp [PartMatches, partVal, compareParts, compareVals] at h1; exact .boolean
      | text => cases w <;> simp [PartMatches, partVal, compareParts, compareVals] at h1; exact .text
      | end' he =>
        cases he <;> cases w <;>
          simp [PartMatches, partVal, endVal, compareParts, compareVals] at h1 <;>
          exact .end' (by constructor)
      | range g1 g2 g3 =>
        obtain ⟨l, hl, -, -⟩ := h1
        exact hends g1.point hl

/-- A key reaches its own points. -/
theorem reaches_own {a : List KeyItem} {K : List KeyPart} (ha : IsKey a K) :
    Reaches (keyVal a) (points a) := by
  induction ha with
  | nil => exact .nil
  | @cons x part a K hx ha ih =>
    refine .cons ?_ ih
    have hl := pointOrder_laws part
    have hscalar : part.range = false → point (partVal x) = partVal x →
        compareParts (partVal x) (point (partVal x)) = some .eq := by
      intro hf hpx
      have := hl.refl _ hx.pointIs
      rw [hf, hpx] at this
      rw [hpx]
      exact this
    cases hx with
    | boolean => exact hscalar rfl rfl
    | text => exact hscalar rfl rfl
    | @end' e _ he =>
      change PartReaches (endVal e) _
      rw [endVal_reaches]
      exact hscalar rfl (by cases he <;> rfl)
    | range h1 h2 h3 => exact (compareVals_laws).flip h1.point h2.point h3

/-- Two keys, the second of which is not before the first, conflict when the first reaches the
second. -/
theorem conflict_iff {a b : List KeyItem} {K : List KeyPart} (hlast : RangeLast K) (ha : IsKey a K)
    (hb : IsKey b K) {o : Ordering} (hab : keyOrder K (points a) (points b) = some o)
    (ho : o ≠ .gt) : Conflict (keyVal a) (keyVal b) ↔ Reaches (keyVal a) (points b) := by
  have hl := keyOrder_laws K
  constructor
  · rintro ⟨z, h1, h2⟩
    have hz := matched_points ha h1
    obtain ⟨-, hr⟩ := (matches_iff hlast ha hz).mp h1
    obtain ⟨⟨o', hbz, ho'⟩, -⟩ := (matches_iff hlast hb hz).mp h2
    exact reaches_between hlast ha hb hz hab hbz ho ho' hr
  · intro hr
    refine ⟨points b, (matches_iff hlast ha hb.points).mpr ⟨⟨o, hab, ho⟩, hr⟩,
      (matches_iff hlast hb hb.points).mpr ⟨⟨.eq, hl.refl _ hb.points, by simp⟩, reaches_own hb⟩⟩

theorem Conflict.symm {a b : List Val} (h : Conflict a b) : Conflict b a := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, h2, h1⟩

/-- Two keys of one order conflict. -/
theorem conflict_equal {a b : List KeyItem} {K : List KeyPart} (hlast : RangeLast K)
    (ha : IsKey a K) (hb : IsKey b K) (hab : keyOrder K (points a) (points b) = some .eq) :
    Conflict (keyVal a) (keyVal b) := by
  have hl := keyOrder_laws K
  have hba := hl.flip ha.points hb.points hab
  rw [conflict_iff hlast ha hb hab (by simp)]
  exact reaches_between hlast ha hb ha.points hab hba (by simp) (by simp) (reaches_own ha)

end Lemma.Proofs
