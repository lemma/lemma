module
public import Proofs.Encode.Tys

/-! The representations of types are functional and injective: the Lean type determines the Rust
type, and the Rust type determines the Lean type. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-! ## Dimensions -/

/-- The exponent that a list of measures and exponents gives a measure. -/
def dimAt (v : List (Usize × I64)) (m : Nat) : Int :=
  ((v.find? fun p => p.1.val == m).map fun p => p.2.val).getD 0

theorem dimAt_cons (k : Usize) (e : I64) (l : List (Usize × I64)) (m : Nat) :
    dimAt ((k, e) :: l) m = if k.val = m then e.val else dimAt l m := by
  by_cases h : k.val = m <;> simp [dimAt, h]

theorem dimAt_cons_eq (k : Usize) (e : I64) (l : List (Usize × I64)) (m : Nat) (h : k.val = m) :
    dimAt ((k, e) :: l) m = e.val := by rw [dimAt_cons]; simp [h]

theorem dimAt_cons_ne (k : Usize) (e : I64) (l : List (Usize × I64)) (m : Nat) (h : k.val ≠ m) :
    dimAt ((k, e) :: l) m = dimAt l m := by rw [dimAt_cons]; simp [h]

theorem dimAt_nil (m : Nat) : dimAt [] m = 0 := by simp [dimAt]

theorem dimAt_gt {l : List (Usize × I64)} {m : Nat} (h : ∀ p ∈ l, m < p.1.val) : dimAt l m = 0 := by
  have : l.find? (fun p => p.1.val == m) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have := h p hp
    simp; omega
  simp [dimAt, this]

theorem dimList_inj : ∀ (v w : List (Usize × I64)),
    (v.map (·.1.val)).Pairwise (· < ·) → (w.map (·.1.val)).Pairwise (· < ·) →
    (∀ p ∈ v, p.2.val ≠ 0) → (∀ p ∈ w, p.2.val ≠ 0) → (∀ m, dimAt v m = dimAt w m) → v = w
  | [], [], _, _, _, _, _ => rfl
  | [], (k, e) :: w, _, _, _, hw, h => by
    have := h k.val
    rw [dimAt_nil, dimAt_cons] at this
    simp at this
    exact absurd this.symm (hw (k, e) (by simp))
  | (k, e) :: v, [], _, _, hv, _, h => by
    have := h k.val
    rw [dimAt_nil, dimAt_cons] at this
    simp at this
    exact absurd this (hv (k, e) (by simp))
  | (k, e) :: v, (k', e') :: w, sv, sw, hv, hw, h => by
    rw [List.map_cons, List.pairwise_cons] at sv sw
    have hvgt : ∀ p ∈ v, k.val < p.1.val := fun p hp => sv.1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hwgt : ∀ p ∈ w, k'.val < p.1.val := fun p hp => sw.1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hkk : k.val = k'.val := by
      rcases lt_trichotomy k.val k'.val with hl | hl | hl
      · have := h k.val
        rw [dimAt_cons_eq _ _ _ _ rfl, dimAt_cons_ne _ _ _ _ (by omega),
          dimAt_gt (fun p hp => lt_trans hl (hwgt p hp))] at this
        exact absurd this (hv (k, e) (by simp))
      · exact hl
      · have := h k'.val
        rw [dimAt_cons_eq _ _ _ _ rfl, dimAt_cons_ne _ _ _ _ (by omega),
          dimAt_gt (fun p hp => lt_trans hl (hvgt p hp))] at this
        exact absurd this.symm (hw (k', e') (by simp))
    have hee : e.val = e'.val := by
      have := h k.val
      rw [dimAt_cons_eq _ _ _ _ rfl, dimAt_cons_eq _ _ _ _ hkk.symm] at this
      exact this
    have hk : k = k' := (scalar_eq_iff _ _).mpr hkk
    have he : e = e' := (iscalar_eq_iff _ _).mpr hee
    subst hk he
    have := dimList_inj v w sv.2 sw.2 (fun p hp => hv p (by simp [hp]))
      (fun p hp => hw p (by simp [hp])) (by
        intro m
        by_cases hm : k.val = m
        · rw [dimAt_gt (fun p hp => by have := hvgt p hp; omega),
            dimAt_gt (fun p hp => by have := hwgt p hp; omega)]
        · have := h m
          rwa [dimAt_cons_ne _ _ _ _ hm, dimAt_cons_ne _ _ _ _ (by omega)] at this)
    rw [this]

theorem DimListRep.inj {v w : List (Usize × I64)} {d : Dimension} (hv : DimListRep v d)
    (hw : DimListRep w d) : v = w := by
  apply dimList_inj v w hv.1 hw.1 (fun p hp => (hv.2.1 p hp).2) (fun p hp => (hw.2.1 p hp).2)
  intro m
  have h1 := hv.2.2 m
  have h2 := hw.2.2 m
  show dimAt v m = dimAt w m
  unfold dimAt
  rw [← h1, ← h2]

theorem DimListRep.functional {v : List (Usize × I64)} {d d' : Dimension} (h : DimListRep v d)
    (h' : DimListRep v d') : d = d' := by
  ext m
  rw [h.2.2 m, h'.2.2 m]

theorem DimRep.inj {v w : alloc.vec.Vec (Usize × I64)} {d : Dimension} (hv : DimRep v d)
    (hw : DimRep w d) : v = w := (vec_eq_iff _ _).mpr (DimListRep.inj hv hw)

theorem DimRep.functional {v : alloc.vec.Vec (Usize × I64)} {d d' : Dimension} (h : DimRep v d)
    (h' : DimRep v d') : d = d' := DimListRep.functional h h'

/-! ## Sets -/

theorem SetRep.inj {v w : alloc.vec.Vec Usize} {s : Finset Nat} (hv : SetRep v s) (hw : SetRep w s) :
    v = w := by
  rw [vec_eq_iff]
  have h1 : (ids v).toFinset = (ids w).toFinset := hv.2.2.symm.trans hw.2.2
  have hndv : (ids v).Nodup := hv.1.imp (fun h => ne_of_lt h)
  have hndw : (ids w).Nodup := hw.1.imp (fun h => ne_of_lt h)
  have hp : (ids v).Perm (ids w) := List.perm_of_nodup_nodup_toFinset_eq hndv hndw h1
  have h2 : ids v = ids w :=
    hp.eq_of_pairwise (fun a b _ _ h h' => le_antisymm h h')
      (hv.1.imp le_of_lt) (hw.1.imp le_of_lt)
  unfold ids at h2
  have h3 : v.val.map (·.val) = w.val.map (·.val) := h2
  apply List.map_injective_iff.mpr (fun x y h => (scalar_eq_iff x y).mpr h) h3

theorem SetRep.functional {v : alloc.vec.Vec Usize} {s s' : Finset Nat} (h : SetRep v s)
    (h' : SetRep v s') : s = s' := h.2.2.trans h'.2.2.symm


theorem forall₂_inj {α β : Type} {R : α → β → Prop} (hinj : ∀ a a' b, R a b → R a' b → a = a') :
    ∀ {l l' : List α} {l₂ : List β}, List.Forall₂ R l l₂ → List.Forall₂ R l' l₂ → l = l'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h t, .cons h' t' => by rw [hinj _ _ _ h h', forall₂_inj hinj t t']

theorem forall₂_functional {α β : Type} {R : α → β → Prop}
    (hf : ∀ a b b', R a b → R a b' → b = b') :
    ∀ {l : List α} {l₂ l₂' : List β}, List.Forall₂ R l l₂ → List.Forall₂ R l l₂' → l₂ = l₂'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h t, .cons h' t' => by rw [hf _ _ _ h h', forall₂_functional hf t t']

/-! ## Types -/

theorem MeasRep.inj {m m' : ir.syntax.Meas} {n : Meas} (h : MeasRep m n) (h' : MeasRep m' n) :
    m = m' := by
  cases m <;> cases m' <;> cases n <;> simp [MeasRep] at h h' <;>
    first | rfl | (rw [DimRep.inj h h'])


theorem MeasRep.functional {m : ir.syntax.Meas} {n n' : Meas} (h : MeasRep m n) (h' : MeasRep m n') :
    n = n' := by
  cases m <;> cases n <;> cases n' <;> simp [MeasRep] at h h' <;>
    first | rfl | (rw [DimRep.functional h h'])


theorem RangeOfRep.inj {m m' : ir.syntax.RangeOf} {n : RangeOf} (h : RangeOfRep m n)
    (h' : RangeOfRep m' n) : m = m' := by
  cases m <;> cases m' <;> cases n <;> simp [RangeOfRep] at h h' <;>
    first | rfl | (rw [MeasRep.inj h h'])


theorem RangeOfRep.functional {m : ir.syntax.RangeOf} {n n' : RangeOf} (h : RangeOfRep m n)
    (h' : RangeOfRep m n') : n = n' := by
  cases m <;> cases n <;> cases n' <;> simp [RangeOfRep] at h h' <;>
    first | rfl | (rw [MeasRep.functional h h'])


theorem PartRep.inj {m m' : ir.syntax.Part} {n : Part} (h : PartRep m n) (h' : PartRep m' n) :
    m = m' := by
  cases m <;> cases m' <;> cases n <;> simp [PartRep] at h h' <;>
    first | rfl | (rw [MeasRep.inj h h'])


theorem PartRep.functional {m : ir.syntax.Part} {n n' : Part} (h : PartRep m n) (h' : PartRep m n') :
    n = n' := by
  cases m <;> cases n <;> cases n' <;> simp [PartRep] at h h' <;>
    first | rfl | (rw [MeasRep.functional h h'])


theorem KeyPartRep.inj {m m' : ir.syntax.KeyPart} {n : KeyPart} (h : KeyPartRep m n)
    (h' : KeyPartRep m' n) : m = m' := by
  cases m <;> cases m' <;> cases n <;> simp [KeyPartRep] at h h' <;>
    rw [PartRep.inj h h']


theorem KeyPartRep.functional {m : ir.syntax.KeyPart} {n n' : KeyPart} (h : KeyPartRep m n)
    (h' : KeyPartRep m n') : n = n' := by
  cases m <;> cases n <;> cases n' <;> simp [KeyPartRep] at h h' <;>
    rw [PartRep.functional h h']


theorem ElemRep.inj {m m' : ir.syntax.Elem} {n : Elem} (h : ElemRep m n) (h' : ElemRep m' n) :
    m = m' := by
  cases m <;> cases m' <;> cases n <;> simp [ElemRep] at h h' <;>
    first | rfl | (rw [MeasRep.inj h h']) | (rw [RangeOfRep.inj h h']) | (rw [SetRep.inj h h']) | (rw [(scalar_eq_iff _ _).mpr (h.1.trans h'.1.symm)])


theorem ElemRep.functional {m : ir.syntax.Elem} {n n' : Elem} (h : ElemRep m n) (h' : ElemRep m n') :
    n = n' := by
  cases m <;> cases n <;> cases n' <;> simp [ElemRep] at h h' <;>
    first | rfl | (rw [MeasRep.functional h h']) | (rw [RangeOfRep.functional h h']) | (rw [SetRep.functional h h']) | (rw [← h.1, ← h'.1])


theorem TyRep.inj {m m' : ir.syntax.Ty} {n : Ty} (h : TyRep m n) (h' : TyRep m' n) : m = m' := by
  cases m <;> cases m' <;> cases n <;> simp [TyRep] at h h' <;>
    first | (rw [ElemRep.inj h h']) | (have e1 := SetRep.inj h.1 h'.1; have e2 := (vec_eq_iff _ _).mpr (forall₂_inj (R := KeyPartRep) (fun _ _ _ h h' => KeyPartRep.inj h h') h.2 h'.2); rw [e1, e2])


theorem TyRep.functional {m : ir.syntax.Ty} {n n' : Ty} (h : TyRep m n) (h' : TyRep m n') :
    n = n' := by
  cases m <;> cases n <;> cases n' <;> simp [TyRep] at h h' <;>
    first | (rw [ElemRep.functional h h']) | (have e1 := SetRep.functional h.1 h'.1; have e2 := forall₂_functional (R := KeyPartRep) (fun _ _ _ h h' => KeyPartRep.functional h h') h.2 h'.2; rw [e1, e2])
