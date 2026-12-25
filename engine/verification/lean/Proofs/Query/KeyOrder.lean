module
public import Specification.Ir.RequiredOrder
public import Mathlib.Data.List.Lex

/-! **The order of keys** (`Key.Before`, `Specification/Ir/RequiredOrder.lean`) is a strict total order
(`Key.before_order`), read from the ends of two keys (`before_snoc`, `before_shorter`), and an
ascending list is determined by its keys (`ascending_unique`). -/

@[expose] public section

namespace Lemma.Ir

theorem Segment.ext_rank {a b : Segment} (kind : a.kind = b.kind) (number : a.number = b.number) :
    a = b := by
  cases a <;> cases b <;> simp_all [Segment.kind, Segment.number]

instance Segment.before_irrefl : Std.Irrefl Segment.Before :=
  ⟨fun a h => by unfold Segment.Before at h; omega⟩

instance Segment.before_trans : IsTrans Segment Segment.Before :=
  ⟨fun a b c h k => by unfold Segment.Before at *; omega⟩

instance Segment.before_tri : Std.Trichotomous Segment.Before :=
  ⟨fun a b h k => by
    unfold Segment.Before at h k
    exact Segment.ext_rank (by omega) (by omega)⟩

instance Segment.before_order : IsStrictTotalOrder Segment Segment.Before where

theorem Key.before_irrefl (k : Key) : ¬ Key.Before k k := by
  unfold Key.Before
  induction k with
  | nil => intro h; cases h
  | cons a k ih => rw [List.lex_cons_iff]; exact ih

theorem Key.before_trans : ∀ {a b c : Key}, Key.Before a b → Key.Before b c → Key.Before a c
  | _, _, _, .nil, .cons _ => .nil
  | _, _, _, .nil, .rel _ => .nil
  | _, _, _, .cons h, .cons k => .cons (Key.before_trans h k)
  | _, _, _, .cons _, .rel k => .rel k
  | _, _, _, .rel h, .cons _ => .rel h
  | _, _, _, .rel h, .rel k => .rel (Segment.before_trans.trans _ _ _ h k)

theorem Key.before_tri {a b : Key} (h : ¬ Key.Before a b) (k : ¬ Key.Before b a) : a = b :=
  (List.Lex.trichotomous Segment.Before).trichotomous a b h k

theorem Key.before_asymm {a b : Key} (h : Key.Before a b) : ¬ Key.Before b a :=
  fun k => Key.before_irrefl a (Key.before_trans h k)

instance Key.before_order : IsStrictTotalOrder Key Key.Before where
  trichotomous _ _ := Key.before_tri
  irrefl := Key.before_irrefl
  trans _ _ _ := Key.before_trans

/-- Two ascending lists with the same keys are one list. -/
theorem ascending_unique {xs ys : List Key} (a : xs.Pairwise Key.Before)
    (b : ys.Pairwise Key.Before) (same : ∀ k, k ∈ xs ↔ k ∈ ys) : xs = ys := by
  have once : ∀ {l : List Key}, l.Pairwise Key.Before → l.Nodup := by
    intro l h
    refine List.Pairwise.imp ?_ h
    rintro x _ lt rfl
    exact Key.before_irrefl x lt
  refine List.Perm.eq_of_pairwise ?_ a b ((List.perm_ext_iff_of_nodup (once a) (once b)).mpr same)
  exact fun x y _ _ h k => absurd k (Key.before_asymm h)

/-- With one more segment at both ends, the last segments decide only between equal keys. -/
theorem Key.before_snoc : ∀ {k l : Key} (_ : k.length = l.length) (a b : Segment),
    Key.Before (k ++ [a]) (l ++ [b]) ↔ Key.Before k l ∨ k = l ∧ a.Before b
  | [], [], _, a, b => by
    unfold Key.Before
    simp only [List.nil_append, List.lex_singleton_iff, true_and]
    simp
  | x :: k, y :: l, len, a, b => by
    have ih := Key.before_snoc (k := k) (l := l) (by simpa using len) a b
    unfold Key.Before at ih ⊢
    simp only [List.cons_append, List.cons_lex_cons_iff, ih, List.cons.injEq]
    tauto

/-- Two keys are ordered as their parts of the shorter length, and when these are equal the shorter
key comes first. -/
theorem Key.before_cut : ∀ {k l r s : Key} (_ : k.length = l.length) (_ : r = [] ∨ s = []),
    (Key.Before (k ++ r) (l ++ s) ↔ Key.Before k l ∨ k = l ∧ s ≠ [])
  | [], [], r, s, _, short => by
    unfold Key.Before
    simp only [List.nil_append, ne_eq, true_and]
    rcases short with rfl | rfl
    · cases s with
      | nil => simp
      | cons => simp
    · simp
  | x :: k, y :: l, r, s, len, short => by
    have ih := Key.before_cut (k := k) (l := l) (by simpa using len) short
    unfold Key.Before at ih ⊢
    simp only [List.cons_append, List.cons_lex_cons_iff, ih, List.cons.injEq]
    tauto

end Lemma.Ir
