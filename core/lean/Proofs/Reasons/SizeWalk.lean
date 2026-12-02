module
public import Specification.Link.Plan

/-! The paths of the size reasons `tooManyOperands` and `lengthTooLong` (`Reports.lean`,
`Program.TooLargeFails`): a path of the roots is followed by the parts of the expression and its
evidence (`Expr.AnnStep`) or by the parts of the evidence only (`Ann.Step`), and ends at a node
that is a reason. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir

/-- The nodes that a step of the walk goes to, in the order of their indices: the parts of the
expression with the parts of the evidence (`Expr.AnnStep`), or the parts of the evidence with the
expression kept (`Ann.Step`) when `annOnly`. -/
def sizeKidsOf (annOnly : Bool) (n : Expr × Ann) : List (Expr × Ann) :=
  if annOnly then n.2.parts.map (fun p => (n.1, p)) else n.1.parts.zip n.2.parts

/-- The node that a path leads to. -/
def followKids (annOnly : Bool) : List Nat → Expr × Ann → Option (Expr × Ann)
  | [], n => some n
  | i :: ns, n => ((sizeKidsOf annOnly n)[i]?).bind (followKids annOnly ns)

/-- The node is a reason: it has more than `largest` operands, or, for the evidence only, its length
is above `longest` and every part of it has every length at most `longest`. -/
def NodeHit (annOnly : Bool) (n : Expr × Ann) : Prop :=
  if annOnly then longest < n.2.length ∧ ∀ p ∈ n.2.parts, Ann.Within longest p
  else largest < n.1.operandCount

/-- The path leads from the root to a node that is a reason. -/
def PathHit (annOnly : Bool) (root : Expr × Ann) (ns : List Nat) : Prop :=
  ∃ x, followKids annOnly ns root = some x ∧ NodeHit annOnly x

theorem followKids_nil (annOnly : Bool) (n : Expr × Ann) : followKids annOnly [] n = some n := rfl

theorem followKids_cons (annOnly : Bool) (i : Nat) (ns : List Nat) (n : Expr × Ann) :
    followKids annOnly (i :: ns) n = ((sizeKidsOf annOnly n)[i]?).bind (followKids annOnly ns) := rfl

theorem followKids_append (annOnly : Bool) :
    ∀ (ns ms : List Nat) (n : Expr × Ann),
      followKids annOnly (ns ++ ms) n = (followKids annOnly ns n).bind (followKids annOnly ms)
  | [], ms, n => by simp [followKids]
  | i :: ns, ms, n => by
    simp only [List.cons_append, followKids]
    cases (sizeKidsOf annOnly n)[i]? with
    | none => rfl
    | some k => exact followKids_append annOnly ns ms k

theorem sizeKidsOf_false_getElem? (n : Expr × Ann) (i : Nat) (k : Expr × Ann) :
    (sizeKidsOf false n)[i]? = some k ↔ n.1.parts[i]? = some k.1 ∧ n.2.parts[i]? = some k.2 := by
  simp only [sizeKidsOf, Bool.false_eq_true, ↓reduceIte]
  exact List.getElem?_zip_eq_some

theorem sizeKidsOf_true_getElem? (n : Expr × Ann) (i : Nat) (k : Expr × Ann) :
    (sizeKidsOf true n)[i]? = some k ↔ k.1 = n.1 ∧ n.2.parts[i]? = some k.2 := by
  simp only [sizeKidsOf, ↓reduceIte, List.getElem?_map]
  obtain ⟨e, a⟩ := n
  obtain ⟨k1, k2⟩ := k
  cases h : a.parts[i]? with
  | none => simp
  | some p => simp [eq_comm]

/-- A walk of the expression and the evidence is a path of the parts of both. -/
theorem walk_annStep_iff :
    ∀ (ns : List Nat) (b : Bool) (n x : Expr × Ann),
      (∃ b', Walk Expr.AnnStep ns b n b' x) ↔ followKids false ns n = some x
  | [], b, n, x => by
    simp only [Walk, followKids]
    constructor
    · rintro ⟨b', rfl, rfl⟩; rfl
    · intro h; cases h; exact ⟨b, rfl, rfl⟩
  | i :: ns, b, n, x => by
    simp only [Walk, followKids]
    constructor
    · rintro ⟨b', c₁, n₁, hs, hw⟩
      obtain ⟨h1, h2, h3⟩ := hs
      have hk : (sizeKidsOf false n)[i]? = some n₁ := (sizeKidsOf_false_getElem? n i n₁).mpr ⟨h1, h2⟩
      rw [hk]
      exact (walk_annStep_iff ns c₁ n₁ x).mp ⟨b', hw⟩
    · intro h
      cases hk : (sizeKidsOf false n)[i]? with
      | none => rw [hk] at h; simp at h
      | some k =>
        rw [hk] at h
        obtain ⟨b', hw⟩ := (walk_annStep_iff ns
          (if n.1.bodyOp?.isSome ∧ i = 1 ∧ n.2.parts.length = 2 then true else b) k x).mpr h
        obtain ⟨h1, h2⟩ := (sizeKidsOf_false_getElem? n i k).mp hk
        exact ⟨b', _, k, ⟨h1, h2, rfl⟩, hw⟩

/-- A walk of the evidence only is a path of the parts of the evidence. -/
theorem walk_annOnly_iff (e : Expr) :
    ∀ (ns : List Nat) (a xa : Ann),
      Walk Ann.Step ns () a () xa ↔ followKids true ns (e, a) = some (e, xa)
  | [], a, xa => by
    simp only [Walk, followKids]
    constructor
    · rintro ⟨-, rfl⟩; rfl
    · intro h; cases h; exact ⟨trivial, rfl⟩
  | i :: ns, a, xa => by
    simp only [Walk, followKids]
    constructor
    · rintro ⟨c₁, p, hs, hw⟩
      have hk : (sizeKidsOf true (e, a))[i]? = some (e, p) :=
        (sizeKidsOf_true_getElem? (e, a) i (e, p)).mpr ⟨rfl, hs⟩
      rw [hk]
      exact (walk_annOnly_iff e ns p xa).mp hw
    · intro h
      cases hk : (sizeKidsOf true (e, a))[i]? with
      | none => rw [hk] at h; simp at h
      | some k =>
        rw [hk] at h
        obtain ⟨h1, h2⟩ := (sizeKidsOf_true_getElem? (e, a) i k).mp hk
        obtain ⟨k1, k2⟩ := k
        simp only at h1
        subst h1
        exact ⟨(), k2, h2, (walk_annOnly_iff k1 ns k2 xa).mpr h⟩

theorem RS.within_iff (n : Nat) (a : Ann) :
    Ann.Within n a ↔ a.length ≤ n ∧ ∀ p ∈ a.parts, Ann.Within n p := by
  constructor
  · intro h; cases h with | node h hp => exact ⟨h, hp⟩
  · intro ⟨h, hp⟩; exact Ann.Within.node h hp

/-- The walk to a node of the evidence that is not within, from a root that is. -/
theorem within_walk (n : Nat) :
    ∀ (ns : List Nat) (a xa : Ann), Walk Ann.Step ns () a () xa → Ann.Within n a → Ann.Within n xa
  | [], a, xa, hw, h => by obtain ⟨-, rfl⟩ := hw; exact h
  | i :: ns, a, xa, hw, h => by
    obtain ⟨c₁, p, hs, hw'⟩ := hw
    exact within_walk n ns p xa hw' (((RS.within_iff n a).mp h).2 p (List.mem_of_getElem? hs))

theorem followKids_true_fst :
    ∀ (ns : List Nat) (n x : Expr × Ann), followKids true ns n = some x → x.1 = n.1
  | [], n, x, h => by cases h; rfl
  | i :: ns, n, x, h => by
    simp only [followKids] at h
    cases hk : (sizeKidsOf true n)[i]? with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      have := followKids_true_fst ns k x h
      rw [this]
      exact ((sizeKidsOf_true_getElem? n i k).mp hk).1

/-- `lengthTooLong` is a path that leads to a node that is a reason. -/
theorem failsAt_within_iff (e : Expr) (a : Ann) (ns : List Nat) :
    Walk.FailsAt Ann.Step (fun _ x => Ann.Within longest x) () a ns ↔ PathHit true (e, a) ns := by
  constructor
  · rintro ⟨hn, c, xa, hw, hnx, hall⟩
    refine ⟨(e, xa), (walk_annOnly_iff e ns a xa).mp hw, ?_⟩
    simp only [NodeHit, ↓reduceIte]
    refine ⟨?_, fun p hp => ?_⟩
    · by_contra hle
      refine hnx ((RS.within_iff longest xa).mpr ⟨by omega, fun p hp => ?_⟩)
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
      exact hall k () p hk
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
      exact hall k () p hk
  · rintro ⟨x, hx, hnh⟩
    simp only [NodeHit, ↓reduceIte] at hnh
    obtain ⟨hl, hp⟩ := hnh
    have hfst := followKids_true_fst ns (e, a) x hx
    obtain ⟨x1, xa⟩ := x
    simp only at hfst hl hp
    subst hfst
    have hw := (walk_annOnly_iff x1 ns a xa).mpr hx
    have hnx : ¬ Ann.Within longest xa := fun h => by
      have := ((RS.within_iff longest xa).mp h).1
      omega
    refine ⟨fun h => hnx (within_walk longest ns a xa hw h), (), xa, hw, hnx, ?_⟩
    intro i c' p hs
    exact hp p (List.mem_of_getElem? hs)

/-- `tooManyOperands` is a path that leads to a node that is a reason. -/
theorem walk_operands_iff (e : Expr) (a : Ann) (ns : List Nat) :
    (∃ b x xa, Walk Expr.AnnStep ns false (e, a) b (x, xa) ∧ largest < x.operandCount) ↔
      PathHit false (e, a) ns := by
  constructor
  · rintro ⟨b, x, xa, hw, hc⟩
    exact ⟨(x, xa), (walk_annStep_iff ns false (e, a) (x, xa)).mp ⟨b, hw⟩, by
      simpa [NodeHit] using hc⟩
  · rintro ⟨⟨x, xa⟩, hx, hc⟩
    obtain ⟨b, hw⟩ := (walk_annStep_iff ns false (e, a) (x, xa)).mpr hx
    exact ⟨b, x, xa, hw, by simpa [NodeHit] using hc⟩

end Lemma.Link
