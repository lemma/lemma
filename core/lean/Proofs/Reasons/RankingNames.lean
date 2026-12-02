module
public import Proofs.Reasons.RankingSpec
public import Proofs.Reasons.TypingWalkFinal

/-! The walk of the names (`Program.NameStep`) and the bit `named` of a position of the walk of the
ranking: the walk of the names reaches the path of a position exactly where the bit is set, and it
ends in the scope and the expression of the position. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

open Classical

/-- The step of the names from a position goes where the step of the ranking goes; the scope of the
body is that of the least element type of the operand. -/
theorem nameStep_of_kid {P : Program} {p q : RPos} {i : Nat} (hk : rkKid P p i = some q) :
    P.NameStep p.Γ p.e i q.Γ q.e := by
  obtain ⟨e', a', hpe, hpa, hqe, hqa, hqt, hqp, hbody, hplain, -⟩ := rkKid_spec hk
  refine ⟨hqe ▸ hpe, ?_⟩
  rcases hb : p.e.bodyOp? with _ | ⟨l, b⟩
  · simp only
    exact (hplain (by simp [hb])).1
  · simp only
    by_cases hi : i = 1
    · simp only [hi, ↓reduceIte]
      obtain ⟨E, al, hE, hal, hΓq, -⟩ := hbody l b hb hi
      exact ⟨E, leastElemOf_spec hE, hΓq⟩
    · simp only [hi, ↓reduceIte]
      exact (hplain (by simp [hb, hi])).1

/-- The step of the names from a position goes to the child. -/
theorem nameStep_det {P : Program} {p q : RPos} {i : Nat} (hk : rkKid P p i = some q)
    {Γ'' : Scope} {x : Expr} (hs : P.NameStep p.Γ p.e i Γ'' x) : Γ'' = q.Γ ∧ x = q.e := by
  obtain ⟨e', a', hpe, hpa, hqe, hqa, hqt, hqp, hbody, hplain, -⟩ := rkKid_spec hk
  obtain ⟨hs1, hs2⟩ := hs
  have hxe : x = q.e := by rw [hqe]; exact Option.some.inj (hs1.symm.trans hpe)
  rcases hb : p.e.bodyOp? with _ | ⟨l, b⟩
  · simp only [hb] at hs2
    obtain ⟨h1, h2⟩ := hplain (by simp [hb])
    exact ⟨hs2.trans h1.symm, hxe⟩
  · simp only [hb] at hs2
    by_cases hi : i = 1
    · simp only [hi, ↓reduceIte] at hs2
      obtain ⟨E', hE', hG⟩ := hs2
      obtain ⟨E, al, hE, hal, hΓq, -⟩ := hbody l b hb hi
      rw [leastElemOf_some hE'] at hE
      cases hE
      exact ⟨hG.trans hΓq.symm, hxe⟩
    · simp only [hi, ↓reduceIte] at hs2
      obtain ⟨h1, h2⟩ := hplain (by simp [hb, hi])
      exact ⟨hs2.trans h1.symm, hxe⟩

theorem names_walk {P : Program} {root : RPos} (hr : RItemOk P root) (hn : root.named = true)
    (hp : root.path = []) {q : RPos} (h : RReach P root q) :
    (q.named = true → Walk P.NameStep q.path root.Γ root.e q.Γ q.e) ∧
    (∀ Γn x, Walk P.NameStep q.path root.Γ root.e Γn x → q.named = true ∧ Γn = q.Γ ∧ x = q.e) := by
  induction h with
  | root =>
    rw [hp]
    refine ⟨fun _ => ⟨rfl, rfl⟩, fun Γn x hw => ?_⟩
    obtain ⟨h1, h2⟩ := hw
    exact ⟨hn, h1, h2⟩
  | @kid p q hrp hk ih =>
    obtain ⟨hok, -⟩ := RReach.ok hr hrp
    obtain ⟨i, hi⟩ := mem_rkKidList.mp hk
    have hq := (rkKid_inv hok.1 hok.2 hi).1
    obtain ⟨ihA, ihB⟩ := ih
    rw [hq]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hqn⟩ := rkKid_spec hi
    refine ⟨fun hqn' => ?_, fun Γn x hw => ?_⟩
    · exact (twalk_snoc _ p.path i _ _ _ _).mpr ⟨p.Γ, p.e, ihA (hqn ▸ hqn'), nameStep_of_kid hi⟩
    · obtain ⟨c1, n1, hw1, hs1⟩ := (twalk_snoc _ p.path i _ _ _ _).mp hw
      obtain ⟨hpn, rfl, rfl⟩ := ihB c1 n1 hw1
      obtain ⟨rfl, rfl⟩ := nameStep_det hi hs1
      exact ⟨hqn ▸ hpn, rfl, rfl⟩

theorem reach_named {P : Program} {root q : RPos} (h : RReach P root q)
    (hq : q.named = true) : root.named = true := by
  induction h with
  | root => exact hq
  | @kid p q hp hk ih =>
    apply ih
    obtain ⟨i, hi⟩ := mem_rkKidList.mp hk
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hqn⟩ := rkKid_spec hi
    exact hqn ▸ hq

/-- The flag of a failure of the ranking at the position, as `Ranked.SecondaryAt` says it. -/
def rkSec (P : Program) (A : Annotations) (q : RPos) : Prop :=
  q.a.parts.length ≠ q.e.parts.length ∨ Ranked.Unsupported P A q.Γ q.e q.a ∨
    (q.named = true ∧ ∃ l fb, q.e = .given l fb ∧ P.memberTy q.Γ.definition l = none)

theorem secondaryAt_iff {P : Program} {A : Annotations} {d : Nat} {e : Expr} {a t : Ann}
    (hr : RItemOk P (rkRoot d e a t)) (hroot : ¬ Ranked P A ⟨d, []⟩ [] e a) {q : RPos}
    (hq : RReach P (rkRoot d e a t) q) (hin : RkInner P A q)
    (hu : ∀ q', RReach P (rkRoot d e a t) q' → q'.path = q.path → q' = q) :
    Ranked.SecondaryAt P A ⟨d, []⟩ e a q.path ↔ rkSec P A q := by
  have hfail : Ranked.FailsAt P A ⟨d, []⟩ e a q.path :=
    (failsAt_iff hr q.path).mpr ⟨hroot, q, hq, rfl, hin⟩
  unfold Ranked.SecondaryAt rkSec
  constructor
  · rintro (⟨-, c, n, hw, hinn, hQ⟩ | ⟨-, hfit, hnb⟩)
    · obtain ⟨q', hq', hp, rfl, rfl⟩ := reach_of_rkWalk q.path (rkRoot d e a t) hr c n hw
      have : q' = q := hu q' hq' (by simpa [rkRoot] using hp)
      subst this
      rcases hQ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · obtain ⟨Γ', x, hw, hg, hnu⟩ := hnb
      have hnames := names_walk hr (by simp [rkRoot, hfit]) (by simp [rkRoot]) hq
      obtain ⟨hn, rfl, rfl⟩ := hnames.2 Γ' x hw
      refine Or.inr (Or.inr ⟨hn, ?_⟩)
      cases hx : q.e with
      | given l fb =>
        refine ⟨l, fb, rfl, ?_⟩
        rw [hx] at hnu
        simp only [Program.NameUsed, Program.NameOk] at hnu
        simpa using hnu
      | _ => rw [hx] at hg; exact hg.elim
  · rintro (h | h | ⟨hn, l, fb, hx, hm⟩)
    · exact Or.inl ⟨hroot, (q.Γ, q.ops), (q.e, q.a),
        rkWalk_of_reach hr hq q.path (by simp [rkRoot]), innermost_iff.mpr hin, Or.inr h⟩
    · exact Or.inl ⟨hroot, (q.Γ, q.ops), (q.e, q.a),
        rkWalk_of_reach hr hq q.path (by simp [rkRoot]), innermost_iff.mpr hin, Or.inl h⟩
    · have hrn := reach_named hq hn
      have hfit : Ann.Fits a e := by simpa [rkRoot] using hrn
      have hnames := names_walk hr hrn (by simp [rkRoot]) hq
      refine Or.inr ⟨hfail, hfit, q.Γ, q.e, hnames.1 hn, ?_, ?_⟩
      · rw [hx]; trivial
      · rw [hx]
        simp only [Program.NameUsed, Program.NameOk]
        simp [hm]

end Lemma.Link
