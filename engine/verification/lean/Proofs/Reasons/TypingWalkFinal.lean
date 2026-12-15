module
public import Proofs.Reasons.TypingHasWalk
public import Proofs.Reasons.TypingWalkQueue

/-! The walks that lead to an item, and the failures of the typing at the items that have no child. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

open Classical

theorem twalk_snoc {C N : Type} (step : C → N → Nat → C → N → Prop) (ns : List Nat) (i : Nat) :
    ∀ (c : C) (n : N) (c' : C) (n' : N), Walk step (ns ++ [i]) c n c' n' ↔
      ∃ c1 n1, Walk step ns c n c1 n1 ∧ step c1 n1 i c' n' := by
  induction ns with
  | nil =>
    intro c n c' n'
    simp only [List.nil_append, Walk]
    constructor
    · rintro ⟨c1, n1, hs, h1, h2⟩; subst h1 h2; exact ⟨c, n, ⟨rfl, rfl⟩, hs⟩
    · rintro ⟨c1, n1, ⟨h1, h2⟩, hs⟩; subst h1 h2; exact ⟨c', n', hs, rfl, rfl⟩
  | cons j ns ih =>
    intro c n c' n'
    simp only [List.cons_append, Walk]
    constructor
    · rintro ⟨c1, n1, hs, h⟩
      obtain ⟨c2, n2, h2, h3⟩ := (ih c1 n1 c' n').mp h
      exact ⟨c2, n2, ⟨c1, n1, hs, h2⟩, h3⟩
    · rintro ⟨c2, n2, ⟨c1, n1, hs, h2⟩, h3⟩
      exact ⟨c1, n1, hs, (ih c1 n1 c' n').mpr ⟨c2, n2, h2, h3⟩⟩

/-- The walk of the names takes the step of the typing (`Program.NameStep` is `Program.TypeStep`),
and no other. -/
theorem alive_step {P : Program} {it : TItem} {i : Nat} {Γ' : Scope} {p : Expr}
    (hts : P.TypeStep it.Γ it.e i Γ' p) :
    P.NameStep it.Γ it.e i Γ' p ∧
    (∀ Γ'' p'', P.NameStep it.Γ it.e i Γ'' p'' → Γ'' = Γ' ∧ p'' = p) := by
  refine ⟨hts, fun Γ'' p'' hn => ?_⟩
  obtain ⟨h1, h2⟩ := (typeStep_iff _ _ _ _ _ _).mp hts
  obtain ⟨h1', h2'⟩ := (typeStep_iff _ _ _ _ _ _).mp hn
  exact ⟨Option.some.inj (h2'.symm.trans h2), Option.some.inj (h1'.symm.trans h1)⟩

/-- The walks of the typing and of the names that lead to an item. -/
theorem reach_walk {P : Program} {root : TItem} (hal : root.alive = true) {ns : List Nat}
    {it : TItem} (h : TReach P root ns it) :
    Walk P.TypeStep ns root.Γ root.e it.Γ it.e ∧
    (it.alive = true → Walk P.NameStep ns root.Γ root.e it.Γ it.e) ∧
    (∀ Γ' x', Walk P.NameStep ns root.Γ root.e Γ' x' → it.alive = true ∧ Γ' = it.Γ ∧ x' = it.e) := by
  induction h with
  | root =>
    refine ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun Γ' x' hw => ?_⟩
    obtain ⟨h1, h2⟩ := hw
    exact ⟨hal, h1, h2⟩
  | @kid ns it i k _ hk ih =>
    obtain ⟨ihT, ihA, ihB⟩ := ih
    obtain ⟨p, a', Γ', h1, h2, h3, hh, rfl⟩ := (kids_mem P it i k).mp hk
    have hts : P.TypeStep it.Γ it.e i Γ' p := (typeStep_iff _ _ _ _ _ _).mpr ⟨h1, h3⟩
    obtain ⟨hA, hB⟩ := alive_step hts
    refine ⟨?_, ?_, ?_⟩
    · exact (twalk_snoc _ ns i _ _ _ _).mpr ⟨it.Γ, it.e, ihT, hts⟩
    · intro hal'
      exact (twalk_snoc _ ns i _ _ _ _).mpr ⟨it.Γ, it.e, ihA hal', hA⟩
    · intro Γ'' x'' hw
      obtain ⟨c1, n1, hw1, hs1⟩ := (twalk_snoc _ ns i _ _ _ _).mp hw
      obtain ⟨hal1, rfl, rfl⟩ := ihB c1 n1 hw1
      obtain ⟨rfl, rfl⟩ := hB Γ'' x'' hs1
      exact ⟨hal1, rfl, rfl⟩

/-- A part of an item that has no type is a child. -/
theorem kid_of_step {P : Program} {it : TItem} (hf : Ann.Fits it.a it.e) {i : Nat} {Γ' : Scope}
    {p : Expr} (hts : P.TypeStep it.Γ it.e i Γ' p) (hh : ¬ Typed.Has P Γ' p) :
    ∃ k, (i, k) ∈ it.kids P ∧ k.Γ = Γ' ∧ k.e = p := by
  obtain ⟨h1, h3⟩ := (typeStep_iff _ _ _ _ _ _).mp hts
  obtain ⟨a', h2, -⟩ := fits_idx hf h1
  exact ⟨_, (kids_mem P it i _).mpr ⟨p, a', Γ', h1, h2, h3, hh, rfl⟩, rfl, rfl⟩

/-- The items that have no type have a walk to every failure at the end of a walk. -/
theorem walk_reach {P : Program} :
    ∀ (ns : List Nat) (r : TItem) (Γ : Scope) (n : Expr),
      Scope.WF P r.Γ → Ann.Fits r.a r.e → ¬ Typed.Has P r.Γ r.e →
      Walk P.TypeStep ns r.Γ r.e Γ n → ¬ Typed.Has P Γ n →
      ∃ k, TReach P r ns k ∧ k.Γ = Γ ∧ k.e = n := by
  intro ns
  induction ns with
  | nil =>
    intro r Γ n _ _ _ hw _
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨r, TReach.root, rfl, rfl⟩
  | cons i ns ih =>
    intro r Γ n hwf hfit hnh hw hno
    obtain ⟨Γ1, p1, hs, hw'⟩ := hw
    have hwf1 : Scope.WF P Γ1 := Scoped.type_walk_wf [i] r.Γ r.e Γ1 p1 ⟨Γ1, p1, hs, rfl, rfl⟩ hwf
    have hn1 : ¬ Typed.Has P Γ1 p1 := fun hh =>
      hno (Lemma.Ir.TyHas.has_walk ns Γ1 p1 Γ n hw' hwf1 hh)
    obtain ⟨k, hk, hkΓ, hke⟩ := kid_of_step hfit hs hn1
    have hfk := fits_kid hfit hk
    subst hkΓ hke
    obtain ⟨k', hk', h1, h2⟩ := ih k Γ n hwf1 hfk hn1 hw' hno
    have := TReach.append (TReach.kid (TReach.root : TReach P r [] r) hk) hk'
    exact ⟨k', by simpa using this, h1, h2⟩

theorem walk_final {P : Program} {root : TItem} {L : List (TItem × List Nat)}
    (hr : TRootOk P root) (hal : root.alive = true)
    (h : TBInv P root L L.length) :
    (∀ x ∈ L, x.1.kids P = [] → Typed.NoTypeAt P root.Γ root.e x.2 ∧
      (x.1.flag P = true ↔ Typed.SecondaryAt P root.Γ root.e x.2)) ∧
    (∀ ns, Typed.NoTypeAt P root.Γ root.e ns → ∃ x ∈ L, x.2 = ns ∧ x.1.kids P = []) := by
  constructor
  · intro x hx hk
    have hre := tbinv_sound h x hx
    obtain ⟨hwT, hwA, hwB⟩ := reach_walk hal hre
    obtain ⟨hwf, -, -, -, hfit, hnh, -⟩ := tReach_ok hr hre
    have hno : Typed.NoTypeAt P root.Γ root.e x.2 := by
      refine ⟨hr.2.2.2, x.1.Γ, x.1.e, hwT, hnh, fun i c' n' hs => ?_⟩
      by_contra hc
      obtain ⟨k', hk', -, -⟩ := kid_of_step hfit hs hc
      rw [hk] at hk'
      cases hk'
    refine ⟨hno, ?_⟩
    unfold Typed.SecondaryAt Program.NameBreaks TItem.flag
    constructor
    · intro hf
      have hf' : x.1.alive = true ∧ ¬ P.NameUsed x.1.Γ x.1.e := by simpa using hf
      exact ⟨hno, x.1.Γ, x.1.e, hwA hf'.1, trivial, hf'.2⟩
    · rintro ⟨-, Γ', x', hw, -, hnu⟩
      obtain ⟨ha, rfl, rfl⟩ := hwB Γ' x' hw
      simpa using And.intro ha hnu
  · intro ns hno
    obtain ⟨hn0, Γ, n, hw, hinn⟩ := hno
    obtain ⟨k, hk, hkΓ, hke⟩ := walk_reach ns root Γ n hr.1 hr.2.2.1 hr.2.2.2 hw hinn.1
    refine ⟨(k, ns), tbinv_closed h hk, rfl, ?_⟩
    by_contra hne
    obtain ⟨⟨i, k'⟩, hk'⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨p, a', Γ'', h1, h2, h3, hh, rfl⟩ := (kids_mem P k i k').mp hk'
    have hts : P.TypeStep k.Γ k.e i Γ'' p := (typeStep_iff _ _ _ _ _ _).mpr ⟨h1, h3⟩
    subst hkΓ hke
    exact hh (hinn.2 i Γ'' p hts)

end Lemma.Link
