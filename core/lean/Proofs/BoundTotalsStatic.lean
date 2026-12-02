module
public import Proofs.BoundTotalsNodes

/-! The totals of the length bound (`Ranked`, `Long`, `Program.bound`), the static part: what the ranking says of
the occurrences of a root, and that a `given` is the root of its member. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Ann.Below.trans {a b c : Ann} (h : a.Below b) (h' : b.Below c) : a.Below c := by
  unfold Ann.Below at *
  omega

/-- An annotation is below another, or is it. -/
def Ann.BelowEq (a b : Ann) : Prop := a = b ∨ a.Below b

theorem Ann.BelowEq.trans {a b c : Ann} (h : a.BelowEq b) (h' : b.BelowEq c) : a.BelowEq c := by
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    · exact Or.inr h
    · exact Or.inr (h.trans h')

/-- A part of a ranked expression is ranked, below it, in a scope of the same definition. -/
theorem Ranked.part {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {e : Expr} {a : Ann} (h : Ranked P A Γ ops e a) {i : Nat} {p : Expr} {pa : Ann}
    (hp : e.parts[i]? = some p) (hpa : a.parts[i]? = some pa) :
    pa.Below a ∧ ∃ (Γ' : Scope) (ops' : List (Nat × Nat)), Γ'.definition = Γ.definition ∧
      Ranked P A Γ' ops' p pa := by
  have hz : ∀ {xs : List Expr}, xs[i]? = some p → a.parts[i]? = some pa →
      (p, pa) ∈ xs.zip a.parts := fun h1 h2 =>
    List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨h1, h2⟩⟩
  cases h with
  | plain hpl hl hb hr =>
    exact ⟨hb _ (hz hp hpa), Γ, ops, rfl, hr _ (hz hp hpa)⟩
  | name hp' hb => simp [hp'] at hpa
  | binder hp' h => simp [hp'] at hpa
  | project hp' hb hr hd =>
    simp only [Expr.parts] at hp
    rw [hp'] at hpa
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hpa
      subst hp; subst hpa
      exact ⟨hb, Γ, ops, rfl, hr⟩
    | succ i => simp at hp
  | apply hl hb hr hk =>
    simp only [Expr.parts, List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨arg, harg, rfl⟩ := hp
    have hmem : (arg, pa) ∈ _ := List.mem_iff_getElem?.mpr
      ⟨i, List.getElem?_zip_eq_some.mpr ⟨harg, hpa⟩⟩
    exact ⟨hb _ hmem, Γ, ops, rfl, hr _ hmem⟩
  | unit hl hb hr hss ht hu =>
    simp only [Expr.parts, List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    have hmem : (f, pa) ∈ _ := List.mem_iff_getElem?.mpr
      ⟨i, List.getElem?_zip_eq_some.mpr ⟨hf, hpa⟩⟩
    exact ⟨hb _ hmem, Γ, ops, rfl, hr _ hmem⟩
  | given hT hl hfb hfr =>
    have hmem : (p, pa) ∈ _ := hz hp hpa
    exact ⟨Or.inl (hfb _ hmem), Γ, ops, rfl, hfr _ hmem⟩
  | @body _ _ e l b E a al ab ho hp' hbl hbb hl hT _ _ hb =>
    have hpe := Expr.parts_of_bodyOp ho
    rw [hpe] at hp
    rw [hp'] at hpa
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hpa
      subst hp; subst hpa
      exact ⟨hbl, Γ, ops, rfl, hl⟩
    | succ i =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hpa
        subst hp; subst hpa
        exact ⟨hbb, Γ.push (.elem E), (al.rank, al.layer) :: ops, rfl, hb⟩
      | succ i => simp at hp
  | keyed hx hp' hb hr hT hs hk =>
    rw [hp'] at hpa
    rcases hx with rfl | rfl <;>
    · simp only [Expr.parts] at hp
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hpa
        subst hp; subst hpa
        exact ⟨hb, Γ, ops, rfl, hr⟩
      | succ i => simp at hp

namespace BoundProof

theorem kids_part (M : Memo) {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool × Finset Frame} (hc : c ∈ Expr.kids M S F b a e) :
    ∃ i : Nat, e.parts[i]? = some c.1 ∧ a.parts[i]? = some c.2.1 := by
  have : (c.1, c.2.1, c.2.2.1, c.2.2.2.1) ∈ Expr.children F b a e := by
    rw [← kids_map M S F b a e]
    exact List.mem_map_of_mem hc
  have h := Expr.children_part this
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_zip_eq_some] at hi
  exact ⟨i, hi⟩

/-- Every occurrence of a ranked root is ranked, and not above it. -/
theorem occS_ranked (M : Memo) {P : Program} {A : Annotations} :
    ∀ (k : Nat) (e : Expr) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (Γ : Scope)
    (ops : List (Nat × Nat)) (n : Nd), Ranked P A Γ ops e a → n ∈ Expr.occS M k S F b a e →
    ∃ (Γ' : Scope) (ops' : List (Nat × Nat)), Γ'.definition = Γ.definition ∧
      Ranked P A Γ' ops' n.1 n.2.2.2.1 ∧ n.2.2.2.1.BelowEq a
  | 0, e, S, F, b, a, Γ, ops, n, hR, h => by simp [Expr.occS] at h
  | k + 1, e, S, F, b, a, Γ, ops, n, hR, h => by
    simp only [Expr.occS] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Γ, ops, rfl, hR, Or.inl rfl⟩
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨i, hi1, hi2⟩ := kids_part M hc
      obtain ⟨hb, Γ', ops', hΓ, hR'⟩ := hR.part hi1 hi2
      obtain ⟨Γ'', ops'', hΓ', hR'', hle⟩ := occS_ranked M k c.1 _ _ _ _ Γ' ops' n hR' hx
      exact ⟨Γ'', ops'', by rw [hΓ', hΓ], hR'', hle.trans (Or.inr hb)⟩

theorem mem_rootsOf {A : Annotations} {d : Nat} {D : Definition} {ro : Option Nat × Expr × Ann} :
    ro ∈ D.rootsOf A d ↔ (∃ m ∈ D.members, ro = (some m.label, m.expr, A.member d m.label)) ∨
      ∃ t ∈ D.tables, ∃ r ∈ t.rows, ro = (none, r.size, A.size d t.measure r.name) := by
  unfold Definition.rootsOf
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨t, ht, r, hr, rfl⟩)
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨t, ht, r, hr, rfl⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨t, ht, r, hr, rfl⟩)
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨t, ht, r, hr, rfl⟩

/-- A `given` among the occurrences of a root is the root of its member, with the frames of the root. -/
theorem given_node_root {P : Program} {A : Annotations} (hw : WellTyped P A) {d : Nat}
    {D : Definition} (hD : P.definitions[d]? = some D) {ro : Option Nat × Expr × Ann}
    (hro : ro ∈ D.rootsOf A d) (M : Memo) (I : Finset Instance) (F0 : Nat) {n : Nd}
    (hn : n ∈ rootNodes M I F0 ro) (hg : n.1.IsGiven) :
    n = (ro.2.1, F0, false, ro.2.2, rootFrames I ro.1) ∧
      ∃ l fb, ro.2.1 = .given l fb ∧ ro.1 = some l ∧ ro.2.2 = A.member d l := by
  have hproj := occS_proj M hn
  obtain ⟨o', ho', ho'e⟩ := occFuel_indep _ ro.2.1 F0 0 false false ro.2.2 _ hproj
  have hok := hw.2.2 d D hD
  rcases mem_rootsOf.mp hro with ⟨m, hm, rfl⟩ | ⟨t, ht, r, hr, rfl⟩
  · have hmo := hok.2.1 m hm
    obtain ⟨-, -, -, -, h5, h5', -, -⟩ := hmo
    have hge : o'.1 = m.expr := h5 o' ho' (by rw [ho'e]; exact hg)
    have hn1 : n.1 = m.expr := by rw [← hge, ho'e]
    rcases occS_head_or_smaller M _ _ _ _ _ _ n hn with hh | hs
    · refine ⟨hh, ?_⟩
      have hgm : m.expr.IsGiven := hn1 ▸ hg
      obtain ⟨l, fb, hlfb⟩ : ∃ l fb, m.expr = .given l fb := by
        cases hx : m.expr <;> simp_all [Expr.IsGiven]
      exact ⟨l, fb, hlfb, by rw [h5' l fb hlfb], by rw [h5' l fb hlfb]⟩
    · exact absurd hn1 (by
        intro h
        have : SizeOf.sizeOf n.1 < SizeOf.sizeOf m.expr := hs
        rw [h] at this
        exact lt_irrefl _ this)
  · exfalso
    have hso := hok.2.2 t ht r hr
    obtain ⟨-, -, hng, -⟩ := hso
    apply hng
    rw [List.any_eq_true]
    exact ⟨o', ho', by simpa [ho'e] using hg⟩

end BoundProof

end Lemma.Ir
