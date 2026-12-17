module
public import Proofs.TypeSound.P_OccA

@[expose] public section

namespace Lemma.Ir

/-- The roots of a definition: the expression of each member and the size of each row of each table. -/
theorem Definition.mem_roots {A : Annotations} {d : Nat} {D : Definition} {r : Expr × Ann} :
    r ∈ D.roots A d ↔ (∃ m ∈ D.members, r = (m.expr, A.member d m.label)) ∨
      ∃ t ∈ D.tables, ∃ r' ∈ t.rows, r = (r'.size, A.size d t.measure r'.name) := by
  simp only [Definition.roots, Definition.rootsOf, List.map_append, List.map_map, List.map_flatMap,
    List.mem_append, List.mem_map, List.mem_flatMap, Function.comp_apply]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨t, ht, r', hr', rfl⟩)
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨t, ht, r', hr', rfl⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨t, ht, r', hr', rfl⟩)
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨t, ht, r', hr', rfl⟩


open Classical

theorem sizeOf_fst_lt {α β : Type} [SizeOf α] [SizeOf β] {l : List (α × β)} {a : α × β}
    (h : a ∈ l) : SizeOf.sizeOf a.1 < SizeOf.sizeOf l := by
  have := List.sizeOf_lt_of_mem h
  obtain ⟨x, y⟩ := a
  simp at this ⊢
  omega

theorem sizeOf_snd_lt {α β : Type} [SizeOf α] [SizeOf β] {l : List (α × β)} {a : α × β}
    (h : a ∈ l) : SizeOf.sizeOf a.2 < SizeOf.sizeOf l := by
  have := List.sizeOf_lt_of_mem h
  obtain ⟨x, y⟩ := a
  simp at this ⊢
  omega

theorem Expr.sizeOf_lt_of_mem_parts {e p : Expr} (h : p ∈ e.parts) : SizeOf.sizeOf p < SizeOf.sizeOf e := by
  cases e <;> simp only [Expr.parts, List.not_mem_nil, List.mem_cons, List.mem_map,
    List.mem_flatMap, Option.mem_toList] at h <;> simp
  case given =>
    subst h; simp; omega
  case apply =>
    obtain ⟨a, ha, rfl⟩ := h
    have := sizeOf_snd_lt ha; omega
  case unit =>
    obtain ⟨a, ha, rfl⟩ := h
    have := sizeOf_fst_lt ha; omega
  case choose =>
    rcases h with rfl | ⟨a, ha, h⟩
    · omega
    · rcases h with rfl | rfl | h
      · have := sizeOf_fst_lt ha; omega
      · have := sizeOf_snd_lt ha; omega
      · exact h.elim
  case lookup =>
    rcases h with rfl | h
    · omega
    · have := List.sizeOf_lt_of_mem h; omega
  all_goals first
    | (have := List.sizeOf_lt_of_mem h; omega)
    | (rcases h with rfl | rfl | h <;> first | omega | exact h.elim)

theorem zipIdx_mem {α : Type} {l : List α} {x : α} {i n : Nat} (h : (x, i) ∈ l.zipIdx n) :
    x ∈ l := by
  induction l generalizing n with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.zipIdx_cons] at h
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      simp [h.1]
    · exact List.mem_cons_of_mem _ (ih h)

theorem exists_zipIdx {α : Type} {l : List α} {x : α} (n : Nat) (h : x ∈ l) :
    ∃ i, (x, i) ∈ l.zipIdx n := by
  induction l generalizing n with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.zipIdx_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨n, by simp⟩
    · obtain ⟨i, hi⟩ := ih (n + 1) h
      exact ⟨i, List.mem_cons_of_mem _ hi⟩

theorem Expr.children_part {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool} (h : c ∈ Expr.children F b a e) :
    (c.1, c.2.1) ∈ e.parts.zip a.parts := by
  unfold Expr.children at h
  split at h
  · rename_i hb
    split at h
    · rename_i l body al ab hp hq
      rw [hp, hq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      simpa using hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    simpa using hq

theorem Expr.children_cover {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {q : Expr × Ann} (h : q ∈ e.parts.zip a.parts) :
    ∃ c ∈ Expr.children F b a e, c.1 = q.1 ∧ c.2.1 = q.2 := by
  unfold Expr.children
  split
  · rename_i hb
    split
    · rename_i l body al ab hp hq
      rw [hp, hq] at h
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨(l, al, F, b), by simp, rfl, rfl⟩
      · exact ⟨(body, ab, al.total + F, true), by simp, rfl, rfl⟩
    · exact ⟨(q.1, q.2, F, b), List.mem_map.mpr ⟨q, h, rfl⟩, rfl, rfl⟩
  · exact ⟨(q.1, q.2, F, b), List.mem_map.mpr ⟨q, h, rfl⟩, rfl, rfl⟩

theorem Expr.children_size {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool} (h : c ∈ Expr.children F b a e) : SizeOf.sizeOf c.1 < SizeOf.sizeOf e :=
  Expr.sizeOf_lt_of_mem_parts (List.of_mem_zip (Expr.children_part h)).1

theorem Expr.occFuel_succ (k F : Nat) (b : Bool) (a : Ann) (e : Expr) :
    Expr.occFuel (k + 1) F b a e = (e, F, b, a) :: (Expr.children F b a e).flatMap fun c =>
      Expr.occFuel k c.2.2.1 c.2.2.2 c.2.1 c.1 := rfl

theorem Expr.occFuel_size : ∀ (n : Nat) (r : Expr) (F : Nat) (b : Bool) (a : Ann)
    (x : Expr × Nat × Bool × Ann), x ∈ Expr.occFuel n F b a r → SizeOf.sizeOf x.1 ≤ SizeOf.sizeOf r
  | 0, r, F, b, a, x, h => by simp [Expr.occFuel] at h
  | k + 1, r, F, b, a, x, h => by
    rw [Expr.occFuel_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact le_refl _
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp h
      have := Expr.occFuel_size k c.1 _ _ _ x hx
      have := Expr.children_size hc
      omega

theorem Expr.occFuel_child : ∀ (n : Nat) (r : Expr) (F : Nat) (b : Bool) (a : Ann)
    (x : Expr × Nat × Bool × Ann), SizeOf.sizeOf r < n → x ∈ Expr.occFuel n F b a r →
    ∀ c ∈ Expr.children x.2.1 x.2.2.1 x.2.2.2 x.1,
      (c.1, c.2.2.1, c.2.2.2, c.2.1) ∈ Expr.occFuel n F b a r
  | 0, r, F, b, a, x, hn, h => by omega
  | k + 1, r, F, b, a, x, hn, h => by
    intro c hc
    rw [Expr.occFuel_succ] at h ⊢
    rcases List.mem_cons.mp h with rfl | h
    · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)
      have : SizeOf.sizeOf c.1 < SizeOf.sizeOf r := Expr.children_size hc
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Expr.occFuel_succ]
      exact List.mem_cons_self
    · obtain ⟨c1, hc1, hx⟩ := List.mem_flatMap.mp h
      have h1 := Expr.children_size hc1
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c1, hc1, ?_⟩)
      exact Expr.occFuel_child k c1.1 _ _ _ x (by omega) hx c hc

theorem Expr.mem_occ_child {r : Expr} {a : Ann} {x : Expr × Nat × Bool × Ann}
    (h : x ∈ Expr.occ 0 a r) {c : Expr × Ann × Nat × Bool}
    (hc : c ∈ Expr.children x.2.1 x.2.2.1 x.2.2.2 x.1) :
    (c.1, c.2.2.1, c.2.2.2, c.2.1) ∈ Expr.occ 0 a r :=
  Expr.occFuel_child _ r 0 false a x (Nat.lt_succ_self _) h c hc

/-- The occurrences of a derivation are among those of a root of the definition. -/
theorem occ_reach {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (h : Occ P A d Γ ns e a) :
    ¬ e.IsSizeOf → ∃ D, P.definitions[d]? = some D ∧ ∃ r ∈ D.roots A d,
      (∃ F b, (e, F, b, a) ∈ Expr.occ 0 r.2 r.1) ∧
      ((Γ = ⟨d, []⟩ ∧ ns = [] ∧ e = r.1 ∧ a = r.2) ∨ SizeOf.sizeOf e < SizeOf.sizeOf r.1) := by
  have key : ∀ {e' : Expr} {a' : Ann} {p : Expr} {pa : Ann}, (∃ D, P.definitions[d]? = some D ∧ ∃ r ∈ D.roots A d,
      (∃ F b, (e', F, b, a') ∈ Expr.occ 0 r.2 r.1)) → (p, pa) ∈ e'.parts.zip a'.parts →
      ∃ D, P.definitions[d]? = some D ∧ ∃ r ∈ D.roots A d,
      (∃ F b, (p, F, b, pa) ∈ Expr.occ 0 r.2 r.1) ∧ SizeOf.sizeOf p < SizeOf.sizeOf r.1 := by
    intro e' a' p pa ⟨D, hD, r, hr, F, b, hm⟩ hp
    obtain ⟨c, hc, h1, h2⟩ := Expr.children_cover (F := F) (b := b) hp
    have hsz := Expr.occFuel_size _ _ _ _ _ _ hm
    have := Expr.sizeOf_lt_of_mem_parts (List.of_mem_zip hp).1
    refine ⟨D, hD, r, hr, ⟨c.2.2.1, c.2.2.2, ?_⟩, by simp only at hsz; omega⟩
    have := Expr.mem_occ_child hm hc
    simp only at h1 h2
    rw [h1, h2] at this
    exact this
  have hne : ∀ {e : Expr} {p : Expr}, p ∈ e.parts → ¬ e.IsSizeOf := by
    intro e p hp hs
    cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp
  induction h with
  | @member D m hD hm =>
    intro _
    refine ⟨D, hD, (m.expr, A.member d m.label), ?_, ⟨0, false, ?_⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact Definition.mem_roots.mpr (Or.inl ⟨m, hm, rfl⟩)
    · simp [Expr.occ, Expr.occFuel_succ]
  | sizeOf hD ht hr => intro hs; exact absurd trivial hs
  | @size D t r hD ht hr =>
    intro _
    refine ⟨D, hD, (r.size, A.size d t.measure r.name), ?_, ⟨0, false, ?_⟩,
      Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact Definition.mem_roots.mpr (Or.inr ⟨t, ht, r, hr, rfl⟩)
    · simp [Expr.occ, Expr.occFuel_succ]
  | @part Γ ns e p a pa ho hp hn hg ih =>
    intro _
    obtain ⟨D, hD, r, hr, hm, -⟩ := ih (hne (List.of_mem_zip hp).1)
    obtain ⟨D, hD, r, hr, hm, hs⟩ := key ⟨D, hD, r, hr, hm⟩ hp
    exact ⟨D, hD, r, hr, hm, Or.inr hs⟩
  | @operand Γ ns e l b a al ab ho hb hp ih =>
    intro _
    have : (l, al) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, hD, r, hr, hm, -⟩ := ih (hne (List.of_mem_zip this).1)
    obtain ⟨D, hD, r, hr, hm, hs⟩ := key ⟨D, hD, r, hr, hm⟩ this
    exact ⟨D, hD, r, hr, hm, Or.inr hs⟩
  | @body Γ ns e l b a al ab E ho hb hp hT T₀ hb' ih =>
    intro _
    have : (b, ab) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, hD, r, hr, hm, -⟩ := ih (hne (List.of_mem_zip this).1)
    obtain ⟨D, hD, r, hr, hm, hs⟩ := key ⟨D, hD, r, hr, hm⟩ this
    exact ⟨D, hD, r, hr, hm, Or.inr hs⟩
  | @fallback Γ ns l fb a pa f ho hp ih =>
    intro _
    obtain ⟨D, hD, r, hr, hm, -⟩ := ih (by simp [Expr.IsSizeOf])
    have : (f, pa) ∈ (Expr.given l fb).parts.zip a.parts := by simpa [Expr.parts] using hp
    obtain ⟨D, hD, r, hr, hm, hs⟩ := key ⟨D, hD, r, hr, hm⟩ this
    exact ⟨D, hD, r, hr, hm, Or.inr hs⟩

theorem Setup.definitionOk {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {d : Nat} {D : Definition} (hD : c.prog.definitions[d]? = some D) :
    c.prog.DefinitionOk A d D :=
  hS.planned.haccepted.htyped.2.2 d D hD

theorem WellTyped.given_root {P : Program} {A : Annotations} (typed : WellTyped P A)
    {d : Nat} {Γ : Scope} {ns : List Nat} {l : Nat} {fb : Option Expr} {a : Ann}
    (ho : Occ P A d Γ ns (.given l fb) a) :
    Γ = ⟨d, []⟩ ∧ ns = [] ∧ a = A.member d l ∧ ∃ (D : Definition) (m : MemberDecl),
      P.definitions[d]? = some D ∧ m ∈ D.members ∧ m.expr = .given l fb ∧ m.label = l := by
  obtain ⟨D, hD, r, hr, ⟨F, b, hm⟩, hinv⟩ := occ_reach ho (by simp [Expr.IsSizeOf])
  have hdef := typed.2.2 d D hD
  rcases Definition.mem_roots.mp hr with ⟨m, hmD, rfl⟩ | ⟨t, ht, r', hr', rfl⟩
  · have hmo := hdef.2.1 m hmD
    have h5 := hmo.2.2.2.2.1 _ hm
    have h6 := hmo.2.2.2.2.2.1
    have heq : Expr.given l fb = m.expr := h5 trivial
    rcases hinv with ⟨hΓ, hns, -, ha⟩ | hlt
    · have hl : l = m.label := h6 l fb heq.symm
      subst hl
      exact ⟨hΓ, hns, ha, D, m, hD, hmD, heq.symm, rfl⟩
    · simp only at hlt
      rw [heq] at hlt
      exact absurd hlt (lt_irrefl _)
  · have hso := hdef.2.2 t ht r' hr'
    exact absurd (List.any_eq_true.mpr ⟨_, hm, decide_eq_true (show Expr.IsGiven (Expr.given l fb) from trivial)⟩) hso.2.2.1

theorem occGivenRoot : OccGivenRoot :=
  fun _ _ _ _ _ _ _ _ _ hS ho => hS.planned.haccepted.htyped.given_root ho

theorem Expr.children_flag_true {F : Nat} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool} (h : c ∈ Expr.children F true a e) : c.2.2.2 = true := by
  unfold Expr.children at h
  split at h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      rfl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    rfl

theorem Expr.occFuel_flag_true : ∀ (n : Nat) (e : Expr) (F : Nat) (a : Ann)
    (x : Expr × Nat × Bool × Ann), x ∈ Expr.occFuel n F true a e → x.2.2.1 = true
  | 0, e, F, a, x, h => by simp [Expr.occFuel] at h
  | k + 1, e, F, a, x, h => by
    rw [Expr.occFuel_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp h
      have := Expr.children_flag_true hc
      have h2 : c.2.2.2 = true := this
      rw [h2] at hx
      exact Expr.occFuel_flag_true k c.1 _ _ x hx

theorem Expr.fits_child {a : Ann} {e : Expr} (hF : Ann.Fits a e) {F : Nat} {b : Bool}
    {c : Expr × Ann × Nat × Bool} (hc : c ∈ Expr.children F b a e) : Ann.Fits c.2.1 c.1 := by
  cases hF with
  | node hl h =>
    rw [← List.zip_swap] at h
    exact h (c.2.1, c.1) (List.mem_map.mpr ⟨_, Expr.children_part hc, rfl⟩)

theorem occ_child {P : Program} {A : Annotations} {d : Nat} {e : Expr} {a : Ann}
    (hF : Ann.Fits a e) (ho : Occ P A d ⟨d, []⟩ [] e a) {F : Nat}
    {c : Expr × Ann × Nat × Bool} (hc : c ∈ Expr.children F false a e) (hfl : c.2.2.2 = false) :
    Occ P A d ⟨d, []⟩ [] c.1 c.2.1 := by
  have hpart := Expr.children_part hc
  cases hb : e.bodyOp? with
  | some v =>
    obtain ⟨l, b⟩ := v
    have hp := Expr.parts_of_bodyOp hb
    obtain ⟨al, ab, hap⟩ : ∃ al ab, a.parts = [al, ab] := by
      cases hF with
      | node hl _ =>
        rw [hp] at hl
        obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hl
        exact ⟨x, y, hxy⟩
    unfold Expr.children at hc
    simp only [hb, hp, hap] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Occ.operand ho hb hap
    · simp at hfl
  | none =>
    by_cases hg : e.IsGiven
    · obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = Expr.given l fb := by
        cases e <;> first | exact ⟨_, _, rfl⟩ | exact absurd hg (by simp [Expr.IsGiven])
      exact Occ.fallback ho (by simpa [Expr.parts] using hpart)
    · exact Occ.part ho hpart hb hg

theorem occFuel_occ {P : Program} {A : Annotations} {d : Nat} :
    ∀ (n : Nat) (e : Expr) (F : Nat) (a : Ann), Ann.Fits a e → Occ P A d ⟨d, []⟩ [] e a →
      ∀ x ∈ Expr.occFuel n F false a e, x.2.2.1 = false → Occ P A d ⟨d, []⟩ [] x.1 x.2.2.2
  | 0, e, F, a, _, _, x, h, _ => by simp [Expr.occFuel] at h
  | k + 1, e, F, a, hF, ho, x, h, hx => by
    rw [Expr.occFuel_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ho
    · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp h
      have hfl : c.2.2.2 = false := by
        by_contra hne
        have : c.2.2.2 = true := by simpa using hne
        rw [this] at hxc
        rw [Expr.occFuel_flag_true k _ _ _ x hxc] at hx
        exact absurd hx (by simp)
      exact occFuel_occ k c.1 _ c.2.1 (Expr.fits_child hF hc) (occ_child hF ho hc hfl) x
        (by rw [hfl] at hxc; exact hxc) hx

theorem Shaped.occOfOccs {P : Program} {A : Annotations} (shaped : Shaped P A)
    {d : Nat} {D : Definition} {o : Expr × Nat × Bool × Ann}
    (hD : P.definitions[d]? = some D) (ho : o ∈ D.occs A d 0) (hfl : o.2.2.1 = false) :
    Occ P A d ⟨d, []⟩ [] o.1 o.2.2.2 := by
  obtain ⟨r, hr, hmo⟩ := List.mem_flatMap.mp ho
  have hfit := shaped d D hD r (by simpa [Definition.roots] using hr)
  have hr' := Definition.mem_roots.mp hr
  have hroot : Occ P A d ⟨d, []⟩ [] r.1 r.2 := by
    rcases hr' with ⟨m, hm, rfl⟩ | ⟨t, ht, r', hr'', rfl⟩
    · exact Occ.member hD hm
    · exact Occ.size hD ht hr''
  exact occFuel_occ _ r.1 0 r.2 hfit hroot o hmo hfl

theorem occOfOccs : OccOfOccs :=
  fun _ _ _ _ _ _ hS hD ho hfl => hS.planned.haccepted.hshaped.occOfOccs hD ho hfl

end Lemma.Ir
