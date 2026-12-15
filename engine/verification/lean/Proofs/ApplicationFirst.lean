module
public import Specification.Ir.Plan
public import Specification.Ir.Static

/-! The application with a name in a definition (`Program.application`) is the first of the
applications with that name in the order of the search (`Program.applicationsAt`), and for evidence
of the shape of the expressions (`Shaped`) these are the applications of `Program.ApplicationAt`:
the occurrences outside bodies of an expression are then its expressions outside bodies
(`Expr.occFuel_outside`). -/

@[expose] public section

namespace Lemma.Ir

private theorem bodyOp_parts' {e l b : Expr} (h : e.bodyOp? = some (l, b)) :
    e.parts = [l, b] := by
  cases e <;> simp [Expr.bodyOp?] at h <;> (obtain ⟨rfl, rfl⟩ := h; simp [Expr.parts])

private theorem children_flag' {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool} (h : c ∈ Expr.children F b a e) :
    c.2.2.2 = b ∨ c.2.2.2 = true := by
  unfold Expr.children at h
  split at h
  · split at h
    · simp at h
      rcases h with h | h <;> subst h <;> simp
    · simp only [List.mem_map] at h
      obtain ⟨p, _, rfl⟩ := h
      simp
  · simp only [List.mem_map] at h
    obtain ⟨p, _, rfl⟩ := h
    simp

private theorem occFuel_true' : ∀ (fuel F : Nat) (a : Ann) (e : Expr)
    (o : Expr × Nat × Bool × Ann), o ∈ Expr.occFuel fuel F true a e → o.2.2.1 = true
  | 0, F, a, e, o, h => by simp [Expr.occFuel] at h
  | fuel + 1, F, a, e, o, h => by
    simp only [Expr.occFuel, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨c, hc, ho⟩
    · rfl
    · have hf := children_flag' hc
      have : c.2.2.2 = true := by simpa using hf
      exact occFuel_true' fuel c.2.2.1 c.2.1 c.1 o (by rw [← this]; exact ho)

/-- For evidence of the shape of an expression, its occurrences outside bodies are its expressions
outside bodies, in their order. -/
theorem Expr.occFuel_outside (fuel : Nat) : ∀ (F : Nat) (a : Ann) (e : Expr), Ann.Fits a e →
    ((Expr.occFuel fuel F false a e).filter fun o => !o.2.2.1).map (·.1) =
      Expr.outsideFuel fuel e := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro F a e hfit
    have hl : ∀ (xs : List Expr) (as : List Ann), as.length = xs.length →
        (∀ p ∈ as.zip xs, Ann.Fits p.1 p.2) →
        ((xs.zip as).map fun p => (p.1, p.2, F, false)).flatMap (fun c =>
          ((Expr.occFuel fuel c.2.2.1 c.2.2.2 c.2.1 c.1).filter fun o => !o.2.2.1).map (·.1)) =
          xs.flatMap (Expr.outsideFuel fuel) := by
      intro xs
      induction xs with
      | nil => intros; rfl
      | cons x xs ihx =>
        intro as hlen hf
        match as, hlen with
        | y :: ys, hlen =>
          simp only [List.zip_cons_cons, List.map_cons, List.flatMap_cons]
          rw [ih F y x (hf (y, x) (by simp)),
            ihx ys (by simpa using hlen) (fun p hp => hf p (List.mem_cons_of_mem _ hp))]
    simp only [Expr.occFuel, Expr.outsideFuel, List.filter_cons, Bool.not_false, ↓reduceIte,
      List.map_cons, List.filter_flatMap, List.map_flatMap]
    congr 1
    obtain ⟨hlen, hfp⟩ : a.parts.length = e.parts.length ∧
        ∀ p ∈ a.parts.zip e.parts, Ann.Fits p.1 p.2 := by
      cases hfit with
      | node hl h => exact ⟨hl, h⟩
    unfold Expr.outsideParts
    cases hbo : e.bodyOp? with
    | none =>
      have hc : Expr.children F false a e = (e.parts.zip a.parts).map fun p => (p.1, p.2, F, false) := by
        unfold Expr.children; rw [hbo]
      rw [hc]
      exact hl e.parts a.parts hlen hfp
    | some lb =>
      obtain ⟨l, b'⟩ := lb
      have hparts := bodyOp_parts' hbo
      have hal : a.parts.length = 2 := by rw [hlen, hparts]; rfl
      obtain ⟨al, ab, hab⟩ : ∃ al ab, a.parts = [al, ab] := by
        match h : a.parts, hal with
        | [x, y], _ => exact ⟨x, y, rfl⟩
      have hc : Expr.children F false a e = [(l, al, F, false), (b', ab, al.total + F, true)] := by
        unfold Expr.children; rw [hbo]; simp only [hparts, hab]
      rw [hc]
      have hfl : Ann.Fits al l := by
        have := hfp (al, l) (by rw [hparts, hab]; simp)
        simpa using this
      have htrue : (Expr.occFuel fuel (al.total + F) true ab b').filter (fun o => !o.2.2.1) = [] :=
        List.filter_eq_nil_iff.mpr fun o ho => by
          simp [occFuel_true' fuel _ ab b' o ho]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, htrue, List.map_nil]
      exact ih F al l hfl

/-- For evidence of the shape of an expression, its occurrences outside bodies are its expressions
outside bodies (`Expr.outside`), in their order. -/
theorem Expr.occ_outside {a : Ann} {e : Expr} (hfit : Ann.Fits a e) :
    ((Expr.occ 0 a e).filter fun o => !o.2.2.1).map (·.1) = e.outside :=
  Expr.occFuel_outside _ 0 a e hfit

/-- The applications with a name in a definition, in the order of the search, read from the
occurrences outside bodies, for evidence of the shape of the expressions. -/
theorem Program.applicationsAt_occ {P : Program} {A : Annotations} (hsh : Shaped P A) (d n : Nat) :
    P.applicationsAt A d n =
      match P.definitions[d]? with
      | none => []
      | some D => (D.rootsOf A d).flatMap fun r => (Expr.occ 0 r.2.2 r.2.1).filterMap fun o =>
          match o.2.2.1, o.1 with
          | false, .apply f n' args => if n' = n then some (r.1, .apply f n' args) else none
          | _, _ => none := by
  unfold Program.applicationsAt
  cases hD : P.definitions[d]? with
  | none => rfl
  | some D =>
    simp only
    refine List.flatMap_congr fun r hr => ?_
    have hfit : Ann.Fits r.2.2 r.2.1 := hsh d D hD r.2 (List.mem_map.mpr ⟨r, hr, rfl⟩)
    rw [← Expr.occ_outside hfit, List.filterMap_map, List.filterMap_filter]
    congr 1
    funext o
    obtain ⟨x, F, b, an⟩ := o
    cases b
    · cases x <;> rfl
    · simp

/-- The applications in the order of the search are those of `Program.ApplicationAt`, for evidence
of the shape of the expressions. -/
theorem Program.mem_applicationsAt {P : Program} {A : Annotations} (hsh : Shaped P A) {d n : Nat}
    {x : Option Nat × Expr} : x ∈ P.applicationsAt A d n ↔ P.ApplicationAt A d n x.1 x.2 := by
  rw [Program.applicationsAt_occ hsh]
  unfold Program.ApplicationAt
  constructor
  · intro h
    split at h
    · simp at h
    · rename_i D hD
      obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨o, ho, hxo⟩ := List.mem_filterMap.mp hx
      refine ⟨D, hD, r, hr, ?_⟩
      split at hxo
      · rename_i f n' args hb he
        split at hxo
        · rename_i hn
          subst hn
          obtain rfl := Option.some.inj hxo
          exact ⟨rfl, o, ho, hb, he, f, args, rfl⟩
        · cases hxo
      · cases hxo
  · rintro ⟨D, hD, r, hr, hl, o, ho, hb, he, f, args, hx⟩
    rw [hD]
    refine List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨o, ho, ?_⟩⟩
    rw [hb, he, hx]
    simp only [↓reduceIte, Option.some.injEq]
    exact Prod.ext hl hx.symm

/-- The applications in the order of the search, for any evidence: an application with the name
`n` among the expressions outside bodies of a root of the definition. -/
theorem Program.mem_applicationsAt_outside {P : Program} {A : Annotations} {d n : Nat}
    {x : Option Nat × Expr} : x ∈ P.applicationsAt A d n ↔
      ∃ (D : Definition), P.definitions[d]? = some D ∧ ∃ r ∈ D.rootsOf A d, r.1 = x.1 ∧
        x.2 ∈ r.2.1.outside ∧ ∃ f args, x.2 = .apply f n args := by
  unfold Program.applicationsAt
  constructor
  · intro h
    split at h
    · simp at h
    · rename_i D hD
      obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp hx
      refine ⟨D, hD, r, hr, ?_⟩
      split at hxy
      · rename_i f n' args
        split at hxy
        · rename_i hn
          subst hn
          obtain rfl := Option.some.inj hxy
          exact ⟨rfl, hy, f, args, rfl⟩
        · cases hxy
      · cases hxy
  · rintro ⟨D, hD, r, hr, hl, hy, f, args, hx⟩
    rw [hD]
    refine List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨x.2, hy, ?_⟩⟩
    rw [hx]
    simp only [↓reduceIte, Option.some.injEq]
    exact Prod.ext hl hx.symm

/-- The application with a name in a definition is in a definition of the program, and is an
application with that name, for any evidence. -/
theorem Program.application_apply {P : Program} {A : Annotations} {d n : Nat} {l : Option Nat}
    {e : Expr} (h : P.application A d n = some (l, e)) :
    (∃ D, P.definitions[d]? = some D) ∧ ∃ f args, e = .apply f n args := by
  obtain ⟨D, hD, -, -, -, -, f, args, he⟩ :=
    Program.mem_applicationsAt_outside.mp (List.mem_of_head? h)
  exact ⟨⟨D, hD⟩, f, args, he⟩

/-- The application with a name in a definition is an application with that name in it, for
evidence of the shape of the expressions. -/
theorem Program.application_at {P : Program} {A : Annotations} (hsh : Shaped P A) {d n : Nat}
    {l : Option Nat} {e : Expr} (h : P.application A d n = some (l, e)) :
    P.ApplicationAt A d n l e :=
  (Program.mem_applicationsAt hsh).mp (List.mem_of_head? h)

/-- A definition with an application of a name has the application with that name, for evidence of
the shape of the expressions. -/
theorem Program.application_isSome {P : Program} {A : Annotations} (hsh : Shaped P A) {d n : Nat}
    {l : Option Nat} {e : Expr} (h : P.ApplicationAt A d n l e) :
    ∃ x, P.application A d n = some x := by
  have hm : (l, e) ∈ P.applicationsAt A d n := (Program.mem_applicationsAt hsh).mpr h
  unfold Program.application
  cases hl : P.applicationsAt A d n with
  | nil => rw [hl] at hm; cases hm
  | cons x xs => exact ⟨x, rfl⟩

end Lemma.Ir
