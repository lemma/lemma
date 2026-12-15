module

public import Proofs.Reports.PrimaryWalk

/-! `ReportsPrimary`: the chains. Each secondary report with a cause that has a Secondary arm is
traced to a report that is primary: a scope cause (no Secondary arm), a typing cause that is not
secondary, or a measure cause. -/

@[expose] public section

namespace Lemma.Ir

namespace Primary

open Classical

variable {P : Program} {A : Annotations} {L : Limits}

/-- A report whose cause holds and is not secondary is a primary report. -/
theorem mk_primary {s : Spot} {k : Rejection} {c : Reason} (hf : Spot.Fails P A L k s c)
    (hin : c.InExpression → ¬ P.TooManyOccurrences A) (hw : c.WalksExpression → Spot.RootFits P A s)
    (hns : ¬ Spot.Secondary P A L k s c) :
    ∃ r ∈ Reports P A L, r.secondary = false :=
  ⟨⟨s, k, c, false⟩, ⟨hf, hin, hw, by simpa using hns⟩, rfl⟩

/-- The evidence of the expression at a spot does not fit it: its `annotationShape` cause is a
primary report, a scope cause that is never secondary. -/
theorem shape_primary {s : Spot} (hn : ¬ Spot.RootFits P A s) (hT : ¬ P.TooManyOccurrences A) :
    ∃ r ∈ Reports P A L, r.secondary = false := by
  obtain ⟨ns, hns⟩ := shape_fails (L := L) hn
  refine mk_primary hns (fun _ => hT) (fun h => absurd h (by simp [Reason.WalksExpression])) ?_
  cases s <;> simp [Spot.Secondary]

/-- A scope cause in the expression of a member is never secondary: it is a primary report, or its
evidence does not fit and the shape cause is. -/
theorem scope_member {d l : Nat} {D : Definition} {m : MemberDecl} {c : Reason}
    (hD : P.definitions[d]? = some D) (hm : D.member l = some m)
    (hf : P.ScopeFails A d m.expr (A.member d l) c) (hT : ¬ P.TooManyOccurrences A) :
    ∃ r ∈ Reports P A L, r.secondary = false := by
  by_cases hfit : Spot.RootFits P A (.member d l)
  · exact mk_primary (L := L) (s := .member d l) (k := .scope) ⟨D, m, hD, hm, hf⟩ (fun _ => hT)
      (fun _ => hfit) (by simp [Spot.Secondary])
  · exact shape_primary hfit hT

/-- A scope cause in the size of a unit is never secondary: it is a primary report, or its
evidence does not fit and the shape cause is. -/
theorem scope_size {d m u : Nat} {D : Definition} {t : Table} {r : UnitRow} {c : Reason}
    (hD : P.definitions[d]? = some D) (ht : t ∈ D.tables) (hm : t.measure = m) (hr : r ∈ t.rows)
    (hu : r.name = u) (hf : P.ScopeFails A d r.size (A.size d m u) c) (hT : ¬ P.TooManyOccurrences A) :
    ∃ r ∈ Reports P A L, r.secondary = false := by
  by_cases hfit : Spot.RootFits P A (.size d m u)
  · exact mk_primary (L := L) (s := .size d m u) (k := .scope) ⟨D, t, r, hD, ht, hm, hr, hu, hf⟩
      (fun _ => hT) (fun _ => hfit) (by simp [Spot.Secondary])
  · exact shape_primary hfit hT

/-! ### `noType` and `sizeNoType` -/

/-- An expression that has no type has a `noType` cause at some path. -/
theorem noType_exists {d : Nat} {e : Expr} (h : ¬ Typed.Has P ⟨d, []⟩ e) :
    ∃ ns, Typed.NoTypeAt P ⟨d, []⟩ e ns :=
  exists_failsAt P.TypeStep (fun Γ x => Typed.Has P Γ x) (fun n => SizeOf.sizeOf n)
    (fun _ _ _ _ _ hs => sizeOf_getElem? hs.1) _ _ h

/-- A member whose expression has no type has a primary report: its `noType` cause, or when that is
secondary, the scope cause that it is secondary to. -/
theorem noType_member {d l : Nat} {D : Definition} {m : MemberDecl}
    (hD : P.definitions[d]? = some D) (hm : D.member l = some m)
    (hn : ¬ Typed.Has P ⟨d, []⟩ m.expr) (hT : ¬ P.TooManyOccurrences A) :
    ∃ r ∈ Reports P A L, r.secondary = false := by
  by_cases hfit : Spot.RootFits P A (.member d l)
  swap
  · exact shape_primary hfit hT
  obtain ⟨ns, hns⟩ := noType_exists hn
  by_cases hsec : Spot.Secondary P A L .typing (.member d l) (.noType ns)
  · obtain ⟨D', m', hD', hm', -, hnb⟩ := hsec
    obtain ⟨c, -, hc⟩ := nameBreaks_scope (A.member d l) hnb
    exact scope_member hD' hm' hc hT
  · exact mk_primary (s := .member d l) (k := .typing) (c := .noType ns) ⟨D, m, hD, hm, hns⟩ (fun _ => hT)
      (fun _ => hfit) hsec

/-- A unit whose size has no type has a primary report. -/
theorem noType_size {d m u : Nat} {D : Definition} {t : Table} {r : UnitRow}
    (hD : P.definitions[d]? = some D) (ht : t ∈ D.tables) (hm : t.measure = m) (hr : r ∈ t.rows)
    (hu : r.name = u) (hn : ¬ Typed.Has P ⟨d, []⟩ r.size) (hT : ¬ P.TooManyOccurrences A) :
    ∃ r ∈ Reports P A L, r.secondary = false := by
  by_cases hfit : Spot.RootFits P A (.size d m u)
  swap
  · exact shape_primary hfit hT
  obtain ⟨ns, hns⟩ := noType_exists hn
  by_cases hsec : Spot.Secondary P A L .typing (.size d m u) (.sizeNoType ns)
  · obtain ⟨D', t', r', hD', ht', hm', hr', hu', -, hnb⟩ := hsec
    obtain ⟨c, -, hc⟩ := nameBreaks_scope (A.size d m u) hnb
    exact scope_size hD' ht' hm' hr' hu' hc hT
  · exact mk_primary (s := .size d m u) (k := .typing) (c := .sizeNoType ns)
      ⟨D, t, r, hD, ht, hm, hr, hu, hns⟩
      (fun _ => hT) (fun _ => hfit) hsec

/-- A secondary `noType` is secondary to a scope cause. -/
theorem noType_secondary {d l : Nat} {ns : List Nat}
    (h : Spot.Secondary P A L .typing (.member d l) (.noType ns)) (hT : ¬ P.TooManyOccurrences A) :
    ∃ r ∈ Reports P A L, r.secondary = false := by
  obtain ⟨D, m, hD, hm, -, hnb⟩ := h
  obtain ⟨c, -, hc⟩ := nameBreaks_scope (A.member d l) hnb
  exact scope_member hD hm hc hT

/-- A secondary `sizeNoType` is secondary to a scope cause. -/
theorem sizeNoType_secondary {d m u : Nat} {ns : List Nat}
    (h : Spot.Secondary P A L .typing (.size d m u) (.sizeNoType ns)) (hT : ¬ P.TooManyOccurrences A) :
    ∃ r ∈ Reports P A L, r.secondary = false := by
  obtain ⟨D, t, r, hD, ht, hm, hr, hu, -, hnb⟩ := h
  obtain ⟨c, -, hc⟩ := nameBreaks_scope (A.size d m u) hnb
  exact scope_size hD ht hm hr hu hc hT

/-! ### `declaredTypeMismatch` and `sizeTypeMismatch` -/

/-- A secondary `declaredTypeMismatch`: the declared type is not well formed, which is a cause of
its own at the member and has no Secondary arm. -/
theorem declaredTypeMismatch_secondary {d l : Nat}
    (h : Spot.Secondary P A L .typing (.member d l) .declaredTypeMismatch) :
    ∃ r ∈ Reports P A L, r.secondary = false := by
  obtain ⟨D, m, hD, hm, hw⟩ := h
  exact mk_primary (s := .member d l) (k := .typing) (c := .declaredTypeNotWellFormed)
    ⟨D, m, hD, hm, hw⟩
    (fun hi => absurd hi (by simp [Reason.InExpression]))
    (fun h => absurd h (by simp [Reason.WalksExpression])) (by simp [Spot.Secondary])

/-- No dimension of the program has a measure in its support that has not a dimension of its own. -/
theorem support_dimFuel (P : Program) : ∀ (fuel m m' : Nat),
    m' ∈ (P.dimFuel fuel m).support → P.measures[m']? = some .own := by
  intro fuel
  induction fuel with
  | zero => intro m m' h; simp [Program.dimFuel] at h
  | succ fuel ih =>
    intro m m' h
    simp only [Program.dimFuel] at h
    cases hm : P.measures[m]? with
    | none => rw [hm] at h; simp at h
    | some md =>
      rw [hm] at h
      cases md with
      | own =>
        have h' : m' = m := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
        subst h'
        exact hm
      | derived fs =>
        simp only at h
        suffices key : ∀ gs : List (Nat × Int), m' ∈ (gs.map fun f => f.2 • P.dimFuel fuel f.1).sum.support →
            P.measures[m']? = some .own from key fs h
        intro gs
        induction gs with
        | nil => intro hg; simp at hg
        | cons g gs ihg =>
          intro hg
          rw [List.map_cons, List.sum_cons] at hg
          rcases Finset.mem_union.mp (Finsupp.support_add hg) with h1 | h1
          · exact ih g.1 m' (Finsupp.support_smul h1)
          · exact ihg h1

/-- The type of the sizes of a measure that is not well formed: the measure is derived and its
dimension is empty or has an exponent above 1,024. -/
theorem sizeTy_not_wf {m D : Nat} (h : ¬ (P.sizeTy m).WF P D) :
    (∃ fs, P.measures[m]? = some (.derived fs)) ∧
      (P.dim m = 0 ∨ ∃ m', ¬ ((P.dim m) m').natAbs ≤ 1024) := by
  unfold Program.sizeTy at h
  cases hm : P.measures[m]? with
  | none => rw [hm] at h; simp [Ty.WF, Elem.WF] at h
  | some md =>
    cases md with
    | own => rw [hm] at h; simp [Ty.WF, Elem.WF] at h
    | derived fs =>
      rw [hm] at h
      refine ⟨⟨fs, rfl⟩, ?_⟩
      simp only [Ty.WF, Elem.WF, Meas.WF] at h
      by_cases h0 : P.dim m = 0
      · exact Or.inl h0
      · right
        by_contra hn
        push Not at hn
        apply h
        refine ⟨h0, fun m' hm' => ⟨support_dimFuel P _ m m' hm', ?_, ?_⟩⟩
        · have := hn m'; omega
        · have := hn m'; omega

/-- A secondary `sizeTypeMismatch`: the type of the sizes of the measure is not well formed, so the
measure has no dimension, or one with an exponent above 1,024: a cause of the measure, without a
Secondary arm. -/
theorem sizeTypeMismatch_secondary {d m u : Nat}
    (h : Spot.Secondary P A L .typing (.size d m u) .sizeTypeMismatch) :
    ∃ r ∈ Reports P A L, r.secondary = false := by
  obtain ⟨D, t, r, hD, ht, hm, hr, hu, hw⟩ := h
  obtain ⟨hder, h0⟩ := sizeTy_not_wf hw
  have hno : ∀ c, ¬ c.InExpression → ¬ c.WalksExpression →
      ¬ Spot.Secondary P A L .typing (.measure t.measure) c →
      Spot.Fails P A L .typing (.measure t.measure) c →
      ∃ r ∈ Reports P A L, r.secondary = false := fun c hc hw hs hf =>
    mk_primary hf (fun hi => absurd hi hc) (fun h => absurd h hw) hs
  rcases h0 with h0 | ⟨m', h0⟩
  · exact hno .dimensionEmpty (by simp [Reason.InExpression]) (by simp [Reason.WalksExpression])
      (by simp [Spot.Secondary]) ⟨hder, h0⟩
  · exact hno .dimensionTooLarge (by simp [Reason.InExpression]) (by simp [Reason.WalksExpression])
      (by simp [Spot.Secondary]) ⟨hder, m', h0⟩

/-! ### The lengths -/

/-- The cases of a secondary `length`: the evidence has not the shape of the expression, or a name
of a `given` does not resolve. Both are scope causes, which are never secondary. -/
theorem long_secondary {d : Nat} {e : Expr} {a : Ann} {ns : List Nat}
    (h : Long.SecondaryAt P A L.rows d e a ns) :
    ∃ c, c.InExpression ∧ P.ScopeFails A d e a c := by
  rcases h with ⟨-, c, n, hw, -, hq⟩ | ⟨-, -, hnb⟩
  · have hnf : ¬ Ann.Fits a e :=
      not_fits_root (fun _ _ _ _ _ hs => ⟨hs.1, hs.2.1⟩) hw hq
    obtain ⟨ns', hns'⟩ := annotationShape_of (d := d) (P := P) hnf
    exact ⟨.annotationShape ns', trivial, hns'⟩
  · exact nameBreaks_scope a hnb

theorem length_member_secondary {d l : Nat} {ns : List Nat}
    (h : Spot.Secondary P A L .lengths (.member d l) (.length ns)) (hT : ¬ P.TooManyOccurrences A) :
    ∃ r ∈ Reports P A L, r.secondary = false := by
  obtain ⟨D, m, hD, hm, hs⟩ := h
  obtain ⟨c, -, hc⟩ := long_secondary hs
  exact scope_member hD hm hc hT

theorem length_size_secondary {d m u : Nat} {ns : List Nat}
    (h : Spot.Secondary P A L .lengths (.size d m u) (.length ns)) (hT : ¬ P.TooManyOccurrences A) :
    ∃ r ∈ Reports P A L, r.secondary = false := by
  obtain ⟨D, t, r, hD, ht, hm, hr, hu, hs⟩ := h
  obtain ⟨c, -, hc⟩ := long_secondary hs
  exact scope_size hD ht hm hr hu hc hT

end Primary

end Lemma.Ir
