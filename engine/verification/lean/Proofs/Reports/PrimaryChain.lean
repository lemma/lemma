module

public import Proofs.Reports.PrimaryWalk
public import Proofs.Dimension

/-! `ReportsPrimary`: the chains. Each secondary report with a cause that has a Secondary arm is
traced to a report that is primary: a scope cause (no Secondary arm), a typing cause that is not
secondary, or a measure cause. -/

@[expose] public section

namespace Lemma.Ir

namespace Primary

open Classical

variable {P : Program} {A : Annotations}

/-- A report whose cause holds and is not secondary is a primary report. -/
theorem mk_primary {s : Spot} {k : Rejection} {c : Reason} (hf : Spot.Fails P A k s c)
    (hw : c.WalksExpression → Spot.RootFits P A s)
    (hns : ¬ Spot.Secondary P A k s c) :
    ∃ r ∈ Reports P A, r.secondary = false :=
  ⟨⟨s, k, c, false⟩, ⟨hf, hw, by simpa using hns⟩, rfl⟩

/-- The evidence of the expression at a spot does not fit it: its `annotationShape` cause is a
primary report, a scope cause that is never secondary. -/
theorem shape_primary {s : Spot} (hn : ¬ Spot.RootFits P A s) :
    ∃ r ∈ Reports P A, r.secondary = false := by
  obtain ⟨ns, hns⟩ := shape_fails hn
  refine mk_primary hns (fun h => absurd h (by simp [Reason.WalksExpression])) ?_
  cases s <;> simp [Spot.Secondary]

/-- A scope cause in the expression of a member is never secondary: it is a primary report, or its
evidence does not fit and the shape cause is. -/
theorem scope_member {d l : Nat} {D : Definition} {m : MemberDecl} {c : Reason}
    (hD : P.definitions[d]? = some D) (hm : D.member l = some m)
    (hf : P.ScopeFails A d m.expr (A.member d l) c) :
    ∃ r ∈ Reports P A, r.secondary = false := by
  by_cases hfit : Spot.RootFits P A (.member d l)
  · exact mk_primary (s := .member d l) (k := .scope) ⟨D, m, hD, hm, hf⟩
      (fun _ => hfit) (by simp [Spot.Secondary])
  · exact shape_primary hfit

/-- A scope cause in the size of a unit is never secondary: it is a primary report, or its
evidence does not fit and the shape cause is. -/
theorem scope_size {d m u : Nat} {D : Definition} {t : Table} {r : UnitRow} {c : Reason}
    (hD : P.definitions[d]? = some D) (ht : t ∈ D.tables) (hm : t.measure = m) (hr : r ∈ t.rows)
    (hu : r.name = u) (hf : P.ScopeFails A d r.size (A.size d m u) c) :
    ∃ r ∈ Reports P A, r.secondary = false := by
  by_cases hfit : Spot.RootFits P A (.size d m u)
  · exact mk_primary (s := .size d m u) (k := .scope) ⟨D, t, r, hD, ht, hm, hr, hu, hf⟩ (fun _ => hfit) (by simp [Spot.Secondary])
  · exact shape_primary hfit

/-! ### `noType` and `sizeNoType` -/

/-- An expression that has no type has a `noType` cause at some path. -/
theorem noType_exists {d : Nat} {e : Expr} (h : ¬ Typed.Has P ⟨d, []⟩ e) :
    ∃ ns, Typed.NoTypeAt P ⟨d, []⟩ e ns :=
  Lemma.Ir.Walk.failsAt_exists P.TypeStep (fun Γ x => Typed.Has P Γ x) (fun n => SizeOf.sizeOf n)
    (fun _ _ _ _ _ hs => sizeOf_getElem? hs.1) _ _ h

/-- A member whose expression has no type has a primary report: its `noType` cause, or when that is
secondary, the scope cause that it is secondary to. -/
theorem noType_member {d l : Nat} {D : Definition} {m : MemberDecl}
    (hD : P.definitions[d]? = some D) (hm : D.member l = some m)
    (hn : ¬ Typed.Has P ⟨d, []⟩ m.expr) :
    ∃ r ∈ Reports P A, r.secondary = false := by
  by_cases hfit : Spot.RootFits P A (.member d l)
  swap
  · exact shape_primary hfit
  obtain ⟨ns, hns⟩ := noType_exists hn
  by_cases hsec : Spot.Secondary P A .typing (.member d l) (.noType ns)
  · obtain ⟨D', m', hD', hm', -, hnb⟩ := hsec
    obtain ⟨c, hc⟩ := nameBreaks_scope (A.member d l) hnb
    exact scope_member hD' hm' hc
  · exact mk_primary (s := .member d l) (k := .typing) (c := .noType ns) ⟨D, m, hD, hm, hns⟩
      (fun _ => hfit) hsec

/-- A unit whose size has no type has a primary report. -/
theorem noType_size {d m u : Nat} {D : Definition} {t : Table} {r : UnitRow}
    (hD : P.definitions[d]? = some D) (ht : t ∈ D.tables) (hm : t.measure = m) (hr : r ∈ t.rows)
    (hu : r.name = u) (hn : ¬ Typed.Has P ⟨d, []⟩ r.size) :
    ∃ r ∈ Reports P A, r.secondary = false := by
  by_cases hfit : Spot.RootFits P A (.size d m u)
  swap
  · exact shape_primary hfit
  obtain ⟨ns, hns⟩ := noType_exists hn
  by_cases hsec : Spot.Secondary P A .typing (.size d m u) (.sizeNoType ns)
  · obtain ⟨D', t', r', hD', ht', hm', hr', hu', -, hnb⟩ := hsec
    obtain ⟨c, hc⟩ := nameBreaks_scope (A.size d m u) hnb
    exact scope_size hD' ht' hm' hr' hu' hc
  · exact mk_primary (s := .size d m u) (k := .typing) (c := .sizeNoType ns)
      ⟨D, t, r, hD, ht, hm, hr, hu, hns⟩ (fun _ => hfit) hsec

/-- A secondary `noType` is secondary to a scope cause. -/
theorem noType_secondary {d l : Nat} {ns : List Nat}
    (h : Spot.Secondary P A .typing (.member d l) (.noType ns)) :
    ∃ r ∈ Reports P A, r.secondary = false := by
  obtain ⟨D, m, hD, hm, -, hnb⟩ := h
  obtain ⟨c, hc⟩ := nameBreaks_scope (A.member d l) hnb
  exact scope_member hD hm hc

/-- A secondary `sizeNoType` is secondary to a scope cause. -/
theorem sizeNoType_secondary {d m u : Nat} {ns : List Nat}
    (h : Spot.Secondary P A .typing (.size d m u) (.sizeNoType ns)) :
    ∃ r ∈ Reports P A, r.secondary = false := by
  obtain ⟨D, t, r, hD, ht, hm, hr, hu, -, hnb⟩ := h
  obtain ⟨c, hc⟩ := nameBreaks_scope (A.size d m u) hnb
  exact scope_size hD ht hm hr hu hc

/-! ### `declaredTypeMismatch` and `sizeTypeMismatch` -/

/-- A secondary `declaredTypeMismatch`: the declared type is not well formed, which is a cause of
its own at the member and has no Secondary arm. -/
theorem declaredTypeMismatch_secondary {d l : Nat}
    (h : Spot.Secondary P A .typing (.member d l) .declaredTypeMismatch) :
    ∃ r ∈ Reports P A, r.secondary = false := by
  obtain ⟨D, m, hD, hm, hw⟩ := h
  exact mk_primary (s := .member d l) (k := .typing) (c := .declaredTypeNotWellFormed)
    ⟨D, m, hD, hm, hw⟩
    (fun h => absurd h (by simp [Reason.WalksExpression])) (by simp [Spot.Secondary])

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
    (h : Spot.Secondary P A .typing (.size d m u) .sizeTypeMismatch) :
    ∃ r ∈ Reports P A, r.secondary = false := by
  obtain ⟨D, t, r, hD, ht, hm, hr, hu, hw⟩ := h
  obtain ⟨hder, h0⟩ := sizeTy_not_wf hw
  have hno : ∀ c, ¬ c.WalksExpression →
      ¬ Spot.Secondary P A .typing (.measure t.measure) c →
      Spot.Fails P A .typing (.measure t.measure) c →
      ∃ r ∈ Reports P A, r.secondary = false := fun c hw hs hf =>
    mk_primary hf (fun h => absurd h hw) hs
  rcases h0 with h0 | ⟨m', h0⟩
  · exact hno .dimensionEmpty (by simp [Reason.WalksExpression])
      (by simp [Spot.Secondary]) ⟨hder, h0⟩
  · exact hno .dimensionTooLarge (by simp [Reason.WalksExpression])
      (by simp [Spot.Secondary]) ⟨hder, m', h0⟩

end Primary

end Lemma.Ir
