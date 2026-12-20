module

public import Proofs.Reports.FailsCompleteWalk

/-! `FailsComplete`: the premises of the typing fail at a cause. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Typed.noTypeAt_exists {P : Program} {Γ : Scope} {e : Expr} (h : ¬ Typed.Has P Γ e) :
    ∃ ns, Typed.NoTypeAt P Γ e ns :=
  Walk.failsAt_exists P.TypeStep (fun Γ x => Typed.Has P Γ x) (fun e => SizeOf.sizeOf e)
    (fun _ _ _ _ _ hs => Lemma.Ir.Primary.sizeOf_getElem? hs.1) Γ e h

theorem Program.not_memberOk_iff (P : Program) (A : Annotations) (d : Nat) (m : MemberDecl) :
    ¬ P.MemberOk A d m ↔ ∃ c, P.MemberFails A d m c := by
  constructor
  · intro hn
    by_cases hA : m.ty.WF P d
    · by_cases hBC : (∀ r, m.ty ≠ .elem (.row r)) ∧ ∀ r, m.ty = .list (.row r) → r = d ∧ m.expr.IsGiven
      · by_cases hD : ∀ r l fb e, m.ty = .list (.row r) → m.expr = .given l fb → fb = some e →
            ∃ ty, e = .list [] ty
        · by_cases hE : Typed P ⟨d, []⟩ m.expr m.ty
          · by_cases hF : ∀ x ∈ (Expr.occ (A.member d m.label) m.expr), x.1.IsGiven → x.1 = m.expr
            · by_cases hG : ∀ l fb, m.expr = .given l fb → l = m.label
              · by_cases hH : m.expr = .given m.label none → m.ty.instDefs.isSome →
                    (∀ a ∈ P.applications A, a.2.1 = d → m.label ∈ a.2.2.1.map Prod.fst) ∧
                    ¬ P.RequestMakes A d
                · by_cases hI : ∃ D, P.definitions[d]? = some D ∧ (D.member m.about).isSome
                  · by_cases hJ : m.expr.IsGiven → m.about = m.label
                    · exact absurd ⟨hA, hBC.1, ⟨hBC.2, hD⟩, hE, hF, hG, hH, hI, hJ⟩ hn
                    · exact ⟨.givenAboutOther, not_imp.mp hJ⟩
                  · exact ⟨.aboutMissing, hI⟩
                · by_cases h1 : m.expr = .given m.label none
                  · by_cases h2 : m.ty.instDefs.isSome
                    · by_cases h3 : ∀ a ∈ P.applications A, a.2.1 = d → m.label ∈ a.2.2.1.map Prod.fst
                      · exact ⟨.requestMakesInstance, h1, h2, by
                          by_contra h4
                          exact hH (fun _ _ => ⟨h3, h4⟩)⟩
                      · exact ⟨.instanceNotBound, h1, h2, h3⟩
                    · exact absurd (fun h h' => absurd h' h2) hH
                  · exact absurd (fun h => absurd h h1) hH
              · exact ⟨.givenLabelMismatch, hG⟩
            · exact ⟨.givenNotWhole, hF⟩
          · by_cases hT : Typed.Has P ⟨d, []⟩ m.expr
            · exact ⟨.declaredTypeMismatch, hT, hE⟩
            · obtain ⟨ns, hns⟩ := Typed.noTypeAt_exists hT
              exact ⟨.noType ns, hns⟩
        · exact ⟨.rowFallbackNotEmpty, hD⟩
      · exact ⟨.rowMemberType, hBC⟩
    · exact ⟨.declaredTypeNotWellFormed, hA⟩
  · rintro ⟨c, hc⟩ ⟨hA, hB, ⟨hC, hD⟩, hE, hF, hG, hH, hI, hJ⟩
    cases c with
    | declaredTypeNotWellFormed => exact hc hA
    | rowMemberType => exact hc ⟨hB, hC⟩
    | rowFallbackNotEmpty => exact hc hD
    | noType ns => exact hc.1 ⟨_, hE⟩
    | declaredTypeMismatch => exact hc.2 hE
    | givenNotWhole => exact hc hF
    | givenLabelMismatch => exact hc hG
    | instanceNotBound => exact hc.2.2 (hH hc.1 hc.2.1).1
    | requestMakesInstance => exact (hH hc.1 hc.2.1).2 hc.2.2
    | aboutMissing => exact hc hI
    | givenAboutOther => exact hc.2 (hJ hc.1)
    | _ => exact False.elim hc

theorem Program.not_sizeOk_iff (P : Program) (A : Annotations) (d : Nat) (t : Table) (r : UnitRow) :
    ¬ P.SizeOk A d t r ↔ ∃ c, P.SizeFails A d t r c := by
  constructor
  · intro hn
    by_cases hE : Typed P ⟨d, []⟩ r.size (P.sizeTy t.measure)
    · by_cases hB : ∀ q, r.size = .number q → 0 < q
      · by_cases hC : ¬ (Expr.occ (A.size d t.measure r.name) r.size).any
            (fun x => decide x.1.IsGiven)
        · by_cases hD : ∀ fs, P.measures[t.measure]? = some (.derived fs) → Program.FactorSize fs r.size
          · exact absurd ⟨hE, hB, hC, hD⟩ hn
          · push Not at hD
            exact ⟨.sizeNotFactorForm, hD⟩
        · exact ⟨.sizeReadsGiven, not_not.mp hC⟩
      · obtain ⟨q, hq⟩ : ∃ q, r.size = .number q ∧ ¬ 0 < q := by
          by_contra h
          apply hB
          intro q hq
          by_contra h'
          exact h ⟨q, hq, h'⟩
        exact ⟨.sizeNotPositive, q, hq⟩
    · by_cases hT : Typed.Has P ⟨d, []⟩ r.size
      · exact ⟨.sizeTypeMismatch, hT, hE⟩
      · obtain ⟨ns, hns⟩ := Typed.noTypeAt_exists hT
        exact ⟨.sizeNoType ns, hns⟩
  · rintro ⟨c, hc⟩ ⟨hE, hB, hC, hD⟩
    cases c with
    | sizeNoType ns => exact hc.1 ⟨_, hE⟩
    | sizeTypeMismatch => exact hc.2 hE
    | sizeNotPositive =>
      obtain ⟨q, hq, hq'⟩ := hc
      exact hq' (hB q hq)
    | sizeReadsGiven => exact hC hc
    | sizeNotFactorForm =>
      obtain ⟨fs, h1, h2⟩ := hc
      exact h2 (hD fs h1)
    | _ => exact False.elim hc

theorem Program.not_shapeOk_iff (P : Program) (D : Definition) :
    ¬ P.ShapeOk D ↔ ∃ c, P.ShapeFails D c := by
  constructor
  · intro hn
    by_cases hA : (D.members.map (·.label)).Nodup
    · by_cases hB : (D.tables.map (·.measure)).Nodup
      · by_cases hC : ∀ t ∈ D.tables, P.TableOk t
        · by_cases hK1 : D.key.Nodup
          · by_cases hK2 : ∀ k ∈ D.key, (D.member k).isSome
            · by_cases hK3 : D.key ≠ [] → ∃ ps, D.keyParts = some ps ∧ ∀ p ∈ ps.dropLast, ¬ p.IsRange
              · exact absurd ⟨hA, hB, hC, hK1, hK2, hK3⟩ hn
              · obtain ⟨hne, hps⟩ := not_imp.mp hK3
                cases hk : D.keyParts with
                | none => exact ⟨.keyNotPart, hne, hK2, hk⟩
                | some ps =>
                  refine ⟨.keyPartRange, hne, ps, hk, fun h => hps ⟨ps, hk, h⟩⟩
            · exact ⟨.keyMemberMissing, hK2⟩
          · exact ⟨.duplicateKeyLabel, hK1⟩
        · push Not at hC
          obtain ⟨t, ht, htn⟩ := hC
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
          by_cases h1 : t.measure < P.measures.length
          · exact ⟨.duplicateUnitName i, t, hi, fun h => htn ⟨h1, h⟩⟩
          · exact ⟨.tableMeasureOutOfRange i, t, hi, h1⟩
      · exact ⟨.duplicateTableMeasure, hB⟩
    · exact ⟨.duplicateMemberLabel, hA⟩
  · rintro ⟨c, hc⟩ ⟨hA, hB, hC, hK1, hK2, hK3⟩
    cases c with
    | duplicateMemberLabel => exact hc hA
    | duplicateTableMeasure => exact hc hB
    | tableMeasureOutOfRange i =>
      obtain ⟨t, hi, hn⟩ := hc
      exact hn (hC t (List.mem_of_getElem? hi)).1
    | duplicateUnitName i =>
      obtain ⟨t, hi, hn⟩ := hc
      exact hn (hC t (List.mem_of_getElem? hi)).2
    | duplicateKeyLabel => exact hc hK1
    | keyMemberMissing => exact hc hK2
    | keyNotPart =>
      obtain ⟨hne, -, hk⟩ := hc
      obtain ⟨ps, hps, -⟩ := hK3 hne
      rw [hk] at hps
      simp at hps
    | keyPartRange =>
      obtain ⟨hne, ps, hk, hn⟩ := hc
      obtain ⟨ps', hps, h⟩ := hK3 hne
      rw [hk] at hps
      obtain rfl := Option.some.inj hps
      exact hn h
    | _ => exact False.elim hc

theorem Program.not_measureOk_iff (P : Program) (i : Nat) :
    ¬ P.MeasureOk i ↔ ∃ c, P.MeasureFails i c := by
  constructor
  · intro hn
    by_cases hd : ∃ fs, P.measures[i]? = some (.derived fs)
    · obtain ⟨fs, hfs⟩ := hd
      by_cases hA : ∀ f ∈ fs, f.1 < P.measures.length ∧ f.2 ≠ 0
      · by_cases hB : ¬ Relation.TransGen P.MadeOf i i
        · by_cases hC : P.dim i ≠ 0
          · by_cases hD : ∀ m, ((P.dim i) m).natAbs ≤ 1024
            · by_cases hL : P.measures[i]? = some .own → P.Linked i
              · refine absurd ⟨fun fs' h => ?_, hL⟩ hn
                rw [hfs] at h
                obtain rfl := MeasureDecl.derived.inj (Option.some.inj h)
                exact ⟨hA, hB, hC, hD⟩
              · rw [hfs] at hL
                exact absurd (fun h => MeasureDecl.noConfusion (Option.some.inj h)) hL
            · obtain ⟨m, hm⟩ : ∃ m, ¬ ((P.dim i) m).natAbs ≤ 1024 := by
                by_contra h
                exact hD (fun m => by by_contra h'; exact h ⟨m, h'⟩)
              exact ⟨.dimensionTooLarge, ⟨fs, hfs⟩, m, hm⟩
          · exact ⟨.dimensionEmpty, ⟨fs, hfs⟩, not_not.mp hC⟩
        · exact ⟨.measureCycle, ⟨fs, hfs⟩, not_not.mp hB⟩
      · push Not at hA
        obtain ⟨f, hf, hf'⟩ := hA
        by_cases h1 : f.1 < P.measures.length
        · exact ⟨.factorExponentZero, fs, hfs, f, hf, hf' h1⟩
        · exact ⟨.factorOutOfRange, fs, hfs, f, hf, h1⟩
    · by_cases hL : P.measures[i]? = some .own → P.Linked i
      · refine absurd ⟨fun fs h => absurd ⟨fs, h⟩ hd, hL⟩ hn
      · exact ⟨.ownNotLinked, not_imp.mp hL⟩
  · rintro ⟨c, hc⟩ ⟨hD, hL⟩
    cases c with
    | factorOutOfRange =>
      obtain ⟨fs, h, f, hf, hn⟩ := hc
      exact hn ((hD fs h).1 f hf).1
    | factorExponentZero =>
      obtain ⟨fs, h, f, hf, hn⟩ := hc
      exact ((hD fs h).1 f hf).2 hn
    | measureCycle =>
      obtain ⟨⟨fs, h⟩, hn⟩ := hc
      exact (hD fs h).2.1 hn
    | dimensionEmpty =>
      obtain ⟨⟨fs, h⟩, hn⟩ := hc
      exact (hD fs h).2.2.1 hn
    | dimensionTooLarge =>
      obtain ⟨⟨fs, h⟩, m, hn⟩ := hc
      exact hn ((hD fs h).2.2.2 m)
    | ownNotLinked => exact hc.2 (hL hc.1)
    | _ => exact False.elim hc

end Lemma.Ir
