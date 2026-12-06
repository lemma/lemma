module
public import Proofs.TypeSound.P_OccB
public import Proofs.AnswerExists
public import Proofs.Order

/-! The length bound of the answer (`Program.bound`), the part that is about the program only: the
number of frames of a definition is stable in its fuel, and a definition that an application is of has
a smaller number than the one it occurs in, also in the occurrences with other frame counts. The
program lists its definitions in any order: the number is the one that the plan finds from the
applications (`Program.dnum`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-! ## The occurrences do not depend on the frame count -/

theorem children_indep {F F' : Nat} {b b' : Bool} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool} (h : c ∈ Expr.children F b a e) :
    ∃ c' ∈ Expr.children F' b' a e, c'.1 = c.1 ∧ c'.2.1 = c.2.1 := by
  obtain ⟨c', hc', h1, h2⟩ := Expr.children_cover (F := F') (b := b') (Expr.children_part h)
  exact ⟨c', hc', h1, h2⟩

theorem occFuel_indep : ∀ (n : Nat) (e : Expr) (F F' : Nat) (b b' : Bool) (a : Ann)
    (o : Expr × Nat × Bool × Ann), o ∈ Expr.occFuel n F b a e →
    ∃ o' ∈ Expr.occFuel n F' b' a e, o'.1 = o.1
  | 0, e, F, F', b, b', a, o, h => by simp [Expr.occFuel] at h
  | k + 1, e, F, F', b, b', a, o, h => by
    rw [Expr.occFuel_succ] at h ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(e, F', b', a), List.mem_cons_self, rfl⟩
    · obtain ⟨c, hc, ho⟩ := List.mem_flatMap.mp h
      obtain ⟨c', hc', h1, h2⟩ := children_indep (F' := F') (b' := b') hc
      obtain ⟨o', ho', h3⟩ := occFuel_indep k c.1 c.2.2.1 c'.2.2.1 c.2.2.2 c'.2.2.2 c.2.1 o ho
      refine ⟨o', List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c', hc', ?_⟩), h3⟩
      show o' ∈ Expr.occFuel k c'.2.2.1 c'.2.2.2 c'.2.1 c'.1
      rw [h1, h2]
      exact ho'


/-! ## An application is of a definition with a smaller number -/

theorem apply_lt {P : Program} {A : Annotations} (hsc : Scoped P A) {d : Nat} {D : Definition}
    (hD : P.definitions[d]? = some D) {r : Expr × Ann} (hr : r ∈ D.roots A d) (F : Nat)
    {o : Expr × Nat × Bool × Ann} (ho : o ∈ Expr.occ F r.2 r.1) {f n : Nat}
    {args : List (Nat × Expr)} (hf : o.1 = .apply f n args) : P.dnum A f < P.dnum A d := by
  obtain ⟨o', ho', h1⟩ := occFuel_indep _ r.1 F 0 false false r.2 o ho
  have hmem : o' ∈ D.occs A d 0 := List.mem_flatMap.mpr ⟨r, hr, ho'⟩
  have happ : (d, f, args, o'.2.2.1, o'.2.2.2) ∈ P.applications A := by
    unfold Program.applications
    refine List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
    refine List.mem_filterMap.mpr ⟨o', hmem, ?_⟩
    rw [h1, hf]
  exact P.dnum_lt_of_mem hsc happ

/-! ## Stability of a family indexed by fuel -/

theorem stable_fuel {β : Type} (L : Nat) (k : Nat → Nat) (hk : ∀ p, p < L → k p < L)
    (G : Nat → Nat → β) (step : Nat → (Nat → β) → β)
    (hG : ∀ f d, G (f + 1) d = step d (G f))
    (hstep : ∀ d g g', (∀ p, k d < k p → p < L → g p = g' p) → step d g = step d g') :
    ∀ m d, L ≤ k d + m → ∀ f1 f2, m + 1 ≤ f1 → m + 1 ≤ f2 → G f1 d = G f2 d := by
  intro m
  induction m with
  | zero =>
    intro d hd f1 f2 h1 h2
    obtain ⟨a, rfl⟩ : ∃ a, f1 = a + 1 := ⟨f1 - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, f2 = b + 1 := ⟨f2 - 1, by omega⟩
    rw [hG, hG]
    exact hstep d _ _ (fun p hp hp' => by have := hk p hp'; omega)
  | succ m ih =>
    intro d hd f1 f2 h1 h2
    obtain ⟨a, rfl⟩ : ∃ a, f1 = a + 1 := ⟨f1 - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, f2 = b + 1 := ⟨f2 - 1, by omega⟩
    rw [hG, hG]
    exact hstep d _ _ (fun p hp hp' => ih p (by omega) a b (by omega) (by omega))

/-- An occurrence is an application of the definition `d`. -/
def isApplyOf (d : Nat) (o : Expr × Nat × Bool × Ann) : Bool :=
  match o.1 with
  | .apply f _ _ => f = d
  | _ => false

/-- The frames of a definition from the frames of the others. -/
noncomputable def stepFrames (P : Program) (A : Annotations) (N d : Nat) (g : Nat → Nat) : Nat :=
  (if d = P.root then 1 else 0) +
    ((P.definitions.zipIdx).map fun p =>
      ((p.1.roots A p.2).map fun r =>
        ((Expr.occ (g p.2) r.2 r.1).filter (isApplyOf d)).map (·.2.1)).flatten.sum).sum +
    (if P.RequestRows A d then 2 * N else 0)

theorem frames_succ (P : Program) (A : Annotations) (N f d : Nat) :
    P.frames A N (f + 1) d = stepFrames P A N d (P.frames A N f) := rfl

theorem stepFrames_congr {P : Program} {A : Annotations} (hsc : Scoped P A) (N d : Nat)
    (g g' : Nat → Nat) (h : ∀ p, P.dnum A d < P.dnum A p → p < P.definitions.length → g p = g' p) :
    stepFrames P A N d g = stepFrames P A N d g' := by
  unfold stepFrames
  congr 2
  apply congrArg
  apply List.map_congr_left
  rintro ⟨D, i⟩ hi
  have hD : P.definitions[i]? = some D := List.mem_zipIdx_iff_getElem?.mp hi
  have hlt : i < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
  simp only
  by_cases hdi : P.dnum A d < P.dnum A i
  · rw [h i hdi hlt]
  · have e : ∀ F, ((D.roots A i).map fun r =>
        ((Expr.occ F r.2 r.1).filter (isApplyOf d)).map (·.2.1)).flatten = [] := by
      intro F
      apply List.flatten_eq_nil_iff.mpr
      intro l hl
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      apply List.map_eq_nil_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro o ho
      cases hf : o.1 with
      | apply f n args =>
        have := apply_lt hsc hD hr F ho hf
        simp only [isApplyOf, hf, decide_eq_true_eq]
        intro hfd
        subst hfd
        omega
      | _ => simp [isApplyOf, hf]
    rw [e (g i), e (g' i)]

theorem frames_stable {P : Program} {A : Annotations} (hsc : Scoped P A) (N : Nat) :
    ∀ m d, P.definitions.length ≤ P.dnum A d + m → ∀ f1 f2, m + 1 ≤ f1 → m + 1 ≤ f2 →
      P.frames A N f1 d = P.frames A N f2 d :=
  stable_fuel P.definitions.length (P.dnum A) (fun _ hp => P.dnum_lt_length hsc hp) (P.frames A N)
    (stepFrames P A N)
    (fun f d => frames_succ P A N f d)
    (fun d g g' h => stepFrames_congr hsc N d g g' h)

/-- The frames of a definition, with fuel `f` that is enough, are the frames of it. -/
theorem frames_of_enough {P : Program} {A : Annotations} (hsc : Scoped P A) (N d f : Nat)
    (hf : P.definitions.length + 1 ≤ f + P.dnum A d) (hf1 : 1 ≤ f) :
    P.frames A N f d = P.framesOf A N d := by
  unfold Program.framesOf
  apply frames_stable hsc N (P.definitions.length - P.dnum A d) d (by omega) f (P.definitions.length + 1)
  · omega
  · omega

/-- The frames of a definition: the root, the applications of it, and the rows. -/
theorem framesOf_eq {P : Program} {A : Annotations} (hsc : Scoped P A) (N d : Nat) :
    P.framesOf A N d = stepFrames P A N d (P.framesOf A N) := by
  have h1 : P.framesOf A N d = stepFrames P A N d (P.frames A N P.definitions.length) :=
    frames_succ P A N P.definitions.length d
  rw [h1]
  apply stepFrames_congr hsc
  intro p hp hp'
  exact frames_of_enough hsc N p _ (by omega) (by omega)

end BoundProof

end Lemma.Ir
