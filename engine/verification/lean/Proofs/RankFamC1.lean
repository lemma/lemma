module
public import Proofs.RankReads
public import Proofs.RankFamE0
public import Proofs.RankFamF1
public import Proofs.RankFamF2
public import Proofs.Units2
public import Proofs.BoundTotalsLocal
public import Proofs.SiteInv

/-! Facts for the preservation lemma of `given`: a tied `given` is the expression of its member in a
frame with no binder, the values that a supplied value reads are flat or lists of rows made by the
request, and the frame of such a row is good. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankFamC

/-- A part of an occurrence of a root is an occurrence of the root. -/
theorem occ_part_mem {a : Ann} {rt e' p : Expr} {a' pa : Ann} {F : Nat} {b : Bool}
    (hm : (e', F, b, a') ∈ Expr.occ 0 a rt) (hp : (p, pa) ∈ e'.parts.zip a'.parts) :
    ∃ F' b', (p, F', b', pa) ∈ Expr.occ 0 a rt := by
  obtain ⟨c, hc, h1, h2⟩ := Expr.children_cover (F := F) (b := b) hp
  have := Expr.mem_occ_child hm hc
  simp only at h1 h2
  rw [h1, h2] at this
  exact ⟨_, _, this⟩

/-- An occurrence that is no size of a unit is an occurrence of a root of the definition, with the
member the root is the expression of. -/
theorem _root_.Lemma.Ir.OccR.reach {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow e a) :
    ¬ e.IsSizeOf → ∃ (D : Definition) (r : Option Nat × Expr × Ann), P.definitions[d]? = some D ∧
      r ∈ D.rootsOf A d ∧ r.1 = ow ∧ ∃ F b, (e, F, b, a) ∈ Expr.occ 0 r.2.2 r.2.1 := by
  have hne : ∀ {e p : Expr}, p ∈ e.parts → ¬ e.IsSizeOf := by
    intro e p hp hs
    cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp
  induction h with
  | @member D m hD hm =>
    intro _
    refine ⟨D, (some m.label, m.expr, A.member d m.label), hD, ?_, rfl, 0, false, ?_⟩
    · unfold Definition.rootsOf
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m, hm, rfl⟩))
    · simp [Expr.occ, Expr.occFuel_succ]
  | @size D t r hD ht hr =>
    intro _
    refine ⟨D, (none, r.size, A.size d t.measure r.name), hD, ?_, rfl, 0, false, ?_⟩
    · unfold Definition.rootsOf
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨t, ht, List.mem_map.mpr ⟨r, hr, rfl⟩⟩))
    · simp [Expr.occ, Expr.occFuel_succ]
  | sizeOf hD ht hr => intro hs; exact absurd trivial hs
  | @part Γ ns ops oe ow e p a pa ho hp hn hg ih =>
    intro _
    obtain ⟨D, r, hD, hr, hro, F, b, hm⟩ := ih (hne (List.of_mem_zip hp).1)
    obtain ⟨F', b', hm'⟩ := occ_part_mem hm hp
    exact ⟨D, r, hD, hr, hro, F', b', hm'⟩
  | @operand Γ ns ops oe ow e l b a al ab ho hb hp ih =>
    intro _
    have hmem : (l, al) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, r, hD, hr, hro, F, bb, hm⟩ := ih (hne (List.of_mem_zip hmem).1)
    obtain ⟨F', b', hm'⟩ := occ_part_mem hm hmem
    exact ⟨D, r, hD, hr, hro, F', b', hm'⟩
  | @body Γ ns ops oe ow e l b a al ab E ho hb hp hT T₀ hty hrb ih =>
    intro _
    have hmem : (b, ab) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, r, hD, hr, hro, F, bb, hm⟩ := ih (hne (List.of_mem_zip hmem).1)
    obtain ⟨F', b', hm'⟩ := occ_part_mem hm hmem
    exact ⟨D, r, hD, hr, hro, F', b', hm'⟩
  | @fallback Γ ns ops oe ow l fb a pa f ho hp ih =>
    intro _
    have hmem : (f, pa) ∈ (Expr.given l fb).parts.zip a.parts := by simpa [Expr.parts] using hp
    obtain ⟨D, r, hD, hr, hro, F, b, hm⟩ := ih (by simp [Expr.IsSizeOf])
    obtain ⟨F', b', hm'⟩ := occ_part_mem hm hmem
    exact ⟨D, r, hD, hr, hro, F', b', hm'⟩

/-- A tied occurrence of a `given` is the expression of its member `l`. -/
theorem _root_.Lemma.Ir.OccR.given_owner {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {d : Nat}
    {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat}
    {l : Nat} {fb : Option Expr} {a : Ann}
    (h : OccR c.prog A d Γ ns ops oe ow (.given l fb) a) : ow = some l := by
  obtain ⟨D, r, hD, hr, hro, F, b, hm⟩ := h.reach (by simp [Expr.IsSizeOf])
  have hdef := hS.definitionOk hD
  unfold Definition.rootsOf at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨m, hmD, rfl⟩ := List.mem_map.mp hr
    have hmo := hdef.2.1 m hmD
    have h5 := hmo.2.2.2.2.1 _ hm
    have h6 := hmo.2.2.2.2.2.1
    have heq : Expr.given l fb = m.expr := h5 trivial
    have hl : l = m.label := h6 l fb heq.symm
    rw [← hro, hl]
  · obtain ⟨t, ht, hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨r', hr'', rfl⟩ := List.mem_map.mp hr'
    have hso := hdef.2.2 t ht r' hr''
    exact absurd (List.any_eq_true.mpr ⟨_, hm, decide_eq_true
      (show Expr.IsGiven (Expr.given l fb) from trivial)⟩) hso.2.2.1

/-- The frame of a place that is a tied `given` is the frame of its member in its instance. -/
theorem given_frame {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {l : Nat} {fb : Option Expr} (h : TiedP c A ⟨Φ, .given l fb⟩) :
    Φ = Φ.instance.frame l := by
  obtain ⟨r, l', d, Γ, ns, ops, a, hd, hocc, hm⟩ := h
  have how : Φ.owner = some l := hocc.given_owner hS
  obtain ⟨-, hns, -, -⟩ := occGivenRoot c A L d Γ ns l fb a hS hocc.toOcc
  have hlen := hocc.lengths
  subst hns
  have hop : Φ.operators = [] := List.length_eq_zero_iff.mp (by simpa using hlen.2)
  have hb : Φ.bound = [] := by
    simpa [Frame.operators] using hop
  rcases Φ with ⟨i, bs, o⟩
  simp only [Frame.bound] at hb
  simp only [Frame.owner] at how
  subst hb how
  rfl

/-! ## Flat values -/

theorem valRk_flat {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ : Place} :
    ∀ {v : Value}, v.Flat → ValRk c A S κ v
  | .bool _, _ => .bool
  | .num _, _ => .num
  | .amt _ _, _ => .amt
  | .radical _ _, _ => .radical
  | .text _, _ => .text
  | .range _ _, h => .range (valRk_flat h.1) (valRk_flat h.2)

theorem rangeOut_flat {vs : List Value} {v : Value} (hs : ∀ x ∈ vs, x.Flat)
    (h : rangeOut vs = some (.val v)) : v.Flat := by
  match vs, h with
  | [a, b], h =>
    simp only [rangeOut, Option.some.injEq, Outcome.val.injEq] at h
    subst h
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    unfold orderedRange
    split
    · exact ⟨hb, ha⟩
    · exact ⟨ha, hb⟩

theorem ratio_flat {c : Ctx} {Φ : Frame} {n : ℚ} {u : RatioUnit} {o : Outcome} {v : Value}
    (ho : (primOut c Φ .mul [.num n, .num u.size]).map (fun r => match r with
      | .val (.num q) => .val (.amt q .ratio) | other => other) = some o)
    (hv : o = .val v) : v.Flat := by
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp ho
  unfold primOut at hr
  obtain ⟨x, hx, hxr⟩ := Option.map_eq_some_iff.mp hr
  subst hv
  cases x with
  | ok w =>
    subst hxr
    simp only at hro
    cases w with
    | radical _ _ => simp only [Outcome.val.injEq] at hro; subst hro; exact primitiveFlat_flat _ _ _ _ hx
    | num q => simp only [Outcome.val.injEq] at hro; subst hro; trivial
    | bool _ => simp only [Outcome.val.injEq] at hro; subst hro; exact primitiveFlat_flat _ _ _ _ hx
    | amt _ _ => simp only [Outcome.val.injEq] at hro; subst hro; exact primitiveFlat_flat _ _ _ _ hx
    | text _ => simp only [Outcome.val.injEq] at hro; subst hro; exact primitiveFlat_flat _ _ _ _ hx
    | range _ _ => simp only [Outcome.val.injEq] at hro; subst hro; exact primitiveFlat_flat _ _ _ _ hx
    | list _ => simp only [Outcome.val.injEq] at hro; subst hro; exact primitiveFlat_flat _ _ _ _ hx
    | inst _ => simp only [Outcome.val.injEq] at hro; subst hro; exact primitiveFlat_flat _ _ _ _ hx
    | keyed _ => simp only [Outcome.val.injEq] at hro; subst hro; exact primitiveFlat_flat _ _ _ _ hx
  | error cause => subst hxr; simp [Ctx.raise] at hro

/-- A value that a supplied value of a scalar type is read to is flat. -/
theorem readsSup_flat {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (hT : ∀ e, T ≠ .list e)
    (h : ReadsSup c M Φ i l Tm T rv rs o) : ∀ v, o = .val v → v.Flat := by
  intro v hv
  cases h with
  | wrong _ => simp [Ctx.raise] at hv
  | bool => cases hv; trivial
  | num _ => cases hv; trivial
  | text _ => cases hv; trivial
  | amount hs hj hg ho =>
    obtain ⟨vs, -, hf⟩ := BoundProof.strict_val (hv ▸ ho)
    rcases suppliedOut_shape hf with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> trivial
  | ratio hs ho => exact ratio_flat ho hv
  | range hs ha hb ho =>
    subst hv
    obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val ho
    match vs, hos with
    | [x, y], hos =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hos
      obtain ⟨h1, h2⟩ := hos
      have hx := readsSup_flat (fun e h => by cases h) ha x h1
      have hy := readsSup_flat (fun e h => by cases h) hb y h2
      exact rangeOut_flat (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx
        · rw [List.mem_singleton] at hz; subst hz; exact hy) hf
  | list _ _ _ => exact absurd rfl (hT _)
  | rowsInst _ => exact absurd rfl (hT _)
  | rowsRow => exact absurd rfl (hT _)

theorem readsItems_flat {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {E : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome} :
    ReadsItems c M Φ i l Tm E xs rs os → ∀ o ∈ os, ∀ v, o = .val v → v.Flat
  | .nil => fun o ho => by simp at ho
  | .cons hx hr => fun o ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact readsSup_flat (fun _ h => by cases h) hx
    · exact readsItems_flat hr o ho

end RankFamC

end Lemma.Ir
