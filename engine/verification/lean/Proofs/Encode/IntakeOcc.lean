module
public import Specification.Ir.Evidence
public import Proofs.Common
public import Proofs.ApplicationFirst

/-! The occurrences of an expression that no list operator's body holds are the expressions
reachable from it through its parts, without entering a body (`OutReach`), for evidence that has
the shape of the expression. -/

@[expose] public section

namespace Lemma.Ir

/-- The expressions reachable from an expression through its parts, without entering the body of
a list operator. -/
inductive OutReach : Expr → Expr → Prop where
  | refl (e : Expr) : OutReach e e
  | part {e p x : Expr} (hn : e.bodyOp? = none) (hp : p ∈ e.parts) (h : OutReach p x) :
      OutReach e x
  | operand {e l b x : Expr} (hb : e.bodyOp? = some (l, b)) (h : OutReach l x) : OutReach e x

theorem children_none {b : Bool} {a : Ann} {e : Expr} (h : e.bodyOp? = none) :
    Expr.children b a e = (e.parts.zip a.parts).map fun p => (p.1, p.2, b) := by
  unfold Expr.children
  rw [h]

theorem children_some {b : Bool} {a al ab : Ann} {e l b' : Expr}
    (h : e.bodyOp? = some (l, b')) (ha : a.parts = [al, ab]) :
    Expr.children b a e = [(l, al, b), (b', ab, true)] := by
  unfold Expr.children
  rw [h]
  simp only [Lemma.Ir.Expr.parts_of_bodyOp h, ha]

theorem mem_zip_swap {α β : Type} {l : List α} {l' : List β} {x : α} {y : β}
    (h : (x, y) ∈ l.zip l') : (y, x) ∈ l'.zip l := by
  rw [← List.zip_swap]
  exact List.mem_map.mpr ⟨(x, y), h, rfl⟩

theorem occ_to_reach : ∀ (fuel : Nat) (a : Ann) (e : Expr), Ann.Fits a e →
    sizeOf e + 1 ≤ fuel → ∀ (o : Expr × Bool × Ann),
    o ∈ Expr.occFuel fuel false a e → o.2.1 = false → OutReach e o.1
  | 0, a, e, _, hs, o, h, _ => by omega
  | fuel + 1, a, e, hfit, hs, o, h, hflag => by
    simp only [Expr.occFuel, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨c, hc, ho⟩
    · exact OutReach.refl _
    · obtain ⟨hlen, hfp⟩ := fits_parts hfit
      have hcflag : c.2.2 = false := by
        by_contra hne
        have : c.2.2 = true := by simpa using hne
        have := occFuel_true fuel c.2.1 c.1 o (by rw [← this]; exact ho)
        rw [hflag] at this; simp at this
      cases hb : e.bodyOp? with
      | none =>
        rw [children_none hb] at hc
        simp only [List.mem_map] at hc
        obtain ⟨⟨p, pa⟩, hpz, rfl⟩ := hc
        have hp : p ∈ e.parts := (List.of_mem_zip hpz).1
        have hfit' := hfp (pa, p) (mem_zip_swap hpz)
        have := occ_to_reach fuel pa p hfit' (by have := parts_sizeOf_lt e p hp; omega) o ho hflag
        exact OutReach.part hb hp this
      | some lb =>
        obtain ⟨l, b'⟩ := lb
        have hparts := Lemma.Ir.Expr.parts_of_bodyOp hb
        have hal : a.parts.length = 2 := by rw [hlen, hparts]; rfl
        obtain ⟨al, ab, hab⟩ : ∃ al ab, a.parts = [al, ab] := by
          match h : a.parts, hal with
          | [x, y], _ => exact ⟨x, y, rfl⟩
        rw [children_some hb hab] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · have hfl : Ann.Fits al l := by
            have := hfp (al, l) (by rw [hparts, hab]; simp)
            simpa using this
          have hl : l ∈ e.parts := by rw [hparts]; simp
          have := occ_to_reach fuel al l hfl (by have := parts_sizeOf_lt e l hl; omega) o ho hflag
          exact OutReach.operand hb this
        · simp at hcflag

theorem reach_to_occ {e x : Expr} (hr : OutReach e x) : ∀ (fuel : Nat) (a : Ann),
    Ann.Fits a e → sizeOf e + 1 ≤ fuel →
    ∃ o ∈ Expr.occFuel fuel false a e, o.1 = x ∧ o.2.1 = false := by
  induction hr with
  | refl e =>
    intro fuel a _ hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    exact ⟨(e, false, a), by simp [Expr.occFuel], rfl, rfl⟩
  | @part e p x hn hp _ ih =>
    intro fuel a hfit hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hlen, hfp⟩ := fits_parts hfit
    obtain ⟨pa, hpa⟩ : ∃ pa, (p, pa) ∈ e.parts.zip a.parts := by
      obtain ⟨i, hi, hip⟩ := List.getElem_of_mem hp
      refine ⟨a.parts[i]'(by omega), ?_⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp [hip]⟩
    have hfit' := hfp (pa, p) (mem_zip_swap hpa)
    obtain ⟨o, ho, h1, h2⟩ := ih f pa hfit' (by have := parts_sizeOf_lt e p hp; omega)
    refine ⟨o, ?_, h1, h2⟩
    simp only [Expr.occFuel, List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨(p, pa, false), ?_, ho⟩
    rw [children_none hn]
    exact List.mem_map.mpr ⟨(p, pa), hpa, rfl⟩
  | @operand e l b x hb _ ih =>
    intro fuel a hfit hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hlen, hfp⟩ := fits_parts hfit
    have hparts := Lemma.Ir.Expr.parts_of_bodyOp hb
    have hal : a.parts.length = 2 := by rw [hlen, hparts]; rfl
    obtain ⟨al, ab, hab⟩ : ∃ al ab, a.parts = [al, ab] := by
      match h : a.parts, hal with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    have hfl : Ann.Fits al l := by
      have := hfp (al, l) (by rw [hparts, hab]; simp)
      simpa using this
    have hl : l ∈ e.parts := by rw [hparts]; simp
    obtain ⟨o, ho, h1, h2⟩ := ih f al hfl (by have := parts_sizeOf_lt e l hl; omega)
    refine ⟨o, ?_, h1, h2⟩
    simp only [Expr.occFuel, List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨(l, al, false), ?_, ho⟩
    rw [children_some hb hab]
    simp

/-- The occurrences of an expression that no list operator's body holds are the expressions
reachable from it outside bodies, for evidence of the shape of the expression. -/
theorem occ_outreach {a : Ann} {e : Expr} (hfit : Ann.Fits a e) (x : Expr) :
    (∃ o ∈ Expr.occ a e, o.2.1 = false ∧ o.1 = x) ↔ OutReach e x := by
  constructor
  · rintro ⟨o, ho, hf, rfl⟩
    exact occ_to_reach _ a e hfit (le_refl _) o ho hf
  · intro h
    obtain ⟨o, ho, h1, h2⟩ := reach_to_occ h _ a hfit (le_refl _)
    exact ⟨o, ho, h2, h1⟩

end Lemma.Ir
