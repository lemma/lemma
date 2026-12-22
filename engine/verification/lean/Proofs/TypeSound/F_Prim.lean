module
public import Proofs.Veto
public import Proofs.OccurrenceShape
public import Proofs.Math.NumericView
public import Proofs.TypeSound.Infra
public import Proofs.Common
public import Proofs.TypeSound.P_ReadsSup

/-! The local soundness lemma of the primitives, ranges and their ends and `member`.
The places that these forms read are the places of their parts, strictly.

The literal operands of a primitive are the values they are only when the memo gives the place of a
literal its literal (`LitMemo`): the soundness of the memo (`SoundIn`) says only that an outcome has
the type of its expression. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FPrim

/-! ## The parts of an expression -/

/-- The outcome of a part of an expression that holds no binder, at the place of the part, is typed
by every typing of the part, at the length of its evidence. -/
theorem part_outcome {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {d : Nat} {e : Expr} {a : Ann} {ps : List Expr}
    (H : LocalHyp c A Mi Φ Γ) (ho : Occ c.prog A d Γ e a) (hps : e.parts = ps)
    (hl : a.parts.length = ps.length) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (i : Nat)
    (hi : i < ps.length) {T : Ty} {o : Outcome} (hT : Typed c.prog Γ ps[i] T)
    (hm : Mi ⟨Φ, ps[i]⟩ = some o) :
    OutcomeTy c.prog A Φ T o := by
  have hp : (ps[i], a.parts[i]'(by omega)) ∈ e.parts.zip a.parts := by
    subst hps
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  exact H.sound _ _ hm d Γ _ T H.frame (Occ.part ho hp hn hg) hT

/-- The values read by a strict read have the types of the parts, when those are types of elements
that are no instances. -/
theorem values_ofElem {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {d : Nat} {e : Expr} {a : Ann} {ps : List Expr}
    (H : LocalHyp c A Mi Φ Γ) (ho : Occ c.prog A d Γ e a) (hps : e.parts = ps)
    (hl : a.parts.length = ps.length) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    {ts : List Elem} (hlen : ps.length = ts.length)
    (hts : ∀ i (hi : i < ps.length), Typed c.prog Γ ps[i] (.elem (ts[i]'(by omega))))
    (hni : ∀ t ∈ ts, t.NoInstance) {vs : List Value}
    (hF : List.Forall₂ (fun π v => Mi π = some (.val v)) (ps.map fun x => ⟨Φ, x⟩) vs) :
    vs.length = ts.length ∧ ∀ i (hi : i < vs.length), vs[i].OfElem (ts[i]'(by
      have := hF.length_eq; simp at this; omega)) := by
  have hlv : vs.length = ps.length := by have := hF.length_eq; simpa using this.symm
  refine ⟨by omega, fun i hi => ?_⟩
  have hip : i < ps.length := by omega
  have hit : i < ts.length := by omega
  have hmi : Mi ⟨Φ, ps[i]⟩ = some (.val vs[i]) := by
    have := List.forall₂_iff_get.mp hF
    have h2 := this.2 i (by simp; omega) hi
    simpa using h2
  have := part_outcome H ho hps hl hn hg i hip (hts i hip) hmi
  have hnoi := hni ts[i] (List.getElem_mem hit)
  change ValTy c.prog A Φ vs[i] (.elem ts[i]) at this
  generalize vs[i] = v at this ⊢
  generalize ts[i] = t at this hnoi ⊢
  cases this with
  | scalar h => exact h
  | inst => exact absurd hnoi (by simp [Elem.NoInstance])
  | row => exact absurd hnoi (by simp [Elem.NoInstance])

/-! ## The operand types of a primitive are no instances -/

theorem ite_ord_noinst {a b E E0 : Elem} (h : (if a = b ∧ a.Ordered then some E0 else none) = some E) :
    a.NoInstance ∧ b.NoInstance := by
  split_ifs at h with hc
  obtain ⟨rfl, ho⟩ := hc
  exact ⟨Lemma.Ir.Typing.elem_noInstance_of_ordered ho, Lemma.Ir.Typing.elem_noInstance_of_ordered ho⟩

theorem ite_is_noinst {a b E E0 : Elem}
    (h : (if a = b ∧ (a = .boolean ∨ a = .text ∨ a.Ordered) then some E0 else none) = some E) :
    a.NoInstance ∧ b.NoInstance := by
  split_ifs at h with hc
  obtain ⟨rfl, ho⟩ := hc
  rcases ho with rfl | rfl | ho
  · simp [Elem.NoInstance]
  · simp [Elem.NoInstance]
  · exact ⟨Lemma.Ir.Typing.elem_noInstance_of_ordered ho, Lemma.Ir.Typing.elem_noInstance_of_ordered ho⟩

theorem opType_noinst {op : Op} {args : List (Elem × Option ℚ)} {E : Elem}
    (h : opType op args = some E) : ∀ p ∈ args, p.1.NoInstance := by
  intro p hp
  unfold opType at h
  split at h
  all_goals try exact Lemma.Ir.Typing.roundType_ni h _ (List.mem_map_of_mem (f := fun x : Elem × Option ℚ => x.1) hp)
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at hp)
  all_goals try (rcases hp with rfl | rfl)
  all_goals try exact (Lemma.Ir.Typing.addType_ni h).1
  all_goals try exact (Lemma.Ir.Typing.addType_ni h).2
  all_goals try exact (Lemma.Ir.Typing.mulType_ni h).1
  all_goals try exact (Lemma.Ir.Typing.mulType_ni h).2
  all_goals try exact (Lemma.Ir.Typing.divType_ni h).1
  all_goals try exact (Lemma.Ir.Typing.divType_ni h).2
  all_goals try exact (Lemma.Ir.Typing.powType_ni h).1
  all_goals try exact (Lemma.Ir.Typing.powType_ni h).2
  all_goals try exact (ite_ord_noinst h).1
  all_goals try exact (ite_ord_noinst h).2
  all_goals try exact (ite_is_noinst h).1
  all_goals try exact (ite_is_noinst h).2
  all_goals try (simp [Elem.NoInstance]; done)
  simp at h

/-! ## Ranges -/

theorem ofElem_range {r : RangeOf} {v : Value} (h : v.OfElem (.range r)) :
    ∃ lo hi, v = .range lo hi ∧ lo.OfElem r.elem ∧ hi.OfElem r.elem := by
  cases v <;> simp [Value.OfElem] at h
  rename_i lo hi
  exact ⟨lo, hi, rfl, h.1, h.2.1⟩

/-! ## Strict forms -/

/-- A strict read of parts that are typed as elements that are no instances gives an outcome of a
type when the operation does, on values of those types. -/
theorem strict_sound {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {d : Nat} {e : Expr} {a : Ann} {ps : List Expr}
    (H : LocalHyp c A Mi Φ Γ) (hocc : Occ c.prog A d Γ e a) (hps : e.parts = ps)
    (hl : a.parts.length = ps.length) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    {ts : List Elem} (hlen : ps.length = ts.length)
    (hts : ∀ i (hi : i < ps.length), Typed c.prog Γ ps[i] (.elem (ts[i]'(by omega))))
    (hni : ∀ t ∈ ts, t.NoInstance) {os : List Outcome}
    {f : List Value → Option Outcome} {o : Outcome} {T : Ty}
    (hG : Gets Mi (ps.map fun x => ⟨Φ, x⟩) os) (hstr : strict os f = some o)
    (hfin : ∀ vs, List.Forall₂ (fun π v => Mi π = some (.val v)) (ps.map fun x => ⟨Φ, x⟩) vs →
      vs.length = ts.length → (∀ i (hi : i < vs.length) (hit : i < ts.length),
        vs[i].OfElem ts[i]) → f vs = some o → OutcomeTy c.prog A Φ T o) :
    OutcomeTy c.prog A Φ T o := by
  rcases Lemma.Ir.FSeek.strict_cases hstr with ⟨S, h', rfl⟩ | ⟨vs, hm, hf⟩
  · exact trivial
  · have hF := Gets.values hG hm
    obtain ⟨hlen', hv⟩ := values_ofElem H hocc hps hl hn hg hlen hts hni hF
    exact hfin vs hF hlen' (fun i hi _ => hv i hi) hf

theorem sound_range {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {Γ : Scope}
    {d : Nat} {lo hi : Expr} {a : Ann} {T : Ty} {rs : List Place} {o : Outcome}
    (H : LocalHyp c A Mi Φ Γ) (hocc : Occ c.prog A d Γ (.range lo hi) a)
    (hT : TypedP c.prog Γ (.range lo hi) T) (hs : Step c Mi ⟨Φ, .range lo hi⟩ rs o) :
    OutcomeTy c.prog A Φ T o := by
  cases hT with
  | @range _ _ r hlo hhi =>
    have hl : a.parts.length = [lo, hi].length := hocc.arity (H.setup).shaped
    cases hs with
    | range hG hstr =>
      refine strict_sound H hocc (ps := [lo, hi]) (ts := [r.elem, r.elem]) rfl hl rfl
        (by simp [Expr.IsGiven]) rfl ?_ (by
          intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> cases r <;> simp [RangeOf.elem, Elem.NoInstance]) hG hstr ?_
      · intro i hi'
        have : i = 0 ∨ i = 1 := by simp at hi'; omega
        rcases this with rfl | rfl
        · exact hlo
        · exact hhi
      · intro vs _ hlen hv hf
        rcases vs with _ | ⟨va, _ | ⟨vb, _ | ⟨vc, vs⟩⟩⟩
        all_goals try (simp at hlen; done)
        simp [rangeOut] at hf
        subst hf
        exact ValTy.scalar (Lemma.Ir.orderedRange_ofElem (hv 0 (by simp) (by simp)) (hv 1 (by simp) (by simp)))

theorem sound_lower {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {Γ : Scope}
    {d : Nat} {x : Expr} {a : Ann} {T : Ty} {rs : List Place} {o : Outcome}
    (H : LocalHyp c A Mi Φ Γ) (hocc : Occ c.prog A d Γ (.lower x) a)
    (hT : TypedP c.prog Γ (.lower x) T) (hs : Step c Mi ⟨Φ, .lower x⟩ rs o) :
    OutcomeTy c.prog A Φ T o := by
  cases hT with
  | @lower _ r hx =>
    have hl : a.parts.length = [x].length := hocc.arity (H.setup).shaped
    cases hs with
    | lower hG hstr =>
      refine strict_sound H hocc (ps := [x]) (ts := [.range r]) rfl hl rfl
        (by simp [Expr.IsGiven]) rfl ?_ (by simp [Elem.NoInstance]) hG hstr ?_
      · intro i hi'
        have : i = 0 := by simp at hi'; omega
        subst this
        exact hx
      · intro vs _ hlen hv hf
        rcases vs with _ | ⟨va, _ | ⟨vb, vs⟩⟩
        all_goals try (simp at hlen; done)
        obtain ⟨lo, hi, rfl, hlo, _⟩ := ofElem_range (hv 0 (by simp) (by simp))
        simp [endOut] at hf
        subst hf
        exact ValTy.scalar hlo

theorem sound_upper {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {Γ : Scope}
    {d : Nat} {x : Expr} {a : Ann} {T : Ty} {rs : List Place} {o : Outcome}
    (H : LocalHyp c A Mi Φ Γ) (hocc : Occ c.prog A d Γ (.upper x) a)
    (hT : TypedP c.prog Γ (.upper x) T) (hs : Step c Mi ⟨Φ, .upper x⟩ rs o) :
    OutcomeTy c.prog A Φ T o := by
  cases hT with
  | @upper _ r hx =>
    have hl : a.parts.length = [x].length := hocc.arity (H.setup).shaped
    cases hs with
    | upper hG hstr =>
      refine strict_sound H hocc (ps := [x]) (ts := [.range r]) rfl hl rfl
        (by simp [Expr.IsGiven]) rfl ?_ (by simp [Elem.NoInstance]) hG hstr ?_
      · intro i hi'
        have : i = 0 := by simp at hi'; omega
        subst this
        exact hx
      · intro vs _ hlen hv hf
        rcases vs with _ | ⟨va, _ | ⟨vb, vs⟩⟩
        all_goals try (simp at hlen; done)
        obtain ⟨lo, hi, rfl, _, hhi⟩ := ofElem_range (hv 0 (by simp) (by simp))
        simp [endOut] at hf
        subst hf
        exact ValTy.scalar hhi

theorem sound_within {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {Γ : Scope}
    {d : Nat} {x y : Expr} {a : Ann} {T : Ty} {rs : List Place} {o : Outcome}
    (H : LocalHyp c A Mi Φ Γ) (hocc : Occ c.prog A d Γ (.member x y) a)
    (hT : TypedP c.prog Γ (.member x y) T) (hs : Step c Mi ⟨Φ, .member x y⟩ rs o) :
    OutcomeTy c.prog A Φ T o := by
  cases hT with
  | @member _ _ r hx hy =>
    have hl : a.parts.length = [x, y].length := hocc.arity (H.setup).shaped
    cases hs with
    | member hG hstr =>
      refine strict_sound H hocc (ps := [x, y]) (ts := [r.elem, .range r]) rfl hl rfl
        (by simp [Expr.IsGiven]) rfl ?_ (by
          intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> cases r <;> simp [RangeOf.elem, Elem.NoInstance]) hG hstr ?_
      · intro i hi'
        have : i = 0 ∨ i = 1 := by simp at hi'; omega
        rcases this with rfl | rfl
        · exact hx
        · exact hy
      · intro vs _ hlen hv hf
        rcases vs with _ | ⟨va, _ | ⟨vb, _ | ⟨vc, vs⟩⟩⟩
        all_goals try (simp at hlen; done)
        obtain ⟨lo, hi, rfl, _, _⟩ := ofElem_range (hv 1 (by simp) (by simp))
        simp only [memberOut] at hf
        split at hf
        · simp at hf
          subst hf
          exact ValTy.scalar trivial
        · simp at hf

/-- The values that a memo that gives the place of a literal number that number holds for the
operands of a primitive, of the types `ts`, are operands of those types (`Operands`). -/
theorem operands_of {Mi : Memo} {Φ : Frame} {es : List Expr} {ts : List Elem} {vs : List Value}
    (hlit : LitMemo Mi) (hlen : es.length = ts.length)
    (hF : List.Forall₂ (fun π v => Mi π = some (.val v)) (es.map fun x => (⟨Φ, x⟩ : Place)) vs)
    (hlv : vs.length = ts.length)
    (hv : ∀ i (hi : i < vs.length) (hit : i < ts.length), vs[i].OfElem ts[i]) :
    Operands vs ts (es.map Expr.lit?) := by
  have hlsl : (es.map Expr.lit?).length = ts.length := by simp [hlen]
  refine ⟨hlv, hlsl.symm, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.getElem_zip]
    exact hv i (by simp at hi; omega) (by simp at hi; omega)
  · intro p hp q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.getElem_zip] at hq ⊢
    have hie : i < es.length := by simp at hi; omega
    have hq' : es[i].lit? = some q := by simpa using hq
    have hei : es[i] = .number q := by
      revert hq'
      cases es[i] <;> simp [Expr.lit?]
    have hm : Mi ⟨Φ, es[i]⟩ = some (.val vs[i]) := by
      simpa using (List.forall₂_iff_get.mp hF).2 i (by simp; omega) (by simp at hi; omega)
    rw [hei] at hm
    have := hlit _ _ _ hm
    simpa using this

theorem sound_prim {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {Γ : Scope}
    {d : Nat} {op : Op} {es : List Expr} {a : Ann} {T : Ty} {rs : List Place}
    {o : Outcome} (hlit : LitMemo Mi) (H : LocalHyp c A Mi Φ Γ)
    (hocc : Occ c.prog A d Γ (.prim op es) a) (hT : TypedP c.prog Γ (.prim op es) T)
    (hs : Step c Mi ⟨Φ, .prim op es⟩ rs o) : OutcomeTy c.prog A Φ T o := by
  cases hT with
  | @prim _ _ ts E hlen hts hop hw =>
    have hl : a.parts.length = es.length := hocc.arity (H.setup).shaped
    cases hs with
    | prim hG hstr =>
      have hni : ∀ t ∈ ts, t.NoInstance := by
        intro t ht
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
        refine opType_noinst hop (ts[i], (es.map Expr.lit?)[i]'(by simp; omega)) ?_
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp; omega, by simp⟩
      refine strict_sound H hocc (ps := es) (ts := ts) rfl hl rfl (by simp [Expr.IsGiven]) hlen
        ?_ hni hG hstr ?_
      · intro i hi
        refine hts (es[i], ts[i]'(by omega)) ?_
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp; omega, by simp⟩
      · intro vs hF hlv hv hf
        have hops := operands_of hlit hlen hF hlv hv
        obtain ⟨r, hr, hok⟩ := primitiveSound c.δ op vs ts (es.map Expr.lit?) E hops hop
        unfold primOut at hf
        rw [hr] at hf
        cases r with
        | ok v =>
          simp at hf
          subst hf
          exact ValTy.scalar (hok v rfl)
        | error cause =>
          simp at hf
          subst hf
          exact trivial

end FPrim

/-- `SoundFam`, for a memo that gives the place of a literal number that number. -/
def SoundFamLit (Fam : Expr → Prop) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (Mi : Memo) (Φ : Frame) (Γ : Scope)
    (d : Nat) (e : Expr) (a : Ann) (T : Ty) (rs : List Place) (o : Outcome),
    LitMemo Mi → Fam e → LocalHyp c A Mi Φ Γ → Occ c.prog A d Γ e a →
    TypedP c.prog Γ e T → Step c Mi ⟨Φ, e⟩ rs o → OutcomeTy c.prog A Φ T o

/-- The family of the task, when the memo gives the place of a literal number that number. -/
theorem soundFamLit_prim : SoundFamLit Fam.prim := by
  intro c A Mi Φ Γ d e a T rs o hlit hf H hocc hT hs
  cases e <;> simp only [Fam.prim] at hf
  · exact FPrim.sound_prim hlit H hocc hT hs
  · exact FPrim.sound_range H hocc hT hs
  · exact FPrim.sound_lower H hocc hT hs
  · exact FPrim.sound_upper H hocc hT hs
  · exact FPrim.sound_within H hocc hT hs
  · cases hT
    cases hs
    exact Outcome.inspectVeto_typed ..

/-- The local soundness of the primitives and the forms of ranges. -/
theorem soundFam_prim : SoundFam Fam.prim := by
  intro c A Mi Φ Γ d e a T rs o hf H hocc hT hs
  exact soundFamLit_prim c A Mi Φ Γ d e a T rs o H.lit hf H hocc hT hs

end Lemma.Ir
