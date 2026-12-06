module
public import Proofs.TypeSound.Infra

/-! The local soundness lemma of the primitives, ranges and their ends and `member`.
The places that these forms read are the places of their parts, strictly.

The literal operands of a primitive are the values they are only when the memo gives the place of a
literal its literal (`LitMemo`): the soundness of the memo (`SoundIn`) says only that an outcome has
the type of its expression. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FPrim

/-! ## Strict operators -/

theorem violationOf_cases {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    ∃ S' h', o = .violation S' h' := by
  unfold violationOf at h
  by_cases hS : S = []
  · simp [hS] at h
  · simp only [hS, dite_false, Option.some.injEq] at h
    exact ⟨S, hS, h.symm⟩

theorem strict_cases {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) :
    (∃ S h', o = .violation S h') ∨
      ∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some o := by
  unfold strict at h
  by_cases hv : os.all Outcome.IsVal = true
  · simp only [hv, ite_true] at h
    obtain ⟨vs, hm, hf⟩ := Option.bind_eq_some_iff.mp h
    exact Or.inr ⟨vs, hm, hf⟩
  · simp only [hv, ite_false, Bool.false_eq_true] at h
    exact Or.inl (violationOf_cases h)

theorem Gets.mem {M : Memo} {ps : List Place} {os : List Outcome}
    (h : Gets M ps os) : ∀ o ∈ os, ∃ π ∈ ps, M π = some o := by
  induction h with
  | nil => simp
  | cons hm _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨_, by simp, hm⟩
    · obtain ⟨π, hπ, hh⟩ := ih o ho
      exact ⟨π, List.mem_cons_of_mem _ hπ, hh⟩

/-- When the outcomes read are all values, every place read has its value. -/
theorem Gets.values {M : Memo} {ps : List Place} {os : List Outcome}
    (h : Gets M ps os) {vs : List Value} (hm : os.mapM Outcome.value? = some vs) :
    List.Forall₂ (fun π v => M π = some (.val v)) ps vs := by
  induction h generalizing vs with
  | nil =>
    simp at hm
    subst hm
    exact List.Forall₂.nil
  | @cons π ps o os hmem _ ih =>
    cases o with
    | violation _ _ => simp [Outcome.value?] at hm
    | val v =>
      simp only [List.mapM_cons, Outcome.value?] at hm
      cases hm' : os.mapM Outcome.value? with
      | none => simp [hm'] at hm
      | some vs' =>
        simp [hm'] at hm
        subst hm
        exact List.Forall₂.cons hmem (ih hm')

/-! ## The parts of an expression -/

/-- The outcome of a part of an expression that holds no binder, at the place of the part, is typed
by every typing of the part, at the length of its evidence. -/
theorem part_outcome {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e : Expr} {a : Ann} {ps : List Expr}
    (H : LocalHyp c A L Mi Φ Γ ns) (ho : Occ c.prog A d Γ ns e a) (hps : e.parts = ps)
    (hl : a.parts.length = ps.length) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (i : Nat)
    (hi : i < ps.length) {T : Ty} {o : Outcome} (hT : Typed c.prog Γ ps[i] T)
    (hm : Mi ⟨Φ, ps[i]⟩ = some o) :
    OutcomeTy c.prog A Φ T (a.parts[i]'(by omega)).length o := by
  have hp : (ps[i], a.parts[i]'(by omega)) ∈ e.parts.zip a.parts := by
    subst hps
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  exact H.sound _ _ hm d Γ _ ns T H.frame (Occ.part ho hp hn hg) hT

/-- The values read by a strict read have the types of the parts, when those are types of elements
that are no instances. -/
theorem values_ofElem {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e : Expr} {a : Ann} {ps : List Expr}
    (H : LocalHyp c A L Mi Φ Γ ns) (ho : Occ c.prog A d Γ ns e a) (hps : e.parts = ps)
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
  change ValTy c.prog A Φ vs[i] (.elem ts[i]) _ at this
  generalize vs[i] = v at this ⊢
  generalize ts[i] = t at this hnoi ⊢
  cases this with
  | scalar h => exact h
  | inst => exact absurd hnoi (by simp [Elem.NoInstance])
  | row => exact absurd hnoi (by simp [Elem.NoInstance])


/-! ## The operand types of a primitive are no instances -/

theorem kind_noinst {a : Elem} {k : Kind} (h : a.kind? = some k) : a.NoInstance := by
  cases a <;> simp [Elem.kind?, Elem.NoInstance] at h ⊢

theorem ordered_noinst {a : Elem} (h : a.Ordered) : a.NoInstance := by
  cases a <;> simp [Elem.Ordered, Elem.NoInstance] at h ⊢

theorem kinds_noinst {a b : Elem} (ha : (a.kind?).isSome) (hb : (b.kind?).isSome) :
    a.NoInstance ∧ b.NoInstance := by
  obtain ⟨ka, hka⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨kb, hkb⟩ := Option.isSome_iff_exists.mp hb
  exact ⟨kind_noinst hka, kind_noinst hkb⟩

theorem addType_noinst {a b E : Elem} (h : addType a b = some E) : a.NoInstance ∧ b.NoInstance := by
  unfold addType at h
  split at h
  · simp [Elem.NoInstance]
  · revert h
    cases ha : a.kind? with
    | none => simp
    | some ka =>
      cases hb : b.kind? with
      | none => simp
      | some kb => intro _; exact ⟨kind_noinst ha, kind_noinst hb⟩

theorem mulType_noinst {a b E : Elem} (h : mulType a b = some E) : a.NoInstance ∧ b.NoInstance := by
  unfold mulType at h
  revert h
  cases ha : a.kind? with
  | none => simp
  | some ka =>
    cases hb : b.kind? with
    | none => simp
    | some kb => intro _; exact ⟨kind_noinst ha, kind_noinst hb⟩

theorem divType_noinst {a b E : Elem} (h : divType a b = some E) : a.NoInstance ∧ b.NoInstance := by
  unfold divType at h
  revert h
  cases ha : a.kind? with
  | none => simp
  | some ka =>
    cases hb : b.kind? with
    | none => simp
    | some kb => intro _; exact ⟨kind_noinst ha, kind_noinst hb⟩

theorem powType_noinst {a b : Elem} {l : Option ℚ} {E : Elem} (h : powType a b l = some E) :
    a.NoInstance ∧ b.NoInstance := by
  unfold powType at h
  revert h
  cases ha : a.kind? with
  | none => simp
  | some ka =>
    cases hb : b.kind? with
    | none => simp
    | some kb => intro _; exact ⟨kind_noinst ha, kind_noinst hb⟩

theorem roundType_noinst {l : List Elem} {E : Elem} (h : roundType l = some E) :
    ∀ x ∈ l, x.NoInstance := by
  intro x hx
  unfold roundType at h
  split at h
  · simp at hx
    subst hx
    revert h
    cases ha : x.kind? with
    | none => simp
    | some ka => intro _; exact kind_noinst ha
  · rename_i a s
    have hk : (a.kind?).isSome ∧ (s.kind?).isSome := by
      revert h
      cases ha : a.kind? <;> cases hs : s.kind? <;> simp
    have := kinds_noinst hk.1 hk.2
    simp at hx
    rcases hx with rfl | rfl
    · exact this.1
    · exact this.2
  · simp at h

theorem ite_ord_noinst {a b E E0 : Elem} (h : (if a = b ∧ a.Ordered then some E0 else none) = some E) :
    a.NoInstance ∧ b.NoInstance := by
  split_ifs at h with hc
  obtain ⟨rfl, ho⟩ := hc
  exact ⟨ordered_noinst ho, ordered_noinst ho⟩

theorem ite_is_noinst {a b E E0 : Elem}
    (h : (if a = b ∧ (a = .boolean ∨ a = .text ∨ a.Ordered) then some E0 else none) = some E) :
    a.NoInstance ∧ b.NoInstance := by
  split_ifs at h with hc
  obtain ⟨rfl, ho⟩ := hc
  rcases ho with rfl | rfl | ho
  · simp [Elem.NoInstance]
  · simp [Elem.NoInstance]
  · exact ⟨ordered_noinst ho, ordered_noinst ho⟩

theorem opType_noinst {op : Op} {args : List (Elem × Option ℚ)} {E : Elem}
    (h : opType op args = some E) : ∀ p ∈ args, p.1.NoInstance := by
  intro p hp
  unfold opType at h
  split at h
  all_goals try exact roundType_noinst h _ (List.mem_map_of_mem (f := fun x : Elem × Option ℚ => x.1) hp)
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at hp)
  all_goals try (rcases hp with rfl | rfl)
  all_goals try exact (addType_noinst h).1
  all_goals try exact (addType_noinst h).2
  all_goals try exact (mulType_noinst h).1
  all_goals try exact (mulType_noinst h).2
  all_goals try exact (divType_noinst h).1
  all_goals try exact (divType_noinst h).2
  all_goals try exact (powType_noinst h).1
  all_goals try exact (powType_noinst h).2
  all_goals try exact (ite_ord_noinst h).1
  all_goals try exact (ite_ord_noinst h).2
  all_goals try exact (ite_is_noinst h).1
  all_goals try exact (ite_is_noinst h).2
  all_goals try (simp [Elem.NoInstance]; done)
  simp at h


/-! ## Ranges -/

theorem scOf_cmp {E : Elem} {va vb : Value} (hE : E = .number ∨ ∃ m, E = .measure m)
    (ha : va.OfElem E) (hb : vb.OfElem E) :
    ∃ a b, scOf va = some a ∧ scOf vb = some b ∧ ∃ ord, a.cmp b = some ord := by
  rcases hE with rfl | ⟨m, rfl⟩
  · obtain ⟨x, rfl, _⟩ := ofElem_number.mp ha
    obtain ⟨y, rfl, _⟩ := ofElem_number.mp hb
    exact ⟨.num x, .num y, rfl, rfl, _, rfl⟩
  · obtain ⟨x, rfl, _⟩ := ofElem_measure.mp ha
    obtain ⟨y, rfl, _⟩ := ofElem_measure.mp hb
    cases m with
    | ratio => exact ⟨.ratio x, .ratio y, rfl, rfl, _, rfl⟩
    | dimension d => exact ⟨.num x, .num y, rfl, rfl, _, rfl⟩

theorem Sc.cmp_swap {a b : Sc} {ord : Ordering} (h : a.cmp b = some ord) :
    b.cmp a = some ord.swap := by
  cases a <;> cases b <;> simp [Sc.cmp] at h ⊢
  all_goals
    subst h
    exact Std.OrientedOrd.eq_swap

theorem orderedRange_ofElem {r : RangeOf} {va vb : Value} (ha : va.OfElem r.elem)
    (hb : vb.OfElem r.elem) : (orderedRange va vb).OfElem (.range r) := by
  have hE : r.elem = .number ∨ ∃ m, r.elem = .measure m := by
    cases r with
    | number => exact Or.inl rfl
    | measure m => exact Or.inr ⟨m, rfl⟩
  obtain ⟨a, b, hsa, hsb, ord, hord⟩ := scOf_cmp hE ha hb
  have hop : opCmp va vb = some ord := by simp [opCmp, hsa, hsb, hord]
  unfold orderedRange
  rw [hop]
  cases ord with
  | lt => exact ⟨ha, hb, a, b, hsa, hsb, Or.inl hord⟩
  | eq => exact ⟨ha, hb, a, b, hsa, hsb, Or.inr hord⟩
  | gt =>
    refine ⟨hb, ha, b, a, hsb, hsa, Or.inl ?_⟩
    simpa using Sc.cmp_swap hord

theorem ofElem_range {r : RangeOf} {v : Value} (h : v.OfElem (.range r)) :
    ∃ lo hi, v = .range lo hi ∧ lo.OfElem r.elem ∧ hi.OfElem r.elem := by
  cases v <;> simp [Value.OfElem] at h
  rename_i lo hi
  exact ⟨lo, hi, rfl, h.1, h.2.1⟩


/-! ## Strict forms -/

/-- A strict read of parts that are typed as elements that are no instances gives an outcome of a
type when the operation does, on values of those types. -/
theorem strict_sound {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e : Expr} {a : Ann} {ps : List Expr}
    (H : LocalHyp c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns e a) (hps : e.parts = ps)
    (hl : a.parts.length = ps.length) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    {ts : List Elem} (hlen : ps.length = ts.length)
    (hts : ∀ i (hi : i < ps.length), Typed c.prog Γ ps[i] (.elem (ts[i]'(by omega))))
    (hni : ∀ t ∈ ts, t.NoInstance) {os : List Outcome}
    {f : List Value → Option Outcome} {o : Outcome} {T : Ty} {n : Nat}
    (hG : Gets Mi (ps.map fun x => ⟨Φ, x⟩) os) (hstr : strict os f = some o)
    (hfin : ∀ vs, List.Forall₂ (fun π v => Mi π = some (.val v)) (ps.map fun x => ⟨Φ, x⟩) vs →
      vs.length = ts.length → (∀ i (hi : i < vs.length) (hit : i < ts.length),
        vs[i].OfElem ts[i]) → f vs = some o → OutcomeTy c.prog A Φ T n o) :
    OutcomeTy c.prog A Φ T n o := by
  rcases strict_cases hstr with ⟨S, h', rfl⟩ | ⟨vs, hm, hf⟩
  · exact trivial
  · have hF := Gets.values hG hm
    obtain ⟨hlen', hv⟩ := values_ofElem H hocc hps hl hn hg hlen hts hni hF
    exact hfin vs hF hlen' (fun i hi _ => hv i hi) hf

theorem sound_range {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame} {Γ : Scope}
    {ns : List Nat} {d : Nat} {lo hi : Expr} {a : Ann} {T : Ty} {rs : List Place} {o : Outcome}
    (I : Infra) (H : LocalHyp c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns (.range lo hi) a)
    (hT : TypedP c.prog Γ (.range lo hi) T) (hs : Step c Mi ⟨Φ, .range lo hi⟩ rs o) :
    OutcomeTy c.prog A Φ T a.length o := by
  cases hT with
  | @range _ _ r hlo hhi =>
    obtain ⟨F, b, hL⟩ := I.occLong c A L d Γ ns _ a H.setup hocc
    have hl : a.parts.length = [lo, hi].length := by cases hL; assumption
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
        exact ValTy.scalar (orderedRange_ofElem (hv 0 (by simp) (by simp)) (hv 1 (by simp) (by simp)))

theorem sound_lower {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame} {Γ : Scope}
    {ns : List Nat} {d : Nat} {x : Expr} {a : Ann} {T : Ty} {rs : List Place} {o : Outcome}
    (I : Infra) (H : LocalHyp c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns (.lower x) a)
    (hT : TypedP c.prog Γ (.lower x) T) (hs : Step c Mi ⟨Φ, .lower x⟩ rs o) :
    OutcomeTy c.prog A Φ T a.length o := by
  cases hT with
  | @lower _ r hx =>
    obtain ⟨F, b, hL⟩ := I.occLong c A L d Γ ns _ a H.setup hocc
    have hl : a.parts.length = [x].length := by cases hL; assumption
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

theorem sound_upper {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame} {Γ : Scope}
    {ns : List Nat} {d : Nat} {x : Expr} {a : Ann} {T : Ty} {rs : List Place} {o : Outcome}
    (I : Infra) (H : LocalHyp c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns (.upper x) a)
    (hT : TypedP c.prog Γ (.upper x) T) (hs : Step c Mi ⟨Φ, .upper x⟩ rs o) :
    OutcomeTy c.prog A Φ T a.length o := by
  cases hT with
  | @upper _ r hx =>
    obtain ⟨F, b, hL⟩ := I.occLong c A L d Γ ns _ a H.setup hocc
    have hl : a.parts.length = [x].length := by cases hL; assumption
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

theorem sound_within {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame} {Γ : Scope}
    {ns : List Nat} {d : Nat} {x y : Expr} {a : Ann} {T : Ty} {rs : List Place} {o : Outcome}
    (I : Infra) (H : LocalHyp c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns (.member x y) a)
    (hT : TypedP c.prog Γ (.member x y) T) (hs : Step c Mi ⟨Φ, .member x y⟩ rs o) :
    OutcomeTy c.prog A Φ T a.length o := by
  cases hT with
  | @member _ _ r hx hy =>
    obtain ⟨F, b, hL⟩ := I.occLong c A L d Γ ns _ a H.setup hocc
    have hl : a.parts.length = [x, y].length := by cases hL; assumption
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

theorem sound_prim {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame} {Γ : Scope}
    {ns : List Nat} {d : Nat} {op : Op} {es : List Expr} {a : Ann} {T : Ty} {rs : List Place}
    {o : Outcome} (I : Infra) (hlit : LitMemo Mi) (H : LocalHyp c A L Mi Φ Γ ns)
    (hocc : Occ c.prog A d Γ ns (.prim op es) a) (hT : TypedP c.prog Γ (.prim op es) T)
    (hs : Step c Mi ⟨Φ, .prim op es⟩ rs o) : OutcomeTy c.prog A Φ T a.length o := by
  cases hT with
  | @prim _ _ ts E hlen hts hop hw =>
    obtain ⟨F, b, hL⟩ := I.occLong c A L d Γ ns _ a H.setup hocc
    have hl : a.parts.length = es.length := by cases hL; assumption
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

/-- The forms of the family that no literal matters to. -/
def Fam.primRest : Expr → Prop
  | .range .. => True
  | .lower _ => True
  | .upper _ => True
  | .member .. => True
  | _ => False

/-- The primitives. -/
def Fam.primOp : Expr → Prop
  | .prim .. => True
  | _ => False

/-- `SoundFam`, for a memo that gives the place of a literal number that number. -/
def SoundFamLit (Fam : Expr → Prop) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (Φ : Frame) (Γ : Scope) (ns : List Nat)
    (d : Nat) (e : Expr) (a : Ann) (T : Ty) (rs : List Place) (o : Outcome),
    LitMemo Mi → Fam e → LocalHyp c A L Mi Φ Γ ns → Occ c.prog A d Γ ns e a →
    TypedP c.prog Γ e T → Step c Mi ⟨Φ, e⟩ rs o → OutcomeTy c.prog A Φ T a.length o

/-- Ranges, their ends and `member`: the local soundness lemma as it is stated. -/
theorem soundFam_primRest (I : Infra) : SoundFam Fam.primRest := by
  intro c A L Mi Φ Γ ns d e a T rs o hf H hocc hT hs
  cases e <;> simp only [Fam.primRest] at hf
  · exact FPrim.sound_range I H hocc hT hs
  · exact FPrim.sound_lower I H hocc hT hs
  · exact FPrim.sound_upper I H hocc hT hs
  · exact FPrim.sound_within I H hocc hT hs

/-- Primitives, when the memo gives the place of a literal number that number. -/
theorem soundFamLit_primOp (I : Infra) : SoundFamLit Fam.primOp := by
  intro c A L Mi Φ Γ ns d e a T rs o hlit hf H hocc hT hs
  cases e <;> simp only [Fam.primOp] at hf
  exact FPrim.sound_prim I hlit H hocc hT hs

/-- The family of the task, when the memo gives the place of a literal number that number. -/
theorem soundFamLit_prim (I : Infra) : SoundFamLit Fam.prim := by
  intro c A L Mi Φ Γ ns d e a T rs o hlit hf H hocc hT hs
  cases e <;> simp only [Fam.prim] at hf
  · exact FPrim.sound_prim I hlit H hocc hT hs
  · exact FPrim.sound_range I H hocc hT hs
  · exact FPrim.sound_lower I H hocc hT hs
  · exact FPrim.sound_upper I H hocc hT hs
  · exact FPrim.sound_within I H hocc hT hs

/-- The local soundness of the primitives and the forms of ranges. -/
theorem soundFam_prim (I : Infra) : SoundFam Fam.prim := by
  intro c A L Mi Φ Γ ns d e a T rs o hf H hocc hT hs
  exact soundFamLit_prim I c A L Mi Φ Γ ns d e a T rs o H.lit hf H hocc hT hs

end Lemma.Ir
