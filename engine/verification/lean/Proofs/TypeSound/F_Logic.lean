module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Infra

/-! The local soundness lemma of the logic forms: `and`, `or`, `choose` and `append`. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

namespace FLogic

/-! ## Reading helpers -/

theorem exists_mem_zip {α β : Type} {xs : List α} {ys : List β} (h : ys.length = xs.length)
    {x : α} (hx : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨ys[i], List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp⟩⟩

/-- The outcome of a part of an expression that holds no binder, at the place of the part. -/
theorem part_sound {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e : Expr} {a : Ann}
    (H : LocalHypFor mode c A L Mi Φ Γ ns) (ho : Occ c.prog A d Γ ns e a) (hn : e.bodyOp? = none)
    (hg : ¬ e.IsGiven) {x : Expr} {pa : Ann} (hp : (x, pa) ∈ e.parts.zip a.parts) {T : Ty}
    (hT : Typed c.prog Γ x T) {o : Outcome} (hm : Mi ⟨Φ, x⟩ = some o) :
    OutcomeTyFor mode c.prog A Φ T pa.length o :=
  H.sound _ _ hm d Γ _ ns T H.frame (Occ.part ho hp hn hg) hT

/-! ## The junctions -/

theorem violationOf_cases {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    ∃ S' h', o = .violation S' h' := by
  unfold violationOf at h
  split at h
  · simp at h
  · cases h
    exact ⟨_, _, rfl⟩

theorem needed_cases {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o) :
    ∃ S h', o = .violation S h' :=
  violationOf_cases h

/-- An outcome of a boolean: a boolean value or a violation. -/
def BoolOut : Outcome → Prop
  | .val v => ∃ x, v = .bool x
  | .violation .. => True

theorem boolOut_of_ty {c : Ctx} {A : Annotations} {Φ : Frame} {n : Nat} {o : Outcome}
    (h : OutcomeTyFor mode c.prog A Φ (.elem .boolean) n o) : BoolOut o := by
  cases o with
  | val v =>
    cases h with
    | scalar h =>
      cases v with
      | bool x => exact ⟨x, rfl⟩
      | _ => simp [Value.OfElem] at h
  | violation => trivial

theorem ty_of_boolOut {c : Ctx} {A : Annotations} {Φ : Frame} {n : Nat} {o : Outcome}
    (h : BoolOut o) : OutcomeTyFor mode c.prog A Φ (.elem .boolean) n o := by
  cases o with
  | val v =>
    obtain ⟨x, rfl⟩ := h
    exact ValTy.scalar (by simp [Value.OfElem])
  | violation => trivial

theorem junction_bool (b : Bool) {os : List Outcome} {o : Outcome}
    (h : junction b os = some o) : BoolOut o := by
  unfold junction at h
  by_cases h1 : os.any (Outcome.IsBool b) = true
  · simp only [h1, ite_true] at h
    cases h
    exact ⟨b, rfl⟩
  · simp only [h1] at h
    by_cases h2 : os.all Outcome.IsVal = true
    · simp only [h2, ite_true] at h
      cases h
      exact ⟨!b, rfl⟩
    · simp only [h2] at h
      obtain ⟨S, h', rfl⟩ := violationOf_cases h
      trivial

/-! ## `choose` -/

theorem choose_parts {bs : List (Expr × Expr)} {ys : List Ann}
    (hl : ys.length = (bs.flatMap fun b => [b.1, b.2]).length) :
    ∀ b ∈ bs, ∃ ca ba j, (b.1, ca) ∈ (bs.flatMap fun b => [b.1, b.2]).zip ys ∧
      (b.2, ba) ∈ (bs.flatMap fun b => [b.1, b.2]).zip ys ∧ ys[2 * j + 1]? = some ba := by
  induction bs generalizing ys with
  | nil => simp
  | cons b0 bs ih =>
    intro b hb
    simp only [List.flatMap_cons, List.cons_append, List.length_cons,
      List.length_append, List.length_flatMap] at hl
    match ys, hl with
    | y1 :: y2 :: ys', hl =>
      have hl' : ys'.length = (bs.flatMap fun b => [b.1, b.2]).length := by
        simp [List.length_flatMap] at hl ⊢; omega
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨y1, y2, 0, by simp, by simp, by simp⟩
      · obtain ⟨ca, ba, j, h1, h2, h3⟩ := ih hl' b hb
        refine ⟨ca, ba, j + 1, ?_, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.cons_append, List.zip_cons_cons]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)
        · simp only [List.flatMap_cons, List.cons_append, List.zip_cons_cons]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)
        · have : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
          rw [this]; simpa using h3

theorem outcome_mono (I : InfraFor mode) {c : Ctx} {A : Annotations} {Φ : Frame} {T : Ty} {n n' : Nat}
    {o : Outcome} (h : OutcomeTyFor mode c.prog A Φ T n o) (hn : mode.fits n n') :
    OutcomeTyFor mode c.prog A Φ T n' o := by
  cases o with
  | val v => exact I.valTyMono.1 _ _ _ _ _ _ _ h hn
  | violation => trivial

theorem chooses_sound {Mi : Memo} {Φ : Frame} {dd : Expr} {bs : List (Expr × Expr)}
    {Q : Outcome → Prop} (hd : ∀ o, Mi ⟨Φ, dd⟩ = some o → Q o)
    (hb : ∀ cond body, (cond, body) ∈ bs → ∀ o, Mi ⟨Φ, body⟩ = some o → Q o)
    (hc : ∀ cond body, (cond, body) ∈ bs → ∀ o, Mi ⟨Φ, cond⟩ = some o → o.NoValue → Q o) :
    ∀ (rest : List (Expr × Expr)) (rs : List Place) (o : Outcome), (∀ x ∈ rest, x ∈ bs) →
      Chooses Mi Φ rest dd rs o → Q o := by
  intro rest rs o hsub hC
  revert hsub
  induction hC with
  | default hm => intro _; exact hd _ hm
  | isTrue hc' hb' => intro hsub; exact hb _ _ (hsub _ (List.mem_cons_self ..)) _ hb'
  | isFalse hc' hr ih => intro hsub; exact ih hd (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
  | other hc' hn' => intro hsub; exact hc _ _ (hsub _ (List.mem_cons_self ..)) _ hc' hn'

theorem strict_cases {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) :
    (∃ S h', o = .violation S h') ∨
      ∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some o := by
  unfold strict at h
  by_cases hv : os.all Outcome.IsVal = true
  · simp only [hv, ite_true] at h
    cases hm : os.mapM Outcome.value? with
    | none => simp [hm] at h
    | some vs =>
      rw [hm] at h
      exact Or.inr ⟨vs, rfl, by simpa using h⟩
  · simp only [hv] at h
    exact Or.inl (needed_cases h)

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

theorem appendOut_cases {vs : List Value} {o : Outcome} (h : appendOut vs = some o) :
    ∃ va vb t1 t2, vs = [va, vb] ∧ va.asList? = some t1 ∧ vb.asList? = some t2 ∧
      o = .val (.list (t1 ++ t2)) := by
  unfold appendOut at h
  split at h
  · rename_i va vb
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t1, h1, t2, h2, rfl⟩ := h
    exact ⟨va, vb, t1, t2, rfl, h1, h2, rfl⟩
  · simp at h

end FLogic

theorem soundFam_logic (I : InfraFor mode) : SoundFamFor mode Fam.logic := by
  intro c A L Mi Φ Γ ns d e a T rs o hfam hL hOcc hTP hStep
  have hl := hOcc.arity (LengthMode.structure_of_check hL.setup).shaped
  cases e with
  | and es =>
    cases hTP with
    | and hT =>
    cases hStep with
    | and hG ho =>
      exact FLogic.ty_of_boolOut (FLogic.junction_bool _ ho)
  | or es =>
    cases hTP with
    | or hT =>
    cases hStep with
    | or hG ho =>
      exact FLogic.ty_of_boolOut (FLogic.junction_bool _ ho)
  | choose dd bs ty =>
    cases hTP with
    | choose hd hc hb hw =>
    cases hStep with
    | choose hC =>
    obtain ⟨ad, ys, hay⟩ : ∃ ad ys, a.parts = ad :: ys := by
      cases hh : a.parts with
      | nil => simp [hh, Expr.parts] at hl
      | cons ad ys => exact ⟨ad, ys, rfl⟩
    have hn : (Expr.choose dd bs T).bodyOp? = none := by simp [Expr.bodyOp?]
    have hg : ¬ (Expr.choose dd bs T).IsGiven := by simp [Expr.IsGiven]
    have hself (bounded : Setup c A L) : (∀ x, a.parts[0]? = some x → x.length ≤ a.length) ∧
        ∀ j x, a.parts[2 + 2 * j]? = some x → x.length ≤ a.length := I.self_bound bounded hOcc
    have hlys : ys.length = (bs.flatMap fun b => [b.1, b.2]).length := by
      simp only [hay, Expr.parts, List.length_cons] at hl
      omega
    have hzip : ∀ x y, (x, y) ∈ (bs.flatMap fun b => [b.1, b.2]).zip ys →
        (x, y) ∈ (Expr.choose dd bs T).parts.zip a.parts := by
      intro x y h
      rw [hay]
      simp only [Expr.parts, List.zip_cons_cons]
      exact List.mem_cons_of_mem _ h
    have hdl : mode.fits ad.length a.length := LengthMode.of_bound hL.setup fun bounded =>
      (hself bounded).1 ad (by simp [hay])
    have hdmem : (dd, ad) ∈ (Expr.choose dd bs T).parts.zip a.parts := by
      rw [hay]; simp [Expr.parts]
    have hdout : ∀ o', Mi ⟨Φ, dd⟩ = some o' → OutcomeTyFor mode c.prog A Φ T a.length o' := fun o' hm =>
      FLogic.outcome_mono I (FLogic.part_sound hL hOcc hn hg hdmem hd hm) hdl
    have key := FLogic.chooses_sound (Q := OutcomeTyFor mode c.prog A Φ T a.length) (bs := bs) hdout
      (by
        intro cond body hbm o' hb'
        obtain ⟨ca, ba, j, h1, h2, h3⟩ := FLogic.choose_parts hlys _ hbm
        have hbl : mode.fits ba.length a.length := by
          apply LengthMode.of_bound hL.setup
          intro bounded
          refine (hself bounded).2 j ba ?_
          rw [hay, show 2 + 2 * j = (2 * j + 1) + 1 by omega]
          exact h3
        exact FLogic.outcome_mono I
          (FLogic.part_sound hL hOcc hn hg (hzip _ _ h2) (hb _ hbm) hb') hbl)
      (by
        intro cond body hbm o' hc' hn'
        obtain ⟨ca, ba, j, h1, h2, h3⟩ := FLogic.choose_parts hlys _ hbm
        cases o' with
        | val v => exact absurd rfl (hn' v)
        | violation => trivial)
    exact key _ _ _ (fun b hb' => List.mem_reverse.mp hb') hC
  | append x y =>
    cases hTP with
    | append hx hy hw =>
    cases hStep with
    | append hG ho =>
    obtain ⟨pa, pb, hay⟩ : ∃ pa pb, a.parts = [pa, pb] := by
      cases hh : a.parts with
      | nil => simp [hh, Expr.parts] at hl
      | cons pa ys =>
        cases ys with
        | nil => simp [hh, Expr.parts] at hl
        | cons pb zs =>
          cases zs with
          | nil => exact ⟨pa, pb, rfl⟩
          | cons => simp [hh, Expr.parts] at hl
    have hn : (Expr.append x y).bodyOp? = none := by simp [Expr.bodyOp?]
    have hg : ¬ (Expr.append x y).IsGiven := by simp [Expr.IsGiven]
    have hlen : mode.fits (pa.length + pb.length) a.length := LengthMode.of_bound hL.setup fun bounded =>
      I.self_bound bounded hOcc pa pb hay
    have hmx : (x, pa) ∈ (Expr.append x y).parts.zip a.parts := by
      rw [hay]; simp [Expr.parts]
    have hmy : (y, pb) ∈ (Expr.append x y).parts.zip a.parts := by
      rw [hay]; simp [Expr.parts]
    have hox : ∀ o', Mi ⟨Φ, x⟩ = some o' → OutcomeTyFor mode c.prog A Φ (.list _) pa.length o' :=
      fun o' hm => FLogic.part_sound hL hOcc hn hg hmx hx hm
    have hoy : ∀ o', Mi ⟨Φ, y⟩ = some o' → OutcomeTyFor mode c.prog A Φ (.list _) pb.length o' :=
      fun o' hm => FLogic.part_sound hL hOcc hn hg hmy hy hm
    rcases FLogic.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hvs, hap⟩
    · trivial
    · obtain ⟨va, vb, t1, t2, rfl, hva, hvb, rfl⟩ := FLogic.appendOut_cases hap
      have hF := FLogic.Gets.values hG hvs
      cases hF with
      | cons h1 t =>
        cases t with
        | cons h2 t2' =>
          have h1' := hox _ h1
          have h2' := hoy _ h2
          obtain ⟨u1, hu1, hl1, hh1⟩ := h1'.asList
          obtain ⟨u2, hu2, hl2, hh2⟩ := h2'.asList
          rw [hva] at hu1
          rw [hvb] at hu2
          cases hu1
          cases hu2
          refine ValTy.list (by rw [List.length_append]; exact LengthMode.trans (LengthMode.add hl1 hl2) hlen) ?_
          intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · exact hh1 t ht
          · exact hh2 t ht
  | _ => exact hfam.elim

end Lemma.Ir
