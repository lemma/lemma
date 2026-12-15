module
public import Proofs.Reasons.ScopeLeaf
public import Proofs.Plan.OccParts

/-! `same_path`, `same_reason`, `present` and `add` of `engine/src/core/plan/scope_reasons.rs`: a reason is
reported once, unless the reports of the spot that were made before have it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

/-- The reasons of the scope that carry the path of an expression and are found by a walk. -/
def IsPathReason : Reason → Prop
  | .annotationShape _ => True
  | .unresolvedName _ => True
  | .unknownDefinition _ => True
  | .duplicateArgument _ => True
  | .argumentNotGiven _ => True
  | .applicationOpen _ => True
  | _ => False

/-- The reports `new` are of the kind scope at the spot, none is secondary, and their reasons are
exactly those that stand for a reason that `Q` holds of, each once. -/
def ScAre (sp : plan.reports.Spot) (new : List plan.reports.Report) (Q : Reason → Prop) : Prop :=
  (∀ c, Q c → IsPathReason c) ∧
  (∀ r ∈ new, r.spot = sp ∧ r.rejection = plan.reports.Rejection.Scope ∧ r.secondary = false ∧
    ∃ c, Q c ∧ ReasonRep r.reason c) ∧
  (∀ c, Q c → ∃ r ∈ new, ReasonRep r.reason c) ∧
  new.Pairwise (fun r r' => ∀ c, ReasonRep r.reason c → ¬ ReasonRep r'.reason c)

theorem ScAre.nil (sp : plan.reports.Spot) : ScAre sp [] (fun _ => False) :=
  ⟨fun _ h => h.elim, by simp, by simp, List.Pairwise.nil⟩

theorem forall₂_natRep_map {p : List Usize} {ns : List Nat} (h : List.Forall₂ NatRep p ns) :
    ns = p.map (fun u => u.val) := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr.1, ih]

theorem usize_val_inj_list {p q : List Usize} (h : p.map (fun u => u.val) = q.map (fun u => u.val)) :
    p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [UScalar.eq_of_val_eq h.1, ih h.2]

theorem same_path_loop_spec (p q : Slice Usize) (hl : p.val.length = q.val.length) (i0 : Usize)
    (hi : i0.val ≤ p.val.length) :
    plan.scope_reasons.same_path_loop p q i0 ⦃ r =>
      r = true ↔ ∀ j, i0.val ≤ j → j < p.val.length → p.val[j]? = q.val[j]? ⦄ := by
  unfold plan.scope_reasons.same_path_loop
  refine scopeA_all_loop (n := p.val.length)
    (body := fun i1 => plan.scope_reasons.same_path_loop.body p q i1)
    (P := fun j => p.val[j]? = q.val[j]?) ?_ ?_ i0 hi
  · intro j hj
    unfold plan.scope_reasons.same_path_loop.body
    have hj' : j < Slice.len p := (slice_len_lt p j).mpr hj
    simp only [hj', ↓reduceIte]
    have hjq : j.val < q.val.length := by omega
    obtain ⟨a, ha⟩ : ∃ a, p.val[j.val]? = some a := ⟨p.val[j.val], List.getElem?_eq_getElem hj⟩
    obtain ⟨b, hb⟩ : ∃ b, q.val[j.val]? = some b := ⟨q.val[j.val], List.getElem?_eq_getElem hjq⟩
    rw [slice_at j ha, slice_at j hb]
    simp only [bind_ok]
    by_cases hab : a = b
    · subst hab
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i4, hi4⟩
      refine ⟨hi4, by rw [ha, hb]⟩
    · have : (a != b) = true := by simpa using hab
      simp only [this, ↓reduceIte, spec_ok]
      refine ⟨trivial, fun h => hab ?_⟩
      rw [ha, hb] at h
      exact Option.some.inj h
  · intro j hj
    unfold plan.scope_reasons.same_path_loop.body
    have : ¬ j < Slice.len p := fun h => by have := (slice_len_lt p j).mp h; omega
    simp only [this, ↓reduceIte]

theorem same_path_spec (p q : Slice Usize) (ns ms : List Nat)
    (hp : List.Forall₂ NatRep p.val ns) (hq : List.Forall₂ NatRep q.val ms) :
    plan.scope_reasons.same_path p q ⦃ r => r = true ↔ ns = ms ⦄ := by
  have hns := forall₂_natRep_map hp
  have hms := forall₂_natRep_map hq
  have hiff : ns = ms ↔ p.val = q.val := by
    rw [hns, hms]
    constructor
    · exact usize_val_inj_list
    · intro h; rw [h]
  unfold plan.scope_reasons.same_path
  by_cases hlen : p.val.length = q.val.length
  · have : ¬ (Slice.len p != Slice.len q) = true := by
      have h1 : (Slice.len p).val = (Slice.len q).val := by
        show p.val.length = q.val.length
        exact hlen
      simp [UScalar.eq_of_val_eq h1]
    simp only [this]
    refine spec_mono (same_path_loop_spec p q hlen 0#usize (by simp)) ?_
    intro r hr
    rw [hr, hiff]
    constructor
    · intro h
      exact List.ext_getElem? (fun j => by
        by_cases hj : j < p.val.length
        · exact h j (by simp) hj
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])
    · intro h j _ _
      rw [h]
  · have : (Slice.len p != Slice.len q) = true := by
      rw [bne_iff_ne]
      intro h
      exact hlen (congrArg (fun u : Usize => u.val) h)
    simp only [this, ↓reduceIte, spec_ok]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h
      rw [hiff] at h
      exact absurd (congrArg List.length h) hlen


theorem same_reason_spec (a b : plan.reports.Reason) (x y : Reason) (ha : ReasonRep a x)
    (hb : ReasonRep b y) (hx : IsPathReason x) :
    plan.scope_reasons.same_reason a b ⦃ r => r = true ↔ x = y ⦄ := by
  cases x <;> simp only [IsPathReason] at hx <;>
    (cases a <;> simp only [ReasonRep] at ha) <;>
    (unfold plan.scope_reasons.same_reason; cases b) <;>
    first
    | (simp only [spec_ok]
       exact ⟨fun h => absurd h (by simp), fun h => by subst h; simp [ReasonRep] at hb⟩)
    | (cases y <;> simp only [ReasonRep] at hb
       exact spec_mono (same_path_spec _ _ _ _ (by simpa [IndexPathRep, alloc.vec.Vec.deref] using ha)
         (by simpa [IndexPathRep, alloc.vec.Vec.deref] using hb)) (fun r hr => by rw [hr]; simp))


/-- `scopeA_any_loop`, where the body is known to behave from the first index on. -/
theorem any_loop_from {n : Nat}
    (body : Usize → Result (ControlFlow Usize Bool)) {P : Nat → Prop} (i0 : Usize)
    (hbody : ∀ i : Usize, i0.val ≤ i.val → i.val < n → body i ⦃ r => match r with
      | done b => b = true ∧ P i.val
      | cont j => j.val = i.val + 1 ∧ ¬ P i.val ⦄)
    (hend : ∀ i : Usize, i.val = n → body i = ok (done false)) (hi : i0.val ≤ n) :
    loop body i0 ⦃ r => r = true ↔ ∃ j, i0.val ≤ j ∧ j < n ∧ P j ⦄ := by
  apply loop.spec_decr_nat (measure := fun (i : Usize) => n - i.val)
    (inv := fun i => i0.val ≤ i.val ∧ i.val ≤ n ∧ ∀ j, i0.val ≤ j → j < i.val → ¬ P j)
  · intro i ⟨h1, h2, h3⟩
    by_cases hlt : i.val < n
    · have hb := hbody i h1 hlt
      refine spec_mono hb ?_
      intro r hr
      cases r with
      | done b =>
        obtain ⟨rfl, hp⟩ := hr
        exact ⟨fun _ => ⟨i.val, h1, hlt, hp⟩, fun _ => rfl⟩
      | cont j =>
        obtain ⟨hj, hp⟩ := hr
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro k hk1 hk2
        rcases Nat.lt_or_ge k i.val with hl | hl
        · exact h3 k hk1 hl
        · have : k = i.val := by omega
          exact this ▸ hp
    · have he : i.val = n := by omega
      rw [hend i he]
      simp only [spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨j, hj1, hj2, hj3⟩
        exact absurd hj3 (h3 j hj1 (by omega))
  · exact ⟨le_rfl, hi, fun j h1 h2 => absurd h2 (by omega)⟩

theorem present_spec (out : Slice plan.reports.Report) (reason : plan.reports.Reason) (y : Reason)
    (hy : ReasonRep reason y) (start : Usize) (hstart : start.val ≤ out.val.length)
    (hall : ∀ j, start.val ≤ j → ∀ r, out.val[j]? = some r →
      ∃ x, IsPathReason x ∧ ReasonRep r.reason x) (hpy : IsPathReason y) :
    plan.scope_reasons.present out start reason ⦃ r =>
      r = true ↔ ∃ j, start.val ≤ j ∧ ∃ r', out.val[j]? = some r' ∧ ReasonRep r'.reason y ⦄ := by
  unfold plan.scope_reasons.present plan.scope_reasons.present_loop
  refine spec_mono (any_loop_from (n := out.val.length)
    (body := fun i1 => plan.scope_reasons.present_loop.body out reason i1)
    (P := fun j => ∃ r', out.val[j]? = some r' ∧ ReasonRep r'.reason y) start ?_ ?_ hstart) ?_
  · intro j hjs hj
    unfold plan.scope_reasons.present_loop.body
    have hj' : j < Slice.len out := (slice_len_lt out j).mpr hj
    simp only [hj', ↓reduceIte]
    obtain ⟨r, hr⟩ : ∃ r, out.val[j.val]? = some r := ⟨out.val[j.val], List.getElem?_eq_getElem hj⟩
    rw [slice_at j hr]
    simp only [bind_ok]
    obtain ⟨x, hxp, hrx⟩ := hall j.val hjs r hr
    step with same_reason_spec r.reason reason x y hrx hy hxp as ⟨b, hb⟩
    cases hbb : b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨i2, hi2⟩
      refine ⟨hi2, ?_⟩
      rintro ⟨r', hr', hrep⟩
      rw [hr] at hr'
      cases hr'
      exact absurd (hb.mpr (ReasonRep.unique hrx hrep)) (by simp [hbb])
    · simp only [↓reduceIte, spec_ok]
      have hxy : x = y := hb.mp (by rw [hbb])
      subst hxy
      exact ⟨trivial, r, hr, hrx⟩
  · intro j hj
    unfold plan.scope_reasons.present_loop.body
    have : ¬ j < Slice.len out := fun h => by have := (slice_len_lt out j).mp h; omega
    simp only [this, ↓reduceIte]
  · intro r hr
    rw [hr]
    constructor
    · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, h1, h3⟩
    · rintro ⟨j, h1, h3⟩
      exact ⟨j, h1, (List.getElem?_eq_some_iff.mp h3.choose_spec.1).1, h3⟩


theorem ScAre.congr {sp : plan.reports.Spot} {new : List plan.reports.Report} {Q Q' : Reason → Prop}
    (h : ScAre sp new Q) (hQ : ∀ c, Q c ↔ Q' c) : ScAre sp new Q' := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨fun c hc => h0 c ((hQ c).mpr hc), fun r hr => ?_, fun c hc => h2 c ((hQ c).mpr hc), h3⟩
  obtain ⟨a, b, c, d, hd, hrep⟩ := h1 r hr
  exact ⟨a, b, c, d, (hQ d).mp hd, hrep⟩

theorem add_spec (out : alloc.vec.Vec plan.reports.Report) (spot : plan.reports.Spot)
    (start : Usize) (holds : Bool) (reason : plan.reports.Reason) (y : Reason)
    (hy : ReasonRep reason y) (hpy : IsPathReason y) (out0 new0 : List plan.reports.Report)
    (hout : out.val = out0 ++ new0) (hs : start.val = out0.length) (Q0 : Reason → Prop)
    (hnew0 : ScAre spot new0 Q0)
    (hroom : holds = true → (¬ ∃ r ∈ new0, ReasonRep r.reason y) → out.val.length < Usize.max) :
    plan.scope_reasons.add out (spot, start) holds reason ⦃ out' =>
      ∃ new, out'.val = out0 ++ new ∧ new.length ≤ new0.length + 1 ∧
        ScAre spot new (fun c => Q0 c ∨ (holds = true ∧ c = y)) ⦄ := by
  unfold plan.scope_reasons.add
  by_cases hh : holds = true
  · simp only [hh, ↓reduceIte]
    have hle : start.val ≤ (alloc.vec.Vec.deref out).val.length := by
      rw [scopeA_deref_val, hout, hs]; simp
    have hall : ∀ j, start.val ≤ j → ∀ r, (alloc.vec.Vec.deref out).val[j]? = some r →
        ∃ x, IsPathReason x ∧ ReasonRep r.reason x := by
      intro j hj r hr
      rw [scopeA_deref_val, hout] at hr
      rw [List.getElem?_append_right (by omega)] at hr
      obtain ⟨-, -, -, c, hc, hrep⟩ := hnew0.2.1 r (List.mem_of_getElem? hr)
      exact ⟨c, hnew0.1 c hc, hrep⟩
    step with present_spec (alloc.vec.Vec.deref out) reason y hy start hle hall hpy as ⟨b, hb⟩
    have hb' : b = true ↔ ∃ r ∈ new0, ReasonRep r.reason y := by
      rw [hb]
      constructor
      · rintro ⟨j, hj, r', hr', hrep⟩
        rw [scopeA_deref_val, hout] at hr'
        rw [List.getElem?_append_right (by omega)] at hr'
        exact ⟨r', List.mem_of_getElem? hr', hrep⟩
      · rintro ⟨r', hr', hrep⟩
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr'
        refine ⟨out0.length + i, by omega, r', ?_, hrep⟩
        rw [scopeA_deref_val, hout]
        rw [List.getElem?_append_right (by omega)]
        simpa using hi
    cases hbb : b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ ∃ r ∈ new0, ReasonRep r.reason y := fun h => by simpa [hbb] using hb'.mpr h
      have hl := hroom hh hnot
      step with alloc.vec.Vec.push_spec out ({ spot := spot, rejection := plan.reports.Rejection.Scope, reason := reason, secondary := false } : plan.reports.Report) hl as ⟨out', hout'⟩
      refine ⟨new0 ++ [({ spot := spot, rejection := plan.reports.Rejection.Scope, reason := reason, secondary := false } : plan.reports.Report)], by rw [hout', hout]; simp, by simp, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases hc with hc | ⟨-, rfl⟩
        · exact hnew0.1 c hc
        · exact hpy
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨a, b, c, d, hd, hrep⟩ := hnew0.2.1 r hr
          exact ⟨a, b, c, d, Or.inl hd, hrep⟩
        · obtain rfl := List.mem_singleton.mp hr
          refine ⟨rfl, rfl, rfl, y, ?_, hy⟩
          exact Or.inr rfl
      · intro c hc
        rcases hc with hc | ⟨-, rfl⟩
        · obtain ⟨r, hr, hrep⟩ := hnew0.2.2.1 c hc
          exact ⟨r, List.mem_append.mpr (Or.inl hr), hrep⟩
        · exact ⟨_, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), hy⟩
      · rw [List.pairwise_append]
        refine ⟨hnew0.2.2.2, List.pairwise_singleton _ _, fun r hr r' hr' c hrc hrc' => ?_⟩
        obtain rfl := List.mem_singleton.mp hr'
        have := ReasonRep.unique hy hrc'
        subst this
        exact hnot ⟨r, hr, hrc⟩
    · simp only [↓reduceIte]
      simp only [spec_ok]
      have hex := hb'.mp (by rw [hbb])
      refine ⟨new0, hout, by omega, ?_⟩
      obtain ⟨r0, hr0, hrep0⟩ := hex
      refine ⟨?_, ?_, ?_, hnew0.2.2.2⟩
      · intro c hc
        rcases hc with hc | ⟨-, rfl⟩
        · exact hnew0.1 c hc
        · exact hpy
      · intro r hr
        obtain ⟨a, b, c, d, hd, hrep⟩ := hnew0.2.1 r hr
        exact ⟨a, b, c, d, Or.inl hd, hrep⟩
      · intro c hc
        rcases hc with hc | ⟨-, rfl⟩
        · exact hnew0.2.2.1 c hc
        · exact ⟨r0, hr0, hrep0⟩
  · have : holds = false := by simpa using hh
    subst this
    show (if false = true then _ else ok out) ⦃ _ ⦄
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact ⟨new0, hout, by omega, hnew0.congr (fun c => by simp)⟩

end Lemma.Link.SC
