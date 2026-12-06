module
public import Proofs.QuerySimBasic
public import Proofs.QueryDepthRel
public import Proofs.QueryDepthW

/-! The basic rules of a place, followed from a source world into a target world (P2 of the
simulation, RFC-violations §7): literals, `self`, members, binders, projections, applications,
sizes, `choose`, `and` and `or`.

- A rule that reads one place passes on what that place may be (`cov_pass`).
- A projection reads the member of an instance that its operand may be on its own
  (`AStep.member`), so that the operand's place and the member's place may be one place of the
  target.
- `choose`, `and` and `or` read places of their own frame, which are distinct in the target exactly
  when they are in the source. The target memo gives each such place the target outcome of the
  source outcome (`tgt`): a related one, or a `present` violation for a list or a range holding a
  list covered through `present`; `choose` then also takes the range that the chosen place holds
  holes for (`chooses_hole`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepBasic

/-! ## One read passed on -/

/-- An outcome of a place read by a target place, whose outcomes the target place passes on, is
covered there, and the target place may read it. -/
theorem cov_pass {w : World} {π ρ : Place} {o : Outcome}
    (hstep : ∀ o', MayOut w ρ o' → MayOut w π o') (hread : ∀ o', MayOut w ρ o' → MayRead' w π ρ)
    (hf : Place.Flows π ρ) (h : Covered w ρ o) : Covered w π o ∧ MayRead' w π ρ := by
  rcases h with ⟨o', ho', hr⟩ | ⟨hp, v, ts, rfl, hv, hel⟩ | ⟨hp, v, v', rfl, hm, hh⟩
  · exact ⟨Or.inl ⟨o', hstep o' ho', hr⟩, hread o' ho'⟩
  · obtain ⟨S, hS, hvio, hpres⟩ := MayBePresent.violation hp
    have hrd := hread _ hvio
    exact ⟨Covered.of_present_list ⟨_, hstep _ hvio, hpres⟩ hv
      (fun t ht => ElemCov.pass hrd hf (hel t ht)), hrd⟩
  · obtain ⟨S, hS, hvio, hpres⟩ := MayBePresent.violation hp
    have hrd := hread _ hvio
    exact ⟨Covered.of_hole ⟨_, hstep _ hvio, hpres⟩ (hstep _ hm) (hh.pass hrd hf), hrd⟩

/-- An outcome of a place read by a target place, whose outcomes the target place passes on and
whose elements it passes on by how it reads it, is covered there, and the target place may read
it. -/
theorem cov_lift {w : World} {π ρ : Place} {o : Outcome}
    (hstep : ∀ o', MayOut w ρ o' → MayOut w π o') (hread : ∀ o', MayOut w ρ o' → MayRead' w π ρ)
    (hf : MayRead' w π ρ → ∀ t, ElemFrom w ρ t → ElemFrom w π t) (h : Covered w ρ o) :
    Covered w π o ∧ MayRead' w π ρ := by
  rcases h with ⟨o', ho', hr⟩ | ⟨hp, v, ts, rfl, hv, hel⟩ | ⟨hp, v, v', rfl, hm, hh⟩
  · exact ⟨Or.inl ⟨o', hstep o' ho', hr⟩, hread o' ho'⟩
  · obtain ⟨S, hS, hvio, hpres⟩ := MayBePresent.violation hp
    have hrd := hread _ hvio
    exact ⟨Covered.of_present_list ⟨_, hstep _ hvio, hpres⟩ hv
      (fun t ht => ElemCov.lift (hf hrd) (hel t ht)), hrd⟩
  · obtain ⟨S, hS, hvio, hpres⟩ := MayBePresent.violation hp
    have hrd := hread _ hvio
    exact ⟨Covered.of_hole ⟨_, hstep _ hvio, hpres⟩ (hstep _ hm) (hh.lift (hf hrd)), hrd⟩

/-- The memo of one place. -/
noncomputable def memo1 (ρ : Place) (o : Outcome) : Memo := fun r => if r = ρ then some o else none

theorem memo1_self (ρ : Place) (o : Outcome) : memo1 ρ o ρ = some o := by simp [memo1]

theorem memo1_hr {w : World} {ρ : Place} {o : Outcome} (h : MayOut w ρ o) (rs : List Place) :
    ∀ r ∈ rs, ∀ x, memo1 ρ o r = some x → MayOut w r x := by
  intro r _ x hx
  by_cases hr : r = ρ
  · subst hr
    simp only [memo1, ite_true, Option.some.injEq] at hx
    subst hx
    exact h
  · simp [memo1, hr] at hx

/-- A target rule that reads one place and passes on its outcome, along which a value flows. -/
theorem single {w : World} {π ρ : Place} {rs : List Place} {o : Outcome}
    (hA : ∀ o', o'.DepthLE w.depthLimit → AStep w (memo1 ρ o') π rs o') (hρ : ρ ∈ rs)
    (hf : Place.Flows π ρ) (h : Covered w ρ o) :
    Covered w π o ∧ MayRead' w π ρ :=
  cov_pass (fun o' ho' => MayOut.step (hA o' (MayOut.depth ho')) (memo1_hr ho' _))
    (fun o' ho' => MayRead'.step (hA o' (MayOut.depth ho')) (memo1_hr ho' _) hρ) hf h

/-- A target rule that reads one place and passes on its outcome, and whose elements it passes on
by how it reads it. -/
theorem single_lift {w : World} {π ρ : Place} {rs : List Place} {o : Outcome}
    (hA : ∀ o', o'.DepthLE w.depthLimit → AStep w (memo1 ρ o') π rs o') (hρ : ρ ∈ rs)
    (hf : MayRead' w π ρ → ∀ t, ElemFrom w ρ t → ElemFrom w π t) (h : Covered w ρ o) :
    Covered w π o ∧ MayRead' w π ρ :=
  cov_lift (fun o' ho' => MayOut.step (hA o' (MayOut.depth ho')) (memo1_hr ho' _))
    (fun o' ho' => MayRead'.step (hA o' (MayOut.depth ho')) (memo1_hr ho' _) hρ) hf h

/-- A rule with no body has no list that may change. -/
theorem p3_noChange {w : World} {π : Place} (h : π.expr.bodyOp? = none) :
    ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩ := by
  intro l b hb
  rw [h] at hb
  cases hb

theorem Covered.exists_mayOut {w : World} {π : Place} {o : Outcome} (h : Covered w π o) :
    ∃ o', MayOut w π o' := by
  rcases h with ⟨o', ho', -⟩ | ⟨⟨o', ho', -⟩, -⟩ | ⟨⟨o', ho', -⟩, -⟩
  · exact ⟨o', ho'⟩
  · exact ⟨o', ho'⟩
  · exact ⟨o', ho'⟩

/-! ## Outcomes the target reads -/

/-- The target outcome of a covered source outcome: a related one, or else a `present` violation. -/
noncomputable def tgt (w : World) (π : Place) (o : Outcome) : Outcome :=
  if h : ∃ o', MayOut w π o' ∧ ORel w o o' then h.choose
  else if h' : ∃ o', MayOut w π o' ∧ o'.HasPresent then h'.choose else o

/-- What the target reads for a covered source outcome: a related outcome, or a `present` violation
when the outcome is a list whose elements are covered at the place, or a value that is neither
rigid nor an instance that the place holds holes for. -/
def TgtRel (w : World) (π : Place) (o o' : Outcome) : Prop :=
  ORel w o o' ∨
    (o'.HasPresent ∧ ∃ v ts, o = .val v ∧ v.asList? = some ts ∧ ∀ t ∈ ts, ElemCov w π t) ∨
    (o'.HasPresent ∧ ∃ v v', o = .val v ∧ MayOut w π (.val v') ∧ VHole w π v v' ∧
      ¬ v.Rigid ∧ ∀ j, v ≠ .inst j)

theorem tgt_spec {w : World} {π : Place} {o : Outcome} (h : Covered w π o) :
    MayOut w π (tgt w π o) ∧ TgtRel w π o (tgt w π o) := by
  unfold tgt
  by_cases h1 : ∃ o', MayOut w π o' ∧ ORel w o o'
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    exact ⟨h1.choose_spec.1, Or.inl h1.choose_spec.2⟩
  · rw [dite_eq_right_of_eq_false (eq_false h1)]
    rcases h with h | ⟨hp, hl⟩ | ⟨hp, v, v', rfl, hm, hh⟩
    · exact absurd h h1
    · have h2 : ∃ o', MayOut w π o' ∧ o'.HasPresent := hp
      rw [dite_eq_left_of_eq_true (eq_true h2)]
      exact ⟨h2.choose_spec.1, Or.inr (Or.inl ⟨h2.choose_spec.2, hl⟩)⟩
    · have h2 : ∃ o', MayOut w π o' ∧ o'.HasPresent := hp
      rw [dite_eq_left_of_eq_true (eq_true h2)]
      have hn : ¬ (v.Rigid ∨ ∃ j, v = .inst j) := fun hn => h1 ⟨_, hm, .val (hh.vrel hn)⟩
      exact ⟨h2.choose_spec.1, Or.inr (Or.inr ⟨h2.choose_spec.2, v, v', rfl, hm, hh,
        fun hr => hn (Or.inl hr), fun j hj => hn (Or.inr ⟨j, hj⟩)⟩)⟩

theorem hasPresent_noValue {o : Outcome} (h : o.HasPresent) : o.NoValue := by
  intro v hv
  subst hv
  obtain ⟨s, hs, -⟩ := h
  simp [Outcome.sources] at hs

theorem TgtRel.orel {w : World} {π : Place} {o o' : Outcome} (h : TgtRel w π o o')
    (hn : ∀ v, o = .val v → v.Rigid ∨ ∃ j, v = .inst j) : ORel w o o' := by
  rcases h with h | ⟨-, v, ts, rfl, hv, -⟩ | ⟨-, v, v', rfl, -, -, hr, hi⟩
  · exact h
  · rcases hn v rfl with hn | ⟨j, rfl⟩
    · rw [hn.asList_none] at hv; cases hv
    · simp [Value.asList?] at hv
  · rcases hn v rfl with hn | ⟨j, rfl⟩
    · exact absurd hn hr
    · exact absurd rfl (hi j)

/-- A target outcome is covered at a place that may have it and may read the place it was read
from. -/
theorem finish {w : World} {π ρ : Place} {o o' : Outcome} (hm : MayOut w π o')
    (hrd : MayRead' w π ρ) (hf : ∀ v, o = .val v → Place.Flows π ρ) (h : TgtRel w ρ o o')
    (hval : ∀ v v', o = .val v → ¬ v.Rigid → MayOut w ρ (.val v') → MayOut w π (.val v')) :
    Covered w π o := by
  rcases h with h | ⟨hp, v, ts, rfl, hv, hel⟩ | ⟨hp, v, v', rfl, hm', hh, hr, -⟩
  · exact Or.inl ⟨o', hm, h⟩
  · exact Covered.of_present_list ⟨o', hm, hp⟩ hv
      (fun t ht => ElemCov.pass hrd (hf v rfl) (hel t ht))
  · exact Covered.of_hole ⟨o', hm, hp⟩ (hval v v' rfl hr hm') (hh.pass hrd (hf v rfl))

theorem tgt_view {w : World} {π : Place} {v : Value} (h : Covered w π (.val v))
    (hv : view v ≠ none) : tgt w π (.val v) = .val v := by
  have hr := (tgt_spec h).2.orel (fun v' hv' => by cases hv'; exact Or.inl (.scalar hv))
  generalize tgt w π (.val v) = o' at hr
  cases hr with
  | val h' => rw [VRel.eq_of_view h' hv]

/-! ## Places of one frame -/

/-- A place of the target frame with the expression of a source place. -/
def rl (Ψ : Frame) (p : Place) : Place := ⟨Ψ, p.expr⟩

/-- The target memo of places of one frame: the target outcome of the source outcome of the place
with the same expression in the source frame. -/
noncomputable def fmemo (w : World) (Φ Ψ : Frame) (M : Memo) : Memo :=
  fun r => if r.frame = Ψ then (M ⟨Φ, r.expr⟩).map (tgt w r) else none

theorem fmemo_at (w : World) (Φ Ψ : Frame) (M : Memo) (x : Expr) :
    fmemo w Φ Ψ M ⟨Ψ, x⟩ = (M ⟨Φ, x⟩).map (tgt w ⟨Ψ, x⟩) := by
  simp [fmemo]

theorem fmemo_hr {w : World} {M : Memo} {Φ Ψ : Frame} {rs : List Place}
    (hrs : ∀ r ∈ rs, r.frame = Φ)
    (hcov : ∀ x o, M ⟨Φ, x⟩ = some o → (⟨Φ, x⟩ : Place) ∈ rs → Covered w ⟨Ψ, x⟩ o) :
    ∀ r ∈ rs.map (rl Ψ), ∀ o', fmemo w Φ Ψ M r = some o' → MayOut w r o' := by
  intro r hr o' hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨Φp, x⟩ := p
  have hΦp : Φp = Φ := hrs _ hp
  subst hΦp
  simp only [rl] at hm ⊢
  rw [fmemo_at, Option.map_eq_some_iff] at hm
  obtain ⟨o, ho, rfl⟩ := hm
  exact (tgt_spec (hcov x o ho hp)).1

/-! ## `choose` -/

theorem getLast_cons {α : Type} {a x : α} {l : List α} (h : l.getLast? = some x) :
    (a :: l).getLast? = some x := by
  cases l with
  | nil => simp at h
  | cons b l => rw [List.getLast?_cons_cons]; exact h

theorem chooses_frames {M : Memo} :
    ∀ {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr} {rs : List Place} {o : Outcome},
      Chooses M Φ bs d rs o → ∀ r ∈ rs, r.frame = Φ
  | _, _, _, _, _, .default _ => by intro r hr; simp at hr; subst hr; rfl
  | _, _, _, _, _, .isTrue _ _ => by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  | _, _, _, _, _, .isFalse _ hr => by
    intro r hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · exact chooses_frames hr r hm
  | _, _, _, _, _, .other _ _ => by intro r hr; simp at hr; subst hr; rfl

theorem chooses_sim {w : World} {M : Memo} {Φ Ψ : Frame} :
    ∀ {bs : List (Expr × Expr)} {d : Expr} {rs : List Place} {o : Outcome},
      Chooses M Φ bs d rs o →
      (∀ x o, M ⟨Φ, x⟩ = some o → (⟨Φ, x⟩ : Place) ∈ rs → Covered w ⟨Ψ, x⟩ o) →
      ∃ x, (⟨Φ, x⟩ : Place) ∈ rs ∧ M ⟨Φ, x⟩ = some o ∧
        Chooses (fmemo w Φ Ψ M) Ψ bs d (rs.map (rl Ψ)) (tgt w ⟨Ψ, x⟩ o) ∧
        rs.getLast? = some ⟨Φ, x⟩
  | _, d, _, o, .default h, hcov =>
    ⟨d, by simp, h, by
      simp only [List.map_cons, List.map_nil, rl]
      exact .default (by rw [fmemo_at, h]; rfl), rfl⟩
  | _, _, _, o, .isTrue (cond := cond) (body := body) hc hb, hcov => by
    refine ⟨body, by simp, hb, ?_, rfl⟩
    have hct := tgt_view (hcov cond _ hc (by simp)) (by simp [view])
    simp only [List.map_cons, List.map_nil, rl]
    exact .isTrue (by rw [fmemo_at, hc]; simp only [Option.map_some]; rw [hct])
      (by rw [fmemo_at, hb]; rfl)
  | _, _, _, o, .isFalse (cond := cond) hc hr, hcov => by
    have hct := tgt_view (hcov cond _ hc (by simp)) (by simp [view])
    obtain ⟨x, hx, hxo, hch, hl⟩ := chooses_sim hr
      (fun x o hm hmem => hcov x o hm (List.mem_cons_of_mem _ hmem))
    refine ⟨x, List.mem_cons_of_mem _ hx, hxo, ?_, getLast_cons hl⟩
    simp only [List.map_cons]
    exact .isFalse (by rw [fmemo_at, hc]; simp only [Option.map_some]; rw [hct])
      hch
  | _, _, _, o, .other (cond := cond) hc hn, hcov => by
    refine ⟨cond, by simp, hc, ?_, rfl⟩
    have hcv := hcov cond _ hc (by simp)
    have hr := (tgt_spec hcv).2.orel (fun v hv => absurd hv (hn v))
    simp only [List.map_cons, List.map_nil, rl]
    exact .other (by rw [fmemo_at, hc]; rfl) ((ORel.noValue hr).mp hn)

/-- The target memo of places of one frame that gives the place `ρ` the value `v'` for the source
value `v`, and every other place the target outcome of its source outcome. -/
noncomputable def gmemo (w : World) (Φ Ψ : Frame) (M : Memo) (ρ : Place) (v v' : Value) : Memo :=
  fun r => if r.frame = Ψ then
    (M ⟨Φ, r.expr⟩).map fun o => if r = ρ ∧ o = .val v then .val v' else tgt w r o else none

theorem gmemo_at (w : World) (Φ Ψ : Frame) (M : Memo) (ρ : Place) (v v' : Value) (x : Expr) :
    gmemo w Φ Ψ M ρ v v' ⟨Ψ, x⟩ = (M ⟨Φ, x⟩).map
      (fun o => if (⟨Ψ, x⟩ : Place) = ρ ∧ o = .val v then .val v' else tgt w ⟨Ψ, x⟩ o) := by
  simp [gmemo]

theorem gmemo_bool {w : World} {Φ Ψ : Frame} {M : Memo} {ρ : Place} {v v' : Value}
    (hv : ¬ v.Rigid) {x : Expr} {b : Bool} (hM : M ⟨Φ, x⟩ = some (.val (.bool b)))
    (hc : Covered w ⟨Ψ, x⟩ (.val (.bool b))) :
    gmemo w Φ Ψ M ρ v v' ⟨Ψ, x⟩ = some (.val (.bool b)) := by
  rw [gmemo_at, hM]
  have hne : ¬ ((⟨Ψ, x⟩ : Place) = ρ ∧ Outcome.val (.bool b) = .val v) := by
    rintro ⟨-, he⟩
    cases he
    exact hv (.scalar (by simp [view]))
  simp only [Option.map_some, hne, ↓reduceIte]
  rw [tgt_view hc (by simp [view])]

theorem gmemo_hr {w : World} {M : Memo} {Φ Ψ : Frame} {ρ : Place} {v v' : Value}
    (hm : MayOut w ρ (.val v')) {rs : List Place} (hrs : ∀ r ∈ rs, r.frame = Φ)
    (hcov : ∀ x o, M ⟨Φ, x⟩ = some o → (⟨Φ, x⟩ : Place) ∈ rs → Covered w ⟨Ψ, x⟩ o) :
    ∀ r ∈ rs.map (rl Ψ), ∀ o', gmemo w Φ Ψ M ρ v v' r = some o' → MayOut w r o' := by
  intro r hr o' hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨Φp, x⟩ := p
  have hΦp : Φp = Φ := hrs _ hp
  subst hΦp
  simp only [rl] at hg ⊢
  rw [gmemo_at, Option.map_eq_some_iff] at hg
  obtain ⟨o, ho, rfl⟩ := hg
  split_ifs with hs
  · rw [← hs.1] at hm
    exact hm
  · exact (tgt_spec (hcov x o ho hp)).1

/-- A `choose` whose source outcome is a value that is not rigid: the target memo that gives the
chosen place any value gives that value. -/
theorem chooses_hole {w : World} {M : Memo} {Φ Ψ : Frame} {v : Value} (hv : ¬ v.Rigid) :
    ∀ {bs : List (Expr × Expr)} {d : Expr} {rs : List Place},
      Chooses M Φ bs d rs (.val v) →
      (∀ x o, M ⟨Φ, x⟩ = some o → (⟨Φ, x⟩ : Place) ∈ rs → Covered w ⟨Ψ, x⟩ o) →
      ∃ x, (⟨Φ, x⟩ : Place) ∈ rs ∧ M ⟨Φ, x⟩ = some (.val v) ∧ (∀ v',
        Chooses (gmemo w Φ Ψ M ⟨Ψ, x⟩ v v') Ψ bs d (rs.map (rl Ψ)) (.val v')) ∧
        rs.getLast? = some ⟨Φ, x⟩
  | _, d, _, .default h, _ =>
    ⟨d, by simp, h, fun v' => by
      simp only [List.map_cons, List.map_nil, rl]
      exact .default (by rw [gmemo_at, h]; simp), rfl⟩
  | _, _, _, .isTrue (cond := cond) (body := body) hc hb, hcov => by
    refine ⟨body, by simp, hb, fun v' => ?_, rfl⟩
    simp only [List.map_cons, List.map_nil, rl]
    exact .isTrue (gmemo_bool hv hc (hcov cond _ hc (by simp))) (by rw [gmemo_at, hb]; simp)
  | _, _, _, .isFalse (cond := cond) hc hr, hcov => by
    obtain ⟨x, hx, hxo, hch, hl⟩ := chooses_hole hv hr
      (fun x o hm hmem => hcov x o hm (List.mem_cons_of_mem _ hmem))
    refine ⟨x, List.mem_cons_of_mem _ hx, hxo, fun v' => ?_, getLast_cons hl⟩
    simp only [List.map_cons]
    exact .isFalse (gmemo_bool hv hc (hcov cond _ hc (by simp))) (hch v')
  | _, _, _, .other _ hn, _ => absurd rfl (hn v)

/-- The place that a `choose` with a value reads last is its default or one of its ways, along
which its value flows (`Place.Flows`). -/
theorem p3_chooses_last {M : Memo} {Φ : Frame} {v : Value} :
    ∀ {bs : List (Expr × Expr)} {d : Expr} {rs : List Place},
      Chooses M Φ bs d rs (.val v) → ∀ x, rs.getLast? = some ⟨Φ, x⟩ →
        x = d ∨ x ∈ bs.map (·.2)
  | _, _, _, .default _, x, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq, Place.mk.injEq, true_and] at hl
    exact Or.inl hl.symm
  | _, _, _, .isTrue (body := body) _ _, x, hl => by
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq,
      Place.mk.injEq, true_and] at hl
    subst hl
    exact Or.inr (by simp)
  | _, _, _, .isFalse (rs := rs) _ hr, x, hl => by
    have hne : rs ≠ [] := by
      intro h
      subst h
      cases hr
    obtain ⟨y, rs', rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.getLast?_cons_cons] at hl
    rcases p3_chooses_last hr x hl with h | h
    · exact Or.inl h
    · exact Or.inr (by simp only [List.map_cons, List.mem_cons]; exact Or.inr h)
  | _, _, _, .other _ hn, _, _ => absurd rfl (hn v)

/-- A `choose` that reads its last place in the frame of the place passes on its value along it. -/
theorem p3_choose_flows {M : Memo} {Φ Ψ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty}
    {rs : List Place} {v : Value} {x : Expr} (h : Chooses M Φ bs.reverse d rs (.val v))
    (hl : rs.getLast? = some ⟨Φ, x⟩) : Place.Flows ⟨Ψ, .choose d bs ty⟩ ⟨Ψ, x⟩ := by
  refine ⟨rfl, ?_⟩
  rcases p3_chooses_last h x hl with h | h
  · exact Or.inl h
  · right
    simpa [List.map_reverse] using h

/-! ## `and` and `or` -/

/-- What `and` and `or` read in the target for a source outcome: a related one, or a `present`
violation for a value that is neither rigid nor an instance. -/
def JRel (w : World) (o o' : Outcome) : Prop :=
  ORel w o o' ∨ (o'.HasPresent ∧ ∃ v, o = .val v ∧ ¬ v.Rigid ∧ ∀ j, v ≠ .inst j)

theorem JRel.of_tgt {w : World} {π : Place} {o o' : Outcome} (h : TgtRel w π o o') :
    JRel w o o' := by
  rcases h with h | ⟨hp, v, ts, rfl, hv, -⟩ | ⟨hp, v, -, rfl, -, -, hr, hi⟩
  · exact Or.inl h
  · refine Or.inr ⟨hp, v, rfl, fun hr => ?_, fun j hj => ?_⟩
    · rw [hr.asList_none] at hv; cases hv
    · subst hj; simp [Value.asList?] at hv
  · exact Or.inr ⟨hp, v, rfl, hr, hi⟩

theorem JRel.isBool {w : World} {o o' : Outcome} (h : JRel w o o') (b : Bool) :
    o.IsBool b = o'.IsBool b := by
  rcases h with h | ⟨hp, v, rfl, hv, -⟩
  · exact ORel.isBool h b
  · obtain ⟨s, hs, -⟩ := hp
    cases o' with
    | val v' => simp [Outcome.sources] at hs
    | violation S hS =>
      cases v with
      | bool b' => exact absurd (.scalar (by simp [view])) hv
      | _ => simp [Outcome.IsBool]

theorem getJunction_sub {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : ∀ r ∈ rs, r ∈ ps := by
  induction h with
  | nil => intro r hr; simp at hr
  | hit => intro r hr; simp at hr; subst hr; simp
  | next _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · exact List.mem_cons_of_mem _ (ih r hr)

theorem getJunction_sim {w : World} {M : Memo} {Φ Ψ : Frame} {b : Bool} {ps rs : List Place}
    {os : List Outcome} (h : GetJunction M b ps rs os) (hps : ∀ p ∈ ps, p.frame = Φ)
    (hcov : ∀ x o, M ⟨Φ, x⟩ = some o → (⟨Φ, x⟩ : Place) ∈ rs → Covered w ⟨Ψ, x⟩ o) :
    ∃ os', GetJunction (fmemo w Φ Ψ M) b (ps.map (rl Ψ)) (rs.map (rl Ψ)) os' ∧
      List.Forall₂ (JRel w) os os' := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | @hit π ps o hM hd =>
    obtain ⟨Φπ, x⟩ := π
    have hΦπ : Φπ = Φ := hps _ List.mem_cons_self
    subst hΦπ
    have hc := hcov x o hM List.mem_cons_self
    have hj := JRel.of_tgt (tgt_spec hc).2
    refine ⟨[tgt w ⟨Ψ, x⟩ o], ?_, .cons hj .nil⟩
    simp only [List.map_cons, List.map_nil, rl]
    exact .hit (by rw [fmemo_at, hM]; rfl) (by rw [← hj.isBool]; exact hd)
  | @next π ps rs o os hM hd _ ih =>
    obtain ⟨Φπ, x⟩ := π
    have hΦπ : Φπ = Φ := hps _ List.mem_cons_self
    subst hΦπ
    have hc := hcov x o hM List.mem_cons_self
    have hj := JRel.of_tgt (tgt_spec hc).2
    obtain ⟨os', hg, hf⟩ := ih (fun p hp => hps p (List.mem_cons_of_mem _ hp))
      (fun y o' hm hmem => hcov y o' hm (List.mem_cons_of_mem _ hmem))
    refine ⟨tgt w ⟨Ψ, x⟩ o :: os', ?_, .cons hj hf⟩
    simp only [List.map_cons]
    exact .next (by simp only [rl]; rw [fmemo_at, hM]; rfl) (by rw [← hj.isBool]; exact hd) hg

theorem forall₂_any {α β : Type} {R : α → β → Prop} {f : α → Bool} {g : β → Bool}
    (hfg : ∀ a b, R a b → f a = g b) {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    l.any f = l'.any g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [List.any_cons, hfg _ _ hab, ih]

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {b : β} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem combined_isSome' {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true) :
    ∃ o, Outcome.combined os = some o := by
  have hne : os.flatMap Outcome.sources ≠ [] := by
    simp only [List.all_eq_true, not_forall] at h
    obtain ⟨o, ho, hv⟩ := h
    cases o with
    | val v => simp [Outcome.IsVal] at hv
    | violation S hS =>
      intro hnil
      have := List.flatMap_eq_nil_iff.mp hnil _ ho
      simp [Outcome.sources] at this
      exact hS this
  unfold Outcome.combined violationOf
  have h1 : Sources.dedup (os.flatMap Outcome.sources) ≠ [] := by
    intro hd
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have := (Sources.mem_dedup (ss := os.flatMap Outcome.sources) (x := x)).mpr hx
    rw [hd] at this
    simp at this
  rw [dite_eq_right_of_eq_false (eq_false h1)]
  exact ⟨_, rfl⟩

theorem combined_hasPresent {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o) :
    o.HasPresent ↔ ∃ x ∈ os, x.HasPresent := by
  constructor
  · rintro ⟨s, hs, hp⟩
    obtain ⟨x, hx, hsx⟩ := (combined_src h).mp hs
    exact ⟨x, hx, s, hsx, hp⟩
  · rintro ⟨x, hx, s, hsx, hp⟩
    exact ⟨s, (combined_src h).mpr ⟨x, hx, hsx⟩, hp⟩

theorem jrel_isVal {w : World} {o o' : Outcome} (h : JRel w o o') (hv : o.IsVal = false) :
    o'.IsVal = false ∧ (o.HasPresent → o'.HasPresent) := by
  rcases h with h | ⟨-, v, rfl, -⟩
  · cases h with
    | val _ => simp [Outcome.IsVal] at hv
    | violation hp => exact ⟨rfl, hp⟩
  · simp [Outcome.IsVal] at hv

theorem junction_sim {w : World} {b : Bool} {os os' : List Outcome}
    (hr : List.Forall₂ (JRel w) os os') {o : Outcome} (ho : junction b os = some o) :
    ∃ o', junction b os' = some o' ∧
      (ORel w o o' ∨ (o'.HasPresent ∧ ∀ v, o = .val v → v.Rigid)) := by
  have hany : os.any (Outcome.IsBool b) = os'.any (Outcome.IsBool b) :=
    forall₂_any (f := Outcome.IsBool b) (g := Outcome.IsBool b) (fun a a' h => JRel.isBool h b) hr
  unfold junction at ho ⊢
  rw [← hany]
  by_cases ha : os.any (Outcome.IsBool b) = true
  · simp only [ha, ↓reduceIte] at ho ⊢
    cases ho
    exact ⟨_, rfl, Or.inl (ORel.refl _ _)⟩
  · simp only [ha, ↓reduceIte, Bool.false_eq_true] at ho ⊢
    by_cases hv : os.all Outcome.IsVal = true
    · simp only [hv, ↓reduceIte] at ho
      cases ho
      by_cases hv' : os'.all Outcome.IsVal = true
      · simp only [hv', ↓reduceIte]
        exact ⟨_, rfl, Or.inl (ORel.refl _ _)⟩
      · simp only [hv', ↓reduceIte, Bool.false_eq_true]
        obtain ⟨o', ho'⟩ := combined_isSome' hv'
        refine ⟨o', ho', Or.inr ⟨?_, fun v hv => by cases hv; exact .scalar (by simp [view])⟩⟩
        simp only [List.all_eq_true, not_forall] at hv'
        obtain ⟨x', hx', hxv⟩ := hv'
        obtain ⟨x, hx, hj⟩ := forall₂_mem_right hr hx'
        rcases hj with hj | ⟨hp, -⟩
        · have hxval : x.IsVal = true := List.all_eq_true.mp hv x hx
          cases hj with
          | val _ => simp [Outcome.IsVal] at hxv
          | violation _ => simp [Outcome.IsVal] at hxval
        · exact (combined_hasPresent ho').mpr ⟨x', hx', hp⟩
    · simp only [hv, ↓reduceIte, Bool.false_eq_true] at ho
      have hv' : ¬ os'.all Outcome.IsVal = true := by
        intro hall
        simp only [List.all_eq_true, not_forall] at hv
        obtain ⟨x, hx, hxv⟩ := hv
        obtain ⟨x', hx', hj⟩ := forall₂_mem_left hr hx
        have := (jrel_isVal hj (by simpa using hxv)).1
        rw [List.all_eq_true.mp hall x' hx'] at this
        cases this
      simp only [hv', ↓reduceIte, Bool.false_eq_true]
      obtain ⟨o', ho'⟩ := combined_isSome' hv'
      refine ⟨o', ho', Or.inl ?_⟩
      obtain ⟨S, hS, rfl⟩ := combined_violation ho
      obtain ⟨S', hS', rfl⟩ := combined_violation ho'
      refine .violation fun hp => ?_
      obtain ⟨x, hx, hxp⟩ := (combined_hasPresent ho).mp hp
      obtain ⟨x', hx', hj⟩ := forall₂_mem_left hr hx
      have hxv : x.IsVal = false := by
        cases x with
        | val v => obtain ⟨s, hs, -⟩ := hxp; simp [Outcome.sources] at hs
        | violation _ _ => rfl
      exact (combined_hasPresent ho').mpr ⟨x', hx', (jrel_isVal hj hxv).2 hxp⟩

/-- `and` and `or` give a boolean or a violation, which nest no deeper than any limit. -/
theorem p3_junction_depth {n : Nat} {b : Bool} {os : List Outcome} {o : Outcome}
    (h : junction b os = some o) : o.DepthLE n := by
  unfold junction at h
  split_ifs at h
  · cases h
    exact QueryDepthW.rigid_outcome (fun v hv => by cases hv; exact .scalar (by simp [view]))
  · cases h
    exact QueryDepthW.rigid_outcome (fun v hv => by cases hv; exact .scalar (by simp [view]))
  · obtain ⟨S, hS, rfl⟩ := combined_violation h
    trivial

/-! ## Sizes -/

theorem raise_not_present {c : Ctx} {Φ : Frame} {r : Requirement} (hr : r ≠ .present) :
    ¬ (c.raise Φ r).HasPresent := by
  rintro ⟨s, hs, hp⟩
  simp only [Ctx.raise, Outcome.sources, List.mem_singleton] at hs
  subst hs
  exact hr hp

theorem sizeOut_sim {w : World} {c c' : Ctx} {Φ Ψ : Frame} {m u : Nat} {oe oe' o : Outcome}
    (h : sizeOut c Φ m u oe = some o) (hr : ORel w oe oe') :
    ∃ o', sizeOut c' Ψ m u oe' = some o' ∧ ORel w o o' := by
  cases hr with
  | @val v v' hv =>
    simp only [sizeOut] at h ⊢
    cases hq : numOf v with
    | none => rw [hq] at h; cases h
    | some q =>
      have hview : view v ≠ none := by
        cases v <;> simp_all [numOf, view]
        rename_i q' m'
        cases m' <;> simp
      rw [VRel.eq_of_view hv hview]
      simp only [hq] at h ⊢
      by_cases hq0 : q ≤ 0
      · simp only [hq0, ↓reduceIte, Option.some.injEq] at h ⊢
        subst h
        exact ⟨_, rfl, .violation fun hp => absurd hp (raise_not_present (by simp))⟩
      · simp only [hq0, ↓reduceIte, Option.some.injEq] at h ⊢
        subst h
        exact ⟨_, rfl, ORel.refl _ _⟩
  | violation hp =>
    simp only [sizeOut, Option.some.injEq] at h ⊢
    subst h
    exact ⟨_, rfl, .violation hp⟩

/-- `and` and `or` in the target: the same reads in the related frame, and an outcome that is
related, or that has a `present` source while the source outcome is a boolean. -/
theorem junction_case {w₂ : World} {M : Memo} {Φ Ψ : Frame} {b : Bool} {x : Expr}
    {es : List Expr} {rs : List Place} {os : List Outcome} {o : Outcome}
    (hcovΦ : ∀ x o', (⟨Φ, x⟩ : Place) ∈ rs → M ⟨Φ, x⟩ = some o' → Covered w₂ ⟨Ψ, x⟩ o')
    (hgj : GetJunction M b (es.map fun e => ⟨Φ, e⟩) rs os) (hj : junction b os = some o)
    (hA : ∀ {rs' os' o'}, GetJunction (fmemo w₂ Φ Ψ M) b (es.map fun e => ⟨Ψ, e⟩) rs' os' →
      junction b os' = some o' → AStep w₂ (fmemo w₂ Φ Ψ M) ⟨Ψ, x⟩ rs' o')
    (hΦ : FRel w₂ Φ Ψ) : StepCov w₂ ⟨Ψ, x⟩ rs o := by
  have hps : ∀ p ∈ es.map (fun e => (⟨Φ, e⟩ : Place)), p.frame = Φ := by
    intro p hp
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hp
    rfl
  have hsub := getJunction_sub hgj
  have hfr : ∀ r ∈ rs, r.frame = Φ := fun r hr => hps r (hsub r hr)
  obtain ⟨os', hgj', hf⟩ := getJunction_sim (Ψ := Ψ) (w := w₂) hgj hps
    (fun x o' hM hm => hcovΦ x o' hm hM)
  have hmap : (es.map fun e => (⟨Φ, e⟩ : Place)).map (rl Ψ) = es.map fun e => ⟨Ψ, e⟩ := by
    simp [rl, Function.comp_def]
  rw [hmap] at hgj'
  obtain ⟨o', hj', hor⟩ := junction_sim hf hj
  have hA' := hA hgj' hj'
  have hhr := fmemo_hr (w := w₂) hfr (fun x o' hM hm => hcovΦ x o' hm hM)
  have hm := MayOut.step hA' hhr
  refine ⟨?_, fun r hr => ⟨rl Ψ r, ⟨rfl, by rw [hfr r hr]; exact hΦ⟩,
    MayRead'.step hA' hhr (List.mem_map_of_mem hr)⟩⟩
  rcases hor with hor | ⟨hp, hv⟩
  · exact Or.inl ⟨o', hm, hor⟩
  · exact Covered.free ⟨o', hm, hp⟩ hv

end QuerySimStepBasic

open QuerySimStepBasic

/-- One basic rule of a place, followed in the target. The source outcome nests within the source
limit (`AStep.step`). A projection passes on the elements of the member it reads
(`ElemFrom.member`). -/
theorem step_sim_basic {w₁ w₂ : World} {M : Memo} {π₁ π₂ : Place} {rs : List Place}
    {o : Outcome} (hW : SimWorlds w₁ w₂) (h : Step w₁.ctx M π₁ rs o)
    (he : ¬ π₁.IsElement) (hg : π₁.expr.simGroup = .basic) (hag : LocalAgree w₁ w₂ π₁)
    (ih : ReadsCov w₁ w₂ M rs) (hπ : PRel w₂ π₁ π₂) (hd : o.DepthLE w₁.depthLimit) :
    StepCov w₂ π₂ rs o := by
  obtain ⟨Φ, e₁⟩ := π₁
  obtain ⟨Ψ, e₂⟩ := π₂
  obtain ⟨he₂, hΦ⟩ := hπ
  simp only at he₂ hΦ
  subst he₂
  have hnc : ∀ (x : Expr), x.bodyOp? = none →
      ∀ l b, (⟨Ψ, x⟩ : Place).expr.bodyOp? = some (l, b) →
        ¬ w₂.Changes ⟨(⟨Ψ, x⟩ : Place).frame, l⟩ :=
    fun x hx => p3_noChange (π := ⟨Ψ, x⟩) hx
  have hdo : ∀ {o' : Outcome}, ORel w₂ o o' → o'.DepthLE w₂.depthLimit :=
    fun hr => hW.depth_out hr hd
  have hI := FRel.instance hΦ
  have hid : Ψ.instance.definition = Φ.instance.definition := IRel.definition hI
  have hcovΦ : ∀ x o', (⟨Φ, x⟩ : Place) ∈ rs → M ⟨Φ, x⟩ = some o' → Covered w₂ ⟨Ψ, x⟩ o' :=
    fun x o' hm hM => (ih _ hm o' hM).2 _ ⟨rfl, hΦ⟩
  cases h with
  | boolean =>
    exact ⟨Covered.of_mayOut (MayOut.step (M := fun _ => none)
      (AStep.step Step.boolean (by rintro ⟨k, hk, -⟩; cases hk) (hnc _ rfl)
        (hdo (ORel.refl _ _))) (by simp)), by simp⟩
  | number =>
    exact ⟨Covered.of_mayOut (MayOut.step (M := fun _ => none)
      (AStep.step Step.number (by rintro ⟨k, hk, -⟩; cases hk) (hnc _ rfl)
        (hdo (ORel.refl _ _))) (by simp)), by simp⟩
  | text =>
    exact ⟨Covered.of_mayOut (MayOut.step (M := fun _ => none)
      (AStep.step Step.text (by rintro ⟨k, hk, -⟩; cases hk) (hnc _ rfl)
        (hdo (ORel.refl _ _))) (by simp)), by simp⟩
  | self =>
    exact ⟨Or.inl ⟨_, MayOut.step (M := fun _ => none)
      (AStep.step Step.self (by rintro ⟨k, hk, -⟩; cases hk) (hnc _ rfl)
        (hdo (.val (.inst hI)))) (by simp), .val (.inst hI)⟩,
      by simp⟩
  | @apply _ f n args =>
    suffices hIa : IRel w₂
        (.mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
          (args.map fun a => (a.1, Thunk.pending a.2 Φ)))
        (.mk f (Ψ.instance.path ++ [.application n] ++ Ψ.positions.map .position)
          (args.map fun a => (a.1, Thunk.pending a.2 Ψ))) by
      exact ⟨Or.inl ⟨_, MayOut.step (M := fun _ => none)
        (AStep.step Step.apply (by rintro ⟨k, hk, -⟩; cases hk) (hnc _ rfl)
          (hdo (.val (.inst hIa)))) (by simp), .val (.inst hIa)⟩, by simp⟩
    refine IRel.mk (FRel.applyPath hΦ n) (by simp) ?_ ?_
    · intro k a a' h1 h2
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h1 h2
      obtain ⟨x, hx, rfl⟩ := h1
      obtain ⟨x', hx', rfl⟩ := h2
      rw [hx] at hx'
      cases hx'
      rfl
    · intro k a a' h1 h2
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h1 h2
      obtain ⟨x, hx, rfl⟩ := h1
      obtain ⟨x', hx', rfl⟩ := h2
      rw [hx] at hx'
      cases hx'
      exact .pending hΦ
  | @«name» _ l D m o hD hm hM =>
    have hD₂ : w₂.ctx.prog.definitions[Ψ.instance.definition]? = some D := by
      rw [hid, ← hW.prog]; exact hD
    have hpr : PRel w₂ ⟨Φ.instance.frame l, m.expr⟩ ⟨Ψ.instance.frame l, m.expr⟩ :=
      ⟨rfl, FRel.ofInstance hI (some l)⟩
    have hc := (ih _ (by simp) o hM).2 _ hpr
    obtain ⟨hcov, hrd⟩ := single (π := ⟨Ψ, .name l⟩)
      (fun o' hd' => AStep.step (Step.name hD₂ hm (memo1_self _ o'))
        (by rintro ⟨k, hk, -⟩; cases hk) (hnc _ rfl) hd') (by simp) trivial hc
    refine ⟨hcov, fun r hr => ?_⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨_, hpr, hrd⟩
  | @binder _ k t rt o ht hF =>
    have hbm : ∃ j op, Φ.bound[k]? = some ((t, j), op) := by
      simp only [Frame.binders, List.getElem?_map, Option.map_eq_some_iff] at ht
      obtain ⟨⟨⟨t', j⟩, op⟩, hb, rfl⟩ := ht
      exact ⟨j, op, hb⟩
    obtain ⟨j, op, hb⟩ := hbm
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact he ⟨k, rfl, by simp [Frame.positions, List.getElem?_map, hb]⟩
    obtain ⟨t', j', hb', hcase⟩ := FRel.bound hΦ k hb
    rcases hcase with ⟨rfl, htr⟩ | ⟨-, rfl, l, b, Ψk, -, rfl, -, hec⟩
    · -- The binder keeps its thunk and position.
      have hnel : ¬ (⟨Ψ, .binder k⟩ : Place).IsElement := by
        rintro ⟨k', hk', hp⟩
        cases hk'
        simp only [Frame.positions, List.getElem?_map, hb', Option.map_some,
          Option.some.injEq] at hp
        exact hj0 hp
      have ht' : Ψ.binders[k]? = some t' := by simp [Frame.binders, List.getElem?_map, hb']
      cases hF with
      | @ready v =>
        obtain ⟨v', rfl, hvv⟩ : ∃ v', t' = .ready v' ∧ VRel w₂ v v' := by
          cases htr with
          | same => exact ⟨_, rfl, .same⟩
          | ready h => exact ⟨_, rfl, h⟩
        exact ⟨Or.inl ⟨_, MayOut.step (M := fun _ => none)
          (AStep.step (Step.binder ht' Forces.ready) hnel (hnc _ rfl) (hdo (.val hvv)))
          (by simp), .val hvv⟩, by simp⟩
      | @pending e Φ' o hM =>
        obtain ⟨Φ'', rfl, hΦ'⟩ : ∃ Φ'', t' = .pending e Φ'' ∧ FRel w₂ Φ' Φ'' := by
          cases htr with
          | same => exact ⟨_, rfl, .same⟩
          | pending h => exact ⟨_, rfl, h⟩
        have hc := (ih ⟨Φ', e⟩ (by simp) o hM).2 ⟨Φ'', e⟩ ⟨rfl, hΦ'⟩
        obtain ⟨hcov, hrd⟩ := single (π := ⟨Ψ, .binder k⟩)
          (fun o' hd' => AStep.step (Step.binder ht' (Forces.pending (memo1_self _ o'))) hnel
            (hnc _ rfl) hd')
          (by simp) trivial hc
        refine ⟨hcov, fun r hr => ?_⟩
        simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨⟨Φ'', e⟩, ⟨rfl, hΦ'⟩, hrd⟩
    · -- The binder is the unknown element of a list that may have a `present` source.
      have hel : (⟨Ψ, .binder k⟩ : Place).IsElement :=
        ⟨k, rfl, by simp [Frame.positions, List.getElem?_map, hb']⟩
      cases hec with
      | @pending _ e Φ' Ψ'' hEF hF' =>
        cases hF with
        | pending hM =>
          have hc := (ih ⟨Φ', e⟩ (by simp) o hM).2 ⟨Ψ'', e⟩ ⟨rfl, hF'⟩
          obtain ⟨hcov, hrd⟩ := cov_pass (π := ⟨Ψ, .binder k⟩)
            (fun o' ho' => MayOut.element hb' hEF (.pending ho'))
            (fun _ _ => MayRead'.element hb' hEF) trivial hc
          refine ⟨hcov, fun r hr => ?_⟩
          simp only [List.mem_singleton] at hr
          subst hr
          exact ⟨⟨Ψ'', e⟩, ⟨rfl, hF'⟩, hrd⟩
      | scalar hv =>
        cases hF with
        | ready =>
          exact ⟨Covered.of_mayOut (MayOut.unknown hel (fun v' hv' => by cases hv'; exact hv)),
            by simp⟩
      | ready hEF hFo hor =>
        cases hF with
        | ready => exact ⟨Or.inl ⟨_, MayOut.element hb' hEF hFo, hor⟩, by simp⟩
  | @project _ e l ds ty j D m o hje hD hm hM =>
    have hj := (ih ⟨Φ, e⟩ (by simp) _ hje).2 ⟨Ψ, e⟩ ⟨rfl, hΦ⟩
    obtain ⟨j', hj', hIj⟩ := Covered.inst hj
    have hD₂ : w₂.ctx.prog.definitions[j'.definition]? = some D := by
      rw [IRel.definition hIj, ← hW.prog]; exact hD
    have hpr : PRel w₂ ⟨j.frame l, m.expr⟩ ⟨j'.frame l, m.expr⟩ :=
      ⟨rfl, FRel.ofInstance hIj (some l)⟩
    have hc := (ih _ (by simp) o hM).2 _ hpr
    have hA : ∀ o', AStep w₂ (memo1 ⟨j'.frame l, m.expr⟩ o') ⟨Ψ, .project e l ds ty⟩
        [⟨Ψ, e⟩, ⟨j'.frame l, m.expr⟩] o' :=
      fun o' => AStep.member hj' hD₂ hm (memo1_self _ o')
    obtain ⟨hcov, hrd⟩ := cov_lift (fun o' ho' => MayOut.step (hA o') (memo1_hr ho' _))
      (fun o' ho' => MayRead'.step (hA o') (memo1_hr ho' _) (by simp))
      (fun hrd t ht => ElemFrom.member hj' hD₂ hm hrd ht) hc
    obtain ⟨o₀, ho₀⟩ := Covered.exists_mayOut hc
    have hrd₀ : MayRead' w₂ ⟨Ψ, .project e l ds ty⟩ ⟨Ψ, e⟩ :=
      MayRead'.step (hA o₀) (memo1_hr ho₀ _) (by simp)
    refine ⟨hcov, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨Ψ, e⟩, ⟨rfl, hΦ⟩, hrd₀⟩
    · exact ⟨_, hpr, hrd⟩
  | @projectNone _ e l ds ty o hM hn =>
    have hc := (ih ⟨Φ, e⟩ (by simp) o hM).2 ⟨Ψ, e⟩ ⟨rfl, hΦ⟩
    obtain ⟨o', ho', hor⟩ := hc.exact (fun v hv => absurd hv (hn v))
    have hn' := (ORel.noValue hor).mp hn
    have hA : AStep w₂ (memo1 ⟨Ψ, e⟩ o') ⟨Ψ, .project e l ds ty⟩ [⟨Ψ, e⟩] o' :=
      AStep.step (Step.projectNone (memo1_self _ o') hn') (by rintro ⟨k, hk, -⟩; cases hk)
        (hnc _ rfl) (hdo hor)
    refine ⟨Or.inl ⟨o', MayOut.step hA (memo1_hr ho' _), hor⟩, fun r hr => ?_⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨⟨Ψ, e⟩, ⟨rfl, hΦ⟩, MayRead'.step hA (memo1_hr ho' _) (by simp)⟩
  | @sizeOf _ m u D e oe o hΦs hD he' hM ho =>
    have hΨs := FRel.sizeFrame hΦ hΦs
    have hD₂ : w₂.ctx.prog.definitions[Ψ.instance.definition]? = some D := by
      rw [hid, ← hW.prog]; exact hD
    have hc := (ih ⟨Φ, e⟩ (by simp) oe hM).2 ⟨Ψ, e⟩ ⟨rfl, hΦ⟩
    have hnl : ∀ v, oe = .val v → v.Rigid ∨ ∃ j, v = .inst j := by
      intro v hv
      subst hv
      simp only [sizeOut] at ho
      left
      cases v with
      | num q => exact .scalar (by simp [view])
      | amt q m => cases m <;> exact .scalar (by simp [view])
      | _ => simp [numOf] at ho
    obtain ⟨oe', hoe', hor⟩ := hc.exact hnl
    obtain ⟨o', ho', hoo⟩ := sizeOut_sim (c' := w₂.ctx) (Ψ := Ψ) ho hor
    have hA : AStep w₂ (memo1 ⟨Ψ, e⟩ oe') ⟨Ψ, .sizeOf m u⟩ [⟨Ψ, e⟩] o' :=
      AStep.step (Step.sizeOf hΨs hD₂ he' (memo1_self _ oe') ho')
        (by rintro ⟨k, hk, -⟩; cases hk) (hnc _ rfl) (hdo hoo)
    refine ⟨Or.inl ⟨o', MayOut.step hA (memo1_hr hoe' _), hoo⟩, fun r hr => ?_⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨⟨Ψ, e⟩, ⟨rfl, hΦ⟩, MayRead'.step hA (memo1_hr hoe' _) (by simp)⟩
  | @and _ es rs os o hgj hj =>
    exact junction_case hcovΦ hgj hj
      (fun hg' hj' => AStep.step (Step.and hg' hj') (by rintro ⟨k, hk, -⟩; cases hk)
        (hnc _ rfl) (p3_junction_depth hj')) hΦ
  | @or _ es rs os o hgj hj =>
    exact junction_case hcovΦ hgj hj
      (fun hg' hj' => AStep.step (Step.or hg' hj') (by rintro ⟨k, hk, -⟩; cases hk)
        (hnc _ rfl) (p3_junction_depth hj')) hΦ
  | @choose _ d bs ty rs o hch =>
    have hfr := chooses_frames hch
    obtain ⟨x, hx, hxo, hch', hlast⟩ := chooses_sim (w := w₂) (Ψ := Ψ) hch
      (fun x o' hM hm => hcovΦ x o' hm hM)
    have hc := hcovΦ x o hx hxo
    have hA : AStep w₂ (fmemo w₂ Φ Ψ M) ⟨Ψ, .choose d bs ty⟩ (rs.map (rl Ψ)) (tgt w₂ ⟨Ψ, x⟩ o) :=
      AStep.step (Step.choose hch') (by rintro ⟨k, hk, -⟩; cases hk) (hnc _ rfl)
        (MayOut.depth (tgt_spec hc).1)
    have hhr := fmemo_hr (w := w₂) hfr (fun x o' hM hm => hcovΦ x o' hm hM)
    have hrd : ∀ r ∈ rs, ∃ r', PRel w₂ r r' ∧ MayRead' w₂ ⟨Ψ, .choose d bs ty⟩ r' := by
      intro r hr
      refine ⟨rl Ψ r, ⟨rfl, by rw [hfr r hr]; exact hΦ⟩, MayRead'.step hA hhr ?_⟩
      exact List.mem_map_of_mem hr
    have hrdx : MayRead' w₂ ⟨Ψ, .choose d bs ty⟩ ⟨Ψ, x⟩ :=
      MayRead'.step hA hhr (List.mem_map_of_mem (f := rl Ψ) hx)
    refine ⟨finish (MayOut.step hA hhr) hrdx
      (fun v hv => by subst hv; exact p3_choose_flows hch hlast) (tgt_spec hc).2
      (fun v v' ho hv hm' => ?_), hrd⟩
    subst ho
    obtain ⟨x', -, -, hch'', hlast'⟩ := chooses_hole (w := w₂) (Ψ := Ψ) hv hch
      (fun x o' hM hm => hcovΦ x o' hm hM)
    rw [hlast] at hlast'
    cases hlast'
    exact MayOut.step (AStep.step (Step.choose (hch'' v')) (by rintro ⟨k, hk, -⟩; cases hk)
      (hnc _ rfl) (MayOut.depth hm'))
      (gmemo_hr hm' hfr (fun x o' hM hm => hcovΦ x o' hm hM))
  | _ => simp [Expr.simGroup] at hg

end Lemma.Ir
