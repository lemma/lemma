module
public import Proofs.QueryOutcomeChainPin
public import Proofs.QueryOutcomeProgressCex
public import Proofs.QueryTwoMerge
public import Proofs.StepAgree
public import Proofs.QuerySim

/-! Part OE of goal 5, run 24b: `PinCross`, the rule of a place. An outcome of the world of the
requests that widen an accepted request (`Ctx.widening`) is one of the world of the requests that a
plan may accept (`Ctx.accepting`), or a value that is not rigid at a place that may have a `present`
source there (`Cov`).

The two worlds have one program and one depth limit; the rules of a place that is no `given` that
the request supplies read no request (`Step.ofAgree`). A `given` that the request of the widening
world supplies may be supplied by a request of the accepting world, so it is unsettled there
(`accepting_unsettled`) and may be any rigid value and any violation. For any other rule, a read
whose outcome the accepting world lacks may be `present` there (`Cov`): the rule is run again with
that `present` (`repl`, `Step.keepGen`), and since the outcome replaced is a value that is not rigid,
so no boolean, a junction reads on alike (`gj_one`). The run gives the outcome of the widening world
or one with a `present` source (`Step.ob`), and a place that may have a `present` source may be any
rigid value and any violation (`MayOut.free`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

namespace PinCrossProof

open QueryDepthW QueryDepthW.QueryTwo

/-! ## Outcomes of the widening world in the accepting world -/

/-- An outcome of a place of the widening world in the world `w`: an outcome of the place there, or a
value that is not rigid at a place that may have a `present` source there. -/
def Cov (w : World) (π : Place) (o : Outcome) : Prop :=
  MayOut w π o ∨ (MayBePresent w π ∧ ∃ v, o = .val v ∧ ¬ v.Rigid)

theorem cov_of_all {w : World} {π : Place}
    (h : ∀ o, (∀ v, o = .val v → v.Rigid) → MayOut w π o) (o : Outcome) : Cov w π o := by
  by_cases hn : ∃ v, o = .val v ∧ ¬ v.Rigid
  · exact Or.inr ⟨present_of h, hn⟩
  · refine Or.inl (h o fun v hv => ?_)
    by_contra hr
    exact hn ⟨v, hv, hr⟩

theorem cov_of_present {w : World} {π : Place} {p : Outcome} (hm : MayOut w π p)
    (hp : p.HasPresent) (o : Outcome) : Cov w π o :=
  cov_of_all (fun _ hv => MayOut.free hm hp hv) o

theorem cov_of_mbp {w : World} {π : Place} (h : MayBePresent w π) (o : Outcome) : Cov w π o := by
  obtain ⟨p, hm, hp⟩ := h
  exact cov_of_present hm hp o

theorem Cov.mbp {w : World} {π : Place} {o : Outcome} (h : Cov w π o) (hp : o.HasPresent) :
    MayBePresent w π := by
  rcases h with hm | ⟨hm, -⟩
  · exact ⟨o, hm, hp⟩
  · exact hm

theorem rigid_bool (b : Bool) : (Value.bool b).Rigid := .scalar (by simp [view])

theorem Cov.rigid {w : World} {π : Place} {v : Value} (h : Cov w π (.val v)) (hr : v.Rigid) :
    MayOut w π (.val v) := by
  rcases h with hm | ⟨-, v', hv, hn⟩
  · exact hm
  · cases hv
    exact absurd hr hn

theorem Cov.noValue {w : World} {π : Place} {o : Outcome} (h : Cov w π o) (hn : o.NoValue) :
    MayOut w π o := by
  rcases h with hm | ⟨-, v', hv, -⟩
  · exact hm
  · exact absurd hv (hn v')

theorem isBool_of_not_rigid {v : Value} (h : ¬ v.Rigid) (b : Bool) :
    (Outcome.val v).IsBool b = false := by
  cases v with
  | bool x => exact absurd (rigid_bool x) h
  | _ => rfl

/-! ## A memo of the accepting world from a memo of the widening world -/

/-- An outcome that the place may have with a `present` source in `w`, when it may. -/
noncomputable def presentOf (w : World) (r : Place) : Outcome :=
  if h : MayBePresent w r then Classical.choose h else w.ctx.raise r.frame .present

theorem presentOf_spec {w : World} {r : Place} (h : MayBePresent w r) :
    MayOut w r (presentOf w r) ∧ (presentOf w r).HasPresent := by
  have e : presentOf w r = Classical.choose h := by simp [presentOf, h]
  rw [e]
  exact Classical.choose_spec h

/-- The memo `M` on the places `rs`, where an outcome that `w` lacks at a place is one with a
`present` source there. -/
noncomputable def repl (w : World) (M : Memo) (rs : List Place) : Memo := fun r =>
  if r ∈ rs then (M r).map (fun o => if MayOut w r o then o else presentOf w r) else none

section Repl

variable {w : World} {M : Memo} {rs : List Place}

theorem repl_some {r : Place} {x : Outcome} (h : repl w M rs r = some x) :
    r ∈ rs ∧ ∃ o, M r = some o ∧ ((MayOut w r o ∧ x = o) ∨ (¬ MayOut w r o ∧ x = presentOf w r)) := by
  unfold repl at h
  split_ifs at h with hr
  refine ⟨hr, ?_⟩
  cases hM : M r with
  | none => rw [hM] at h; cases h
  | some o =>
    rw [hM] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨o, rfl, ?_⟩
    by_cases ho : MayOut w r o
    · simp only [ho, ↓reduceIte] at h
      exact Or.inl ⟨ho, h.symm⟩
    · simp only [ho, ↓reduceIte] at h
      exact Or.inr ⟨ho, h.symm⟩

variable (hC : ∀ r ∈ rs, ∀ o, M r = some o → Cov w r o)
include hC

theorem repl_out : ∀ r ∈ rs, ∀ x, repl w M rs r = some x → MayOut w r x := by
  intro r _ x h
  obtain ⟨hr, o, hM, ⟨ho, rfl⟩ | ⟨ho, rfl⟩⟩ := repl_some h
  · exact ho
  · rcases hC r hr o hM with h' | ⟨hmb, -⟩
    · exact absurd h' ho
    · exact (presentOf_spec hmb).1

theorem repl_out' : ∀ r, ∀ x, repl w M rs r = some x → MayOut w r x :=
  fun r x h => repl_out hC r (repl_some h).1 x h

theorem repl_keep : ∀ r ∈ rs, repl w M rs r = M r ∨
    ∃ x, repl w M rs r = some x ∧ x.NoValue ∧ ∃ v, M r = some (.val v) ∧ ¬ v.Rigid := by
  intro r hr
  cases hM : M r with
  | none =>
    left
    simp [repl, hr, hM]
  | some o =>
    by_cases ho : MayOut w r o
    · left
      simp [repl, hr, hM, ho]
    · right
      rcases hC r hr o hM with h' | ⟨hmb, v, rfl, hv⟩
      · exact absurd h' ho
      · refine ⟨presentOf w r, by simp [repl, hr, hM, ho], ?_, v, rfl, hv⟩
        exact hasPresent_noValue (presentOf_spec hmb).2

theorem repl_keeps : Keeps M (repl w M rs) rs := by
  intro r hr
  rcases repl_keep hC r hr with h | ⟨x, hx, hn, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hx, hn⟩

theorem repl_rel : (repl w M rs).Rel M := by
  intro r a b ha hb
  obtain ⟨hr, o, hM, ⟨-, rfl⟩ | ⟨ho, rfl⟩⟩ := repl_some ha
  · rw [hM] at hb
    cases hb
    exact Ob.refl _
  · rcases hC r hr o hM with h' | ⟨hmb, -⟩
    · exact absurd h' ho
    · have hp := (presentOf_spec hmb).2
      exact Ob.triv (hasPresent_noValue hp) (hasPresent_not_allFinal hp)

end Repl

/-! ## The rules that read on past an outcome with no value -/

/-- The junctions run again over a memo that keeps a run but where a value that is not rigid has no
value; a `given` that the request supplies is not run here. -/
theorem special_run {c : Ctx} {M M' : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step c M π rs o)
    (hk : ∀ r ∈ rs, M' r = M r ∨
      ∃ x, M' r = some x ∧ x.NoValue ∧ ∃ v, M r = some (.val v) ∧ ¬ v.Rigid)
    (hns : ∀ Φ l fb rv, π = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
      c.req (Φ.instance.path ++ [.label l]) ≠ some rv)
    (hsp : Special c M π) : ∃ rs o, Step c M' π rs o := by
  have hna : ∀ (b : Bool) (rs' : List Place), (∀ r ∈ rs', r ∈ rs) → ∀ r ∈ rs', M' r = M r ∨
      ∃ x, M' r = some x ∧ x.NoValue ∧ NA b M r := by
    intro b rs' hsub r hr
    rcases hk r (hsub r hr) with e | ⟨x, hx, hn, v, hv, hnr⟩
    · exact Or.inl e
    · exact Or.inr ⟨x, hx, hn, _, hv, isBool_of_not_rigid hnr b⟩
  obtain ⟨Φ, x⟩ := π
  rcases hsp with ⟨es, he | he⟩ | ⟨l, cond, v, he | he, hl⟩ | ⟨l, fb, rv, he, hb, hr⟩
  · simp only at he
    subst he
    cases h with
    | and hj _ =>
      obtain ⟨rs', os', hJ⟩ := gj_one hj (hna false _ fun _ h => h)
      obtain ⟨o', ho'⟩ := junction_some false os'
      exact ⟨_, _, Step.and hJ ho'⟩
  · simp only at he
    subst he
    cases h with
    | or hj _ =>
      obtain ⟨rs', os', hJ⟩ := gj_one hj (hna true _ fun _ h => h)
      obtain ⟨o', ho'⟩ := junction_some true os'
      exact ⟨_, _, Step.or hJ ho'⟩
  · simp only at he
    subst he
    cases h with
    | any hl' hv hj _ =>
      rcases hk _ (List.mem_cons_self ..) with e | ⟨y, hy, hn, -⟩
      · obtain ⟨rs', os', hJ⟩ := gj_one hj
          (hna true _ fun _ h => List.mem_cons_of_mem _ h)
        obtain ⟨o', ho'⟩ := junction_some true os'
        exact ⟨_, _, Step.any (e.trans hl') hv hJ ho'⟩
      · exact ⟨_, _, Step.anyNone hy hn⟩
    | anyNone hl' hn =>
      rcases hk _ (List.mem_cons_self ..) with e | ⟨y, hy, hn', -⟩
      · exact ⟨_, _, Step.anyNone (e.trans hl') hn⟩
      · exact ⟨_, _, Step.anyNone hy hn'⟩
  · simp only at he
    subst he
    cases h with
    | all hl' hv hj _ =>
      rcases hk _ (List.mem_cons_self ..) with e | ⟨y, hy, hn, -⟩
      · obtain ⟨rs', os', hJ⟩ := gj_one hj
          (hna false _ fun _ h => List.mem_cons_of_mem _ h)
        obtain ⟨o', ho'⟩ := junction_some false os'
        exact ⟨_, _, Step.all (e.trans hl') hv hJ ho'⟩
      · exact ⟨_, _, Step.allNone hy hn⟩
    | allNone hl' hn =>
      rcases hk _ (List.mem_cons_self ..) with e | ⟨y, hy, hn', -⟩
      · exact ⟨_, _, Step.allNone (e.trans hl') hn⟩
      · exact ⟨_, _, Step.allNone hy hn'⟩
  · simp only at he
    subst he
    exact absurd hr (hns _ _ _ _ rfl hb)

/-! ## The rule of a place -/

variable {c : Ctx} {A : Annotations} {L : Limits}

/-- A `given` that the request of the widening world supplies is unsettled in the accepting world. -/
theorem unsettled_of_req (hS : Setup c A L) {Φ : Frame} {l : Nat} {T : Ty} {rv : ReqVal}
    (hr : c.req (Φ.instance.path ++ [.label l]) = some rv) :
    (c.accepting A L).Unsettled Φ l T := by
  have hne : c.req (Φ.keyOf l) ≠ none := by simp [Frame.keyOf, hr]
  exact OutcomeReach.accepting_unsettled (hS.intake.1 _ hne)
    (fun s hs h0 => QuerySimGiven.no_zero_of_req ⟨_, hS.intake⟩ hne (h0 ▸ hs))

/-- **The rule of a place of the widening world, in the accepting world**: when what it reads is
covered there, so is its outcome. -/
theorem step_cov (hS : Setup c A L) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step c M π rs o) (he : ¬ π.IsElement) (hd : o.DepthLE (c.prog.bound A L.rows))
    (hC : ∀ r ∈ rs, ∀ o', M r = some o' → Cov (c.accepting A L) r o') :
    Cov (c.accepting A L) π o := by
  by_cases hsup : ∃ Φ l fb rv, π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
      c.req (Φ.instance.path ++ [.label l]) = some rv
  · obtain ⟨Φ, l, fb, rv, rfl, hb, hr⟩ := hsup
    cases h with
    | givenBound hb' _ => rw [hb] at hb'; cases hb'
    | givenSupplied _ hD hm _ _ =>
      exact cov_of_all (fun o hv => MayOut.opened hb hD hm (unsettled_of_req hS hr) hv) o
    | givenFallback _ hr' _ => rw [hr] at hr'; cases hr'
    | givenPresent _ hr' => rw [hr] at hr'; cases hr'
  have hns : ∀ Φ l fb rv, π = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
      c.req (Φ.instance.path ++ [.label l]) ≠ some rv :=
    fun Φ l fb rv hπ hb hr => hsup ⟨Φ, l, fb, rv, hπ, hb, hr⟩
  by_cases hch : ∃ l b, π.expr.bodyOp? = some (l, b) ∧ (c.accepting A L).Changes ⟨π.frame, l⟩
  · obtain ⟨l, b, hb, hc⟩ := hch
    obtain ⟨Φ, x⟩ := π
    exact cov_of_all (fun o hv => MayOut.changing hb hc hv) o
  have hc' : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ (c.accepting A L).Changes ⟨π.frame, l⟩ :=
    fun l b hb hc => hch ⟨l, b, hb, hc⟩
  obtain ⟨rs', o', h'⟩ := Step.keepGen (repl_keeps hC)
    (special_run h (repl_keep hC) hns) h
  have hk : ∀ Φ l fb, π = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
      c.req (Φ.instance.path ++ [.label l]) =
        (c.accepting A L).ctx.req (Φ.instance.path ++ [.label l]) ∧
      ∀ rv k D m, (c.accepting A L).ctx.req (Φ.instance.path ++ [.label l]) = some rv →
        (c.accepting A L).ctx.prog.definitions[Φ.instance.definition]? = some D →
        D.member l = some m → Shape (c.accepting A L).ctx Φ.instance.definition l m.ty rv →
        ReqVal.RowKey rv k → c.req k = (c.accepting A L).ctx.req k := by
    intro Φ l fb hπ hb
    refine ⟨?_, fun rv _ _ _ hr => by cases hr⟩
    cases hq : c.req (Φ.instance.path ++ [.label l]) with
    | none => rfl
    | some rv => exact absurd hq (hns Φ l fb rv hπ hb)
  have h'a : Step (c.accepting A L).ctx (repl (c.accepting A L) M rs) π rs' o' :=
    Step.ofAgree (c := (c.accepting A L).ctx) (r := c.req) hk h'
  have hob : Ob o' o := Step.ob (c := c) (r' := c.req) (repl_rel hC) (fun _ _ h => h)
    (fun _ h1 h2 => absurd h1 h2) (fun _ _ _ _ h => h) h' h
  have hr' := repl_out' hC
  by_cases hA : o'.AllFinal
  · have e : o = o' := hob.2 hA
    subst e
    exact Or.inl (MayOut.step (AStep.step h'a he hc' hd) fun r _ x hx => hr' r x hx)
  · have hp := hasPresent_of_not_allFinal hA
    exact cov_of_present (MayOut.step (AStep.step h'a he hc' (hasPresent_depth hp _))
      fun r _ x hx => hr' r x hx) hp o

end PinCrossProof

end OutcomeChain

end Lemma.Ir
