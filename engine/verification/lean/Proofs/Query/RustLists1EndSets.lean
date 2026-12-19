module

public import Proofs.Query.RustLists1End

/-! The sets of `end` of `astep/lists.rs`.

`end` joins what its search in the mode `Pass` gathers (`WitOut`: `Step.first`, `firstEmpty`,
`firstNone` and the same of `last`, over witnesses) with what forcing the end element of each list
of the list place may give (`EHead`: `AStep.head`, `AStep.tail`). `first` and `last` are not
`Searched`, so their witnesses are related to the outcomes of the world here, rule by rule.

- `end_step_inv`, `end_astep_inv`: the rules of `first` and `last`.
- `wit_real`: a step over witnesses has a run of the abstract step that reads the same places and
  gives an outcome of its class.
- `real_wit`: a run of the abstract step over a list place that is not `Top` is a step over
  witnesses that reads the list alone, or forces the end element of a list of the rep.
- **`end_exact`**: over a list place that is not `Top`, a rep exact for the closure of `T` joined
  with what `end` joins is exact for the closure of `T` joined with the outcomes of the abstract
  step; **`end_reads`**: and the reads are those of the abstract step.
- **`end_top_exact`**, **`end_top_reads`**: over a `Top` list place the search gives the `present`
  witness alone and reads the list alone; the rep is exact for the closure of the outcomes of the
  abstract step that have a `present` source. **`end_top_pick`**: every outcome of the abstract
  step there is one of `PickOut` (`FamilyUnobserved.head`), which `pick_rules` of `compute` gives. -/

@[expose] public section

open Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Ir.Decide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Classical

/-- `first` (`true`) or `last` of a list. -/
def endX : Bool → Expr → Expr
  | true, l => .first l
  | false, l => .last l

theorem endX_listOf (first : Bool) (l : Expr) : listOf? (endX first l) = some l := by
  cases first <;> rfl

theorem endX_bodyOp (first : Bool) (l : Expr) : (endX first l).bodyOp? = none := by
  cases first <;> rfl

theorem endX_picks (first : Bool) (l : Expr) : (endX first l).picksFrom? = some l := by
  cases first <;> rfl

theorem endT_some {first : Bool} {v : Value} {t : Thunk} (h : endT first v = some t) :
    ∃ ts, v.asList? = some ts ∧ (if first then ts.head? else ts.getLast?) = some t :=
  Option.bind_eq_some_iff.mp h

theorem endT_listLike {first : Bool} {v : Value} {t : Thunk} (h : endT first v = some t) :
    v.IsListLike := by
  obtain ⟨ts, hts, -⟩ := endT_some h
  exact ⟨ts, hts⟩

/-! ## The rules of `first` and `last` -/

section Rules

variable {c : Ctx} {M : Memo} {Φ : Ir.Frame} {l : Expr} {first : Bool}

/-- A step of `first` or `last`: the violation of the list passed on, the violation of an empty
list, or the end element forced. -/
theorem end_step_inv {rs : List Place} {o : Outcome}
    (h : Step c M ⟨Φ, endX first l⟩ rs o) :
    (o.NoValue ∧ M ⟨Φ, l⟩ = some o ∧ rs = [⟨Φ, l⟩]) ∨
    (∃ v, M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some [] ∧ o = c.raise Φ .listNotEmpty ∧
      rs = [⟨Φ, l⟩]) ∨
    (∃ v t rt, M ⟨Φ, l⟩ = some (.val v) ∧ endT first v = some t ∧ Forces M t rt o ∧
      rs = ⟨Φ, l⟩ :: rt) := by
  cases first
  · change Step c M ⟨Φ, .last l⟩ rs o at h
    cases h with
    | last hl hv ht hF =>
      exact Or.inr (Or.inr ⟨_, _, _, hl, by simp [endT, hv, ht], hF, rfl⟩)
    | lastEmpty hl hv => exact Or.inr (Or.inl ⟨_, hl, hv, rfl, rfl⟩)
    | lastNone hl hn => exact Or.inl ⟨hn, hl, rfl⟩
  · change Step c M ⟨Φ, .first l⟩ rs o at h
    cases h with
    | first hl hv hF =>
      exact Or.inr (Or.inr ⟨_, _, _, hl, by simp [endT, hv], hF, rfl⟩)
    | firstEmpty hl hv => exact Or.inr (Or.inl ⟨_, hl, hv, rfl, rfl⟩)
    | firstNone hl hn => exact Or.inl ⟨hn, hl, rfl⟩

theorem end_step_empty {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some []) :
    Step c M ⟨Φ, endX first l⟩ [⟨Φ, l⟩] (c.raise Φ .listNotEmpty) := by
  cases first
  · exact Step.lastEmpty hl hv
  · exact Step.firstEmpty hl hv

theorem end_step_forced {v : Value} {t : Thunk} {rt : List Place} {o : Outcome}
    (hl : M ⟨Φ, l⟩ = some (.val v)) (ht : endT first v = some t) (hF : Forces M t rt o) :
    Step c M ⟨Φ, endX first l⟩ (⟨Φ, l⟩ :: rt) o := by
  obtain ⟨ts, hts, he⟩ := endT_some ht
  cases first
  · exact Step.last hl hts (by simpa using he) hF
  · cases ts with
    | nil => simp at he
    | cons t' ts' =>
      simp only [↓reduceIte, List.head?_cons, Option.some.injEq] at he
      subst he
      exact Step.first hl hts hF

variable {w : Late.World}

/-- `AStep.head`, `AStep.tail`. -/
theorem end_head {v : Value} {t : Thunk} {rt : List Place} {o : Outcome}
    (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (ht : endT first v = some t) (hF : Forces M t rt o)
    (hc : ¬ w.CutAt Φ l) : Late.AStep w M ⟨Φ, endX first l⟩ (⟨Φ, l⟩ :: rt) o := by
  obtain ⟨ts, hts, he⟩ := endT_some ht
  cases first
  · exact Late.AStep.tail hl hts (by simpa using he) hF
  · cases ts with
    | nil => simp at he
    | cons t' ts' =>
      simp only [↓reduceIte, List.head?_cons, Option.some.injEq] at he
      subst he
      exact Late.AStep.head hl hts hF

/-- A run of the abstract step at `first` or `last`: a step, or the end
element of a list of the list place forced. -/
theorem end_astep_inv {rs : List Place} {o : Outcome}
    (h : Late.AStep w M ⟨Φ, endX first l⟩ rs o) :
    Step w.ctx M ⟨Φ, endX first l⟩ rs o ∨
    ∃ v t rt, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ endT first v = some t ∧ Forces M t rt o ∧
      rs = ⟨Φ, l⟩ :: rt := by
  cases first
  · change Late.AStep w M ⟨Φ, .last l⟩ rs o at h
    cases h with
    | step hs _ _ => exact Or.inl hs
    | tail hl hv ht hF => exact Or.inr ⟨_, _, _, hl, by simp [endT, hv, ht], hF, rfl⟩
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  · change Late.AStep w M ⟨Φ, .first l⟩ rs o at h
    cases h with
    | step hs _ _ => exact Or.inl hs
    | head hl hv hF => exact Or.inr ⟨_, _, _, hl, by simp [endT, hv], hF, rfl⟩
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

theorem end_notElement : ¬ (⟨Φ, endX first l⟩ : Place).IsElement :=
  listOp_notElement (endX_listOf first l)

theorem end_astep_step {rs : List Place} {o : Outcome}
    (hs : Step w.ctx M ⟨Φ, endX first l⟩ rs o)
    (hl : w.CutAt Φ l → rs = [⟨Φ, l⟩] ∧ ∀ v, o ≠ .val v) : Late.AStep w M ⟨Φ, endX first l⟩ rs o :=
  Late.AStep.step hs end_notElement (fun l' b hb => by
    simp only [endX_bodyOp] at hb
    cases hb) fun x hx hc => by
    obtain rfl : l = x := by cases first <;> exact Option.some.inj hx
    exact Late.Short.none (Or.inl (hl hc).1) (hl hc).2

/-- The run that forces the end element of a list of the list place. -/
theorem end_run {v : Value} {t : Thunk} {o : Outcome} (hl : Late.MayOut w ⟨Φ, l⟩ (.val v))
    (ht : endT first v = some t) (ho : Late.ForceOut w t o) (hc : ¬ w.CutAt Φ l) :
    ∃ M, Late.AStep w M ⟨Φ, endX first l⟩ (⟨Φ, l⟩ :: t.reads) o ∧ Valid w M (⟨Φ, l⟩ :: t.reads) := by
  obtain ⟨M, hF, hM⟩ := force_run ho
  exact ⟨M, end_head hl ht hF hc, fun r _ y hy => hM r y hy⟩

/-- The run that passes the violation of the list on. -/
theorem end_none_run {y : Outcome} (hy : Late.MayOut w ⟨Φ, l⟩ y) (hn : y.NoValue) :
    ∃ M, Late.AStep w M ⟨Φ, endX first l⟩ [⟨Φ, l⟩] y ∧ Valid w M [⟨Φ, l⟩] :=
  ⟨setM (fun _ => none) ⟨Φ, l⟩ y,
    end_astep_step (step_none (endX_listOf first l) (setM_at _ _ _) hn) fun _ => ⟨rfl, hn⟩,
    valid_set (valid_nil _) hy⟩

theorem raise_noValue (c : Ctx) (Φ : Ir.Frame) (q : Requirement) : (c.raise Φ q).NoValue := by
  intro v h
  simp [Ctx.raise] at h

/-- The run over an empty list. -/
theorem end_empty_run {v : Value} (hy : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some []) :
    ∃ M, Late.AStep w M ⟨Φ, endX first l⟩ [⟨Φ, l⟩] (w.ctx.raise Φ .listNotEmpty) ∧
      Valid w M [⟨Φ, l⟩] :=
  ⟨setM (fun _ => none) ⟨Φ, l⟩ (.val v),
    end_astep_step (end_step_empty (setM_at _ _ _) hv) fun _ => ⟨rfl, raise_noValue _ _ _⟩,
    valid_set (valid_nil _) hy⟩

end Rules

/-- At `first` and `last`, a place read after another is read after the list holding a list. -/
theorem end_prefix_val {c : Ctx} {M : Memo} {Φ : Ir.Frame} {l : Expr} {first : Bool}
    {rs : List Place} {o : Outcome} (hs : Step c M ⟨Φ, endX first l⟩ rs o) {k : Nat} {q : Place}
    (hq : rs[k]? = some q) : ∀ j < k, ∀ r, rs[j]? = some r → ∃ v, M r = some (.val v) := by
  intro j hj r hr
  have hkl : k < rs.length := (List.getElem?_eq_some_iff.mp hq).1
  rcases end_step_inv hs with ⟨-, -, rfl⟩ | ⟨v, -, -, -, rfl⟩ | ⟨v, t, rt, hl, -, hF, rfl⟩
  · simp at hkl; omega
  · simp at hkl; omega
  · have hrt : rt.length ≤ 1 := by cases hF <;> simp
    simp only [List.length_cons] at hkl
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    exact ⟨v, hl⟩

/-! ## Witnesses and outcomes -/

section Sets

variable {w : Late.World} {R : Place → ARec} {Φ : Ir.Frame} {l : Expr} {first : Bool}

/-- **A step over witnesses has a run** of the abstract step that reads the same places and gives
an outcome of its class. -/
theorem wit_real (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) (hc : ¬ w.CutAt Φ l) {M' : Memo} {rs : List Place} {o : Outcome}
    (hW : WitMemo w.ctx R .pass rs M') (hR : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ))
    (hs : Step w.ctx M' ⟨Φ, endX first l⟩ rs o) :
    ∃ M o', Late.AStep w M ⟨Φ, endX first l⟩ rs o' ∧ Valid w M rs ∧ WCov o o' := by
  rcases end_step_inv hs with ⟨hn, hM, rfl⟩ | ⟨v, hM, hv, rfl, rfl⟩ | ⟨v, t, rt, hM, ht, hF, rfl⟩
  · obtain ⟨x, hx, hc, -⟩ := real_of_witness hA w.ctx .pass
      (hW _ List.mem_cons_self o hM)
    have hxn : x.NoValue := by
      cases hc with
      | same => exact hn
      | present _ hp => exact present_noValue hp
      | final _ _ h _ => exact h
    obtain ⟨M, hA', hV⟩ := end_none_run (first := first) hx hxn
    exact ⟨M, x, hA', hV, hc⟩
  · obtain ⟨x, hx, -, he⟩ := real_of_witness hA w.ctx .pass
      (hW _ List.mem_cons_self _ hM)
    cases he (Or.inl ⟨v, rfl⟩)
    obtain ⟨M, hA', hV⟩ := end_empty_run (first := first) hx hv
    exact ⟨M, _, hA', hV, WCov.same⟩
  · obtain ⟨x, hx, -, he⟩ := real_of_witness hA w.ctx .pass
      (hW _ List.mem_cons_self _ hM)
    cases he (Or.inl ⟨v, rfl⟩)
    cases hF with
    | ready =>
      obtain ⟨M, hA', hV⟩ := end_run (first := first) hx ht Late.ForceOut.ready hc
      exact ⟨M, _, hA', hV, WCov.same⟩
    | @pending e Ψ o hp =>
      have hm : (⟨Ψ, e⟩ : Place) ∈ [(⟨Φ, l⟩ : Place), ⟨Ψ, e⟩] := by simp
      obtain ⟨y, hy, hc', -⟩ := real_of_witness (hR _ hm) w.ctx .pass (hW _ hm o hp)
      obtain ⟨M, hA', hV⟩ := end_run (first := first) hx ht (Late.ForceOut.pending hy) hc
      exact ⟨M, y, hA', hV, hc'⟩

/-- The lists of the rep of a place that is not `Top`: its list outcomes. -/
theorem mem_repLists {ρ : Place} {a : ARec} (hA : Late.ARec.Rep w ρ a) (hnt : ¬ Late.MayBePresent w ρ)
    (v : Value) : v ∈ repLists a.rep ↔ v.IsListLike ∧ Late.MayOut w ρ (.val v) := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · exact absurd (hA.top.mp ⟨p, hr⟩) hnt
  · simp only [repLists, List.not_mem_nil, false_iff]
    rintro ⟨hl, hm⟩
    have := (hA.lists v hl).mp hm
    rw [hr] at this
    exact this
  · simp only [repLists]
    constructor
    · intro hv
      have hl : v.IsListLike := hA.listsLike v (by rw [hr]; exact hv)
      exact ⟨hl, (hA.lists v hl).mpr (by rw [hr]; exact hv)⟩
    · rintro ⟨hl, hm⟩
      have := (hA.lists v hl).mp hm
      rw [hr] at this
      exact this

/-- A list of a rep is a witness of it. -/
theorem list_witness (c : Ctx) (ρ : Place) {a : ARep} {v : Value} (h : v ∈ repLists a) :
    Outcome.val v ∈ witnesses c ρ a .pass := by
  cases a with
  | top p => simp [repLists] at h
  | single r => simp [repLists] at h
  | plain f p =>
    simp only [witnesses, List.mem_append]
    exact Or.inr (list_mem h)

/-- A list of a rep is a witness of it in the mode `values`. -/
theorem list_witness_values (c : Ctx) (ρ : Place) {a : ARep} {v : Value} (h : v ∈ repLists a) :
    Outcome.val v ∈ witnesses c ρ a .values := by
  cases a with
  | top p => simp [repLists] at h
  | single r => simp [repLists] at h
  | plain f p =>
    simp only [witnesses]
    exact list_mem h

theorem witMemo_one {c : Ctx} {ρ : Place} {y : Outcome}
    (hy : y ∈ witnesses c ρ (R ρ).rep .pass) :
    WitMemo c R .pass [ρ] (setM (fun _ => none) ρ y) := by
  intro r hr x hx
  cases List.mem_singleton.mp hr
  rw [setM_at] at hx
  cases hx
  exact hy

/-- The step over a witness of the list place that is a violation. -/
theorem wit_none (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) {y : Outcome}
    (hy : y ∈ witnesses w.ctx ⟨Φ, l⟩ (R ⟨Φ, l⟩).rep .pass) (hn : y.NoValue) :
    WitOut w R .pass ⟨Φ, endX first l⟩ y ∧ WitRead w R .pass ⟨Φ, endX first l⟩ ⟨Φ, l⟩ := by
  have hs : Step w.ctx (setM (fun _ => none) ⟨Φ, l⟩ y) ⟨Φ, endX first l⟩ [⟨Φ, l⟩] y :=
    step_none (endX_listOf first l) (setM_at _ _ _) hn
  have hR : ∀ ρ ∈ [(⟨Φ, l⟩ : Place)], Late.ARec.Rep w ρ (R ρ) := fun ρ hρ => by
    cases List.mem_singleton.mp hρ
    exact hA
  exact ⟨⟨end_notElement, _, _, witMemo_one hy, hR, hs⟩,
    ⟨end_notElement, _, _, _, witMemo_one hy, hR, hs, List.mem_singleton_self _⟩⟩

/-- The step over a witness of the list place that is an empty list. -/
theorem wit_empty (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) {v : Value}
    (hy : Outcome.val v ∈ witnesses w.ctx ⟨Φ, l⟩ (R ⟨Φ, l⟩).rep .pass) (hv : v.asList? = some []) :
    WitOut w R .pass ⟨Φ, endX first l⟩ (w.ctx.raise Φ .listNotEmpty) ∧
      WitRead w R .pass ⟨Φ, endX first l⟩ ⟨Φ, l⟩ := by
  have hs : Step w.ctx (setM (fun _ => none) ⟨Φ, l⟩ (.val v)) ⟨Φ, endX first l⟩ [⟨Φ, l⟩]
      (w.ctx.raise Φ .listNotEmpty) := end_step_empty (setM_at _ _ _) hv
  have hR : ∀ ρ ∈ [(⟨Φ, l⟩ : Place)], Late.ARec.Rep w ρ (R ρ) := fun ρ hρ => by
    cases List.mem_singleton.mp hρ
    exact hA
  exact ⟨⟨end_notElement, _, _, witMemo_one hy, hR, hs⟩,
    ⟨end_notElement, _, _, _, witMemo_one hy, hR, hs, List.mem_singleton_self _⟩⟩

/-- **A run of the abstract step over a list place that is not `Top`**: a step over witnesses that
reads the list alone and gives an outcome of its class, or the end element of a list of the rep
forced. -/
theorem real_wit (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩)
    {M : Memo} {rs : List Place} {o : Outcome} (h : Late.AStep w M ⟨Φ, endX first l⟩ rs o)
    (hV : Valid w M rs) :
    (∃ o', WitOut w R .pass ⟨Φ, endX first l⟩ o' ∧ WCov o o' ∧
      WitRead w R .pass ⟨Φ, endX first l⟩ ⟨Φ, l⟩ ∧ rs = [⟨Φ, l⟩]) ∨
    (∃ v t, v ∈ repLists (R ⟨Φ, l⟩).rep ∧ endT first v = some t ∧ Late.ForceOut w t o ∧
      rs = ⟨Φ, l⟩ :: t.reads) := by
  have forced : ∀ v t rt, Late.MayOut w ⟨Φ, l⟩ (.val v) → endT first v = some t → Forces M t rt o →
      rs = ⟨Φ, l⟩ :: rt → ∃ v t, v ∈ repLists (R ⟨Φ, l⟩).rep ∧ endT first v = some t ∧
        Late.ForceOut w t o ∧ rs = ⟨Φ, l⟩ :: t.reads := by
    intro v t rt hm ht hF hrs
    subst hrs
    refine ⟨v, t, (mem_repLists hA hnt v).mpr ⟨endT_listLike ht, hm⟩, ht,
      forceOut_of_forces hF (valid_tail hV), ?_⟩
    rw [forces_reads hF]
  rcases end_astep_inv h with hs | ⟨v, t, rt, hm, ht, hF, hrs⟩
  · rcases end_step_inv hs with ⟨hn, hM, rfl⟩ | ⟨v, hM, hv, rfl, rfl⟩ | ⟨v, t, rt, hM, ht, hF, hrs⟩
    · have hx : Late.MayOut w ⟨Φ, l⟩ o := hV _ List.mem_cons_self _ hM
      obtain ⟨y, hy, hc, -⟩ := witness_cover hA hx .pass (fun h => by cases h) w.ctx
      have hyn : y.NoValue := by
        cases hc with
        | same => exact hn
        | present _ hp => exact present_noValue hp
        | final _ _ h _ => exact h
      obtain ⟨h1, h2⟩ := wit_none (first := first) hA hy hyn
      exact Or.inl ⟨y, h1, hc, h2, rfl⟩
    · have hx : Late.MayOut w ⟨Φ, l⟩ (.val v) := hV _ List.mem_cons_self _ hM
      have hy := list_witness w.ctx ⟨Φ, l⟩ ((mem_repLists hA hnt v).mpr ⟨⟨[], hv⟩, hx⟩)
      obtain ⟨h1, h2⟩ := wit_empty (first := first) hA hy hv
      exact Or.inl ⟨_, h1, WCov.same, h2, rfl⟩
    · have hx : Late.MayOut w ⟨Φ, l⟩ (.val v) := by
        subst hrs
        exact hV _ List.mem_cons_self _ hM
      exact Or.inr (forced v t rt hx ht hF hrs)
  · exact Or.inr (forced v t rt hm ht hF hrs)

theorem forcesB_iff_out {t : Thunk}
    (hE : ∀ e Ψ, t = .pending e Ψ → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) :
    forcesB R t = true ↔ ∃ o, Late.ForceOut w t o := by
  cases t with
  | ready u => exact ⟨fun _ => ⟨_, Late.ForceOut.ready⟩, fun _ => rfl⟩
  | pending e Ψ =>
    have hr := Decide.rep_isEmpty (hE e Ψ rfl)
    simp only [forcesB_pending, Bool.not_eq_true', forceOut_pending_iff]
    constructor
    · intro h
      by_contra hno
      rw [hr.mpr hno] at h
      cases h
    · intro h
      cases hb : (R ⟨Ψ, e⟩).rep.isEmptyB
      · rfl
      · exact absurd h (hr.mp hb)

theorem mem_eReadsL (ρl : Place) (R : Place → ARec) (first : Bool) (vs : List Value) (ρ : Place) :
    ∀ n, ρ ∈ EReadsL ρl R first vs n ↔ ∃ j t, j < n ∧ (vs[j]?).bind (endT first) = some t ∧
      forcesB R t = true ∧ (ρ = ρl ∨ ρ ∈ t.reads)
  | 0 => by simp [EReadsL]
  | n + 1 => by
    simp only [EReadsL, List.mem_append, mem_eReadsL ρl R first vs ρ n]
    constructor
    · rintro (⟨j, t, hj, h⟩ | h)
      · exact ⟨j, t, by omega, h⟩
      · split at h
        · rename_i t ht
          split at h
          · rename_i hf
            exact ⟨n, t, by omega, ht, hf, List.mem_cons.mp h⟩
          · simp at h
        · simp at h
    · rintro ⟨j, t, hj, ht, hf, hρ⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact Or.inl ⟨j, t, hj, ht, hf, hρ⟩
      · right
        simp only [ht, hf, ↓reduceIte]
        exact List.mem_cons.mpr hρ

theorem eHead_iff {vs : List Value} (o : Outcome) :
    EHead w first vs vs.length o ↔ ∃ v t, v ∈ vs ∧ endT first v = some t ∧ Late.ForceOut w t o := by
  constructor
  · rintro ⟨j, v, t, -, hv, ht, ho⟩
    exact ⟨v, t, List.mem_of_getElem? hv, ht, ho⟩
  · rintro ⟨v, t, hv, ht, ho⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact ⟨j, _, t, hj, List.getElem?_eq_getElem hj, ht, ho⟩

/-- The records of the places of the pending end elements of the lists of the rep. -/
def EndRecs (w : Late.World) (R : Place → ARec) (first : Bool) (vs : List Value) : Prop :=
  ∀ v e Ψ, v ∈ vs → endT first v = some (.pending e Ψ) → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)

/-- **`end` over a list place that is not `Top`**: a rep exact for the closure of `T` joined with
what the search gathers and with what forcing the end elements of the lists of the rep may give is
exact for the closure of `T` joined with the outcomes of the abstract step. -/
theorem end_exact (T' : w.Tops) (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩))
    (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩)
    {T : Outcome → Prop} {a : ARep}
    (ha : Exact (Clo (Union (Union T (WitOut w R .pass ⟨Φ, endX first l⟩))
      (EHead w first (repLists (R ⟨Φ, l⟩).rep) (repLists (R ⟨Φ, l⟩).rep).length))) a) :
    Exact (Clo (Union T (StepOut w ⟨Φ, endX first l⟩))) a := by
  refine exact_transfer ha ?_ ?_
  · rintro o ((hT | ⟨-, M', rs, hW, hR, hs⟩) | hH)
    · exact ⟨o, Or.inl hT, WCov.same⟩
    · obtain ⟨M, o', hA', hV, hc⟩ := wit_real hA (fun h => hnt (T' h.1 _ h.2)) hW hR hs
      exact ⟨o', Or.inr ⟨M, rs, hA', hV⟩, hc⟩
    · obtain ⟨v, t, hv, ht, ho⟩ := (eHead_iff o).mp hH
      obtain ⟨M, hA', hV⟩ := end_run (first := first) ((mem_repLists hA hnt v).mp hv).2 ht ho
        (fun h => hnt (T' h.1 _ h.2))
      exact ⟨o, Or.inr ⟨M, _, hA', hV⟩, WCov.same⟩
  · rintro o (hT | ⟨M, rs, hA', hV⟩)
    · exact ⟨o, Or.inl (Or.inl hT), WCov.same⟩
    · rcases real_wit (R := R) hA hnt hA' hV with ⟨o', h1, hc, -, -⟩ | ⟨v, t, hv, ht, ho, -⟩
      · exact ⟨o', Or.inl (Or.inr h1), hc⟩
      · exact ⟨o, Or.inr ((eHead_iff o).mpr ⟨v, t, hv, ht, ho⟩), WCov.same⟩

/-- **The reads of `end` over a list place that is not `Top`** are those of the abstract step. -/
theorem end_reads (T' : w.Tops) (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩))
    (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩)
    (hE : EndRecs w R first (repLists (R ⟨Φ, l⟩).rep)) (ρ : Place) :
    (WitRead w R .pass ⟨Φ, endX first l⟩ ρ ∨
      ρ ∈ EReadsL ⟨Φ, l⟩ R first (repLists (R ⟨Φ, l⟩).rep) (repLists (R ⟨Φ, l⟩).rep).length) ↔
    ∃ M rs o, Late.AStep w M ⟨Φ, endX first l⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
  constructor
  · rintro (⟨-, M', rs, o, hW, hR, hs, hρ⟩ | h)
    · obtain ⟨M, o', hA', hV, -⟩ := wit_real hA (fun h => hnt (T' h.1 _ h.2)) hW hR hs
      exact ⟨M, rs, o', hA', hV, hρ⟩
    · obtain ⟨j, t, hj, ht, hf, hρ⟩ := (mem_eReadsL _ _ _ _ _ _).mp h
      obtain ⟨v, hv, hte⟩ := Option.bind_eq_some_iff.mp ht
      have hvm := List.mem_of_getElem? hv
      obtain ⟨o, ho⟩ := (forcesB_iff_out (w := w) (R := R) (fun e Ψ he => by
        subst he
        exact hE v e Ψ hvm hte)).mp hf
      obtain ⟨M, hA', hV⟩ := end_run (first := first) ((mem_repLists hA hnt v).mp hvm).2 hte ho
        (fun h => hnt (T' h.1 _ h.2))
      exact ⟨M, _, o, hA', hV, List.mem_cons.mpr hρ⟩
  · rintro ⟨M, rs, o, hA', hV, hρ⟩
    rcases real_wit (R := R) hA hnt hA' hV with ⟨o', -, -, h2, rfl⟩ | ⟨v, t, hv, ht, ho, rfl⟩
    · cases List.mem_singleton.mp hρ
      exact Or.inl h2
    · right
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      refine (mem_eReadsL _ _ _ _ _ _).mpr ⟨j, t, hj, ?_, ?_, List.mem_cons.mp hρ⟩
      · rw [List.getElem?_eq_getElem hj]
        exact ht
      · exact (forcesB_iff_out (w := w) (R := R) (fun e Ψ he => by
          subst he
          exact hE _ e Ψ hv ht)).mpr ⟨o, ho⟩

/-! ## A list place that is `Top` -/

/-- A step of `first` or `last` over a witness of a `Top` list place passes the `present` witness
on and reads the list alone. -/
theorem top_step (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) (hm : Late.MayBePresent w ⟨Φ, l⟩)
    {M' : Memo} {rs : List Place} {o : Outcome} (hW : WitMemo w.ctx R .pass rs M')
    (hs : Step w.ctx M' ⟨Φ, endX first l⟩ rs o) :
    o = presentWitness w.ctx ⟨Φ, l⟩ ∧ rs = [⟨Φ, l⟩] := by
  obtain ⟨p, hp⟩ := hA.top.mpr hm
  have hwit : ∀ y, M' ⟨Φ, l⟩ = some y → ⟨Φ, l⟩ ∈ rs →
      y = presentWitness w.ctx ⟨Φ, l⟩ ∨ ∃ v, y = .val v ∧ ¬ v.IsListLike := by
    intro y hy hmem
    have h := hW _ hmem y hy
    rw [hp] at h
    simp only [witnesses, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inl h
    · obtain ⟨v, rfl, hv | hv | hv⟩ := partOuts_cases h
      · obtain ⟨j, rfl, -⟩ := hv
        exact Or.inr ⟨_, rfl, inst_not_listLike j⟩
      · rw [hA.topLists p hp] at hv
        cases hv
      · exact Or.inr ⟨_, rfl, (hA.otherKind v (by rw [hp]; exact hv)).2.1⟩
  rcases end_step_inv hs with ⟨hn, hM, rfl⟩ | ⟨v, hM, hv, rfl, rfl⟩ | ⟨v, t, rt, hM, ht, hF, rfl⟩
  · rcases hwit o hM List.mem_cons_self with h | ⟨v, rfl, -⟩
    · exact ⟨h, rfl⟩
    · exact absurd rfl (hn v)
  · rcases hwit _ hM List.mem_cons_self with h | ⟨v', hv', hnl⟩
    · have := presentWitness_hasPresent w.ctx ⟨Φ, l⟩
      rw [← h] at this
      exact absurd this (val_notPresent v)
    · cases hv'
      exact absurd ⟨[], hv⟩ hnl
  · rcases hwit _ hM List.mem_cons_self with h | ⟨v', hv', hnl⟩
    · have := presentWitness_hasPresent w.ctx ⟨Φ, l⟩
      rw [← h] at this
      exact absurd this (val_notPresent v)
    · cases hv'
      exact absurd (endT_listLike ht) hnl

/-- A place that a step of `first` or `last` over a witness of a `Top` list place reads after places
with witnesses is the list. -/
theorem end_top_first (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) (hm : Late.MayBePresent w ⟨Φ, l⟩)
    {M : Memo} {rs : List Place} {o : Outcome} {k : Nat} {q : Place}
    (hs : Step w.ctx M ⟨Φ, endX first l⟩ rs o) (hq : rs[k]? = some q)
    (hW : ∀ j < k, ∀ r, rs[j]? = some r → ∀ x, M r = some x →
      x ∈ witnesses w.ctx r (R r).rep .pass) : q = ⟨Φ, l⟩ := by
  rcases end_step_inv hs with ⟨hn, hM, rfl⟩ | ⟨v, hM, hv, rfl, rfl⟩ | ⟨v, t, rt, hM, ht, hF, rfl⟩
  · cases k <;> simp_all
  · cases k <;> simp_all
  · cases k with
    | zero => simpa using hq.symm
    | succ k =>
      exfalso
      have h := hW 0 (by omega) _ (by simp) _ hM
      obtain ⟨p, hp⟩ := hA.top.mpr hm
      rw [hp] at h
      simp only [witnesses, List.mem_cons] at h
      rcases h with h | h
      · have := presentWitness_hasPresent w.ctx ⟨Φ, l⟩
        rw [← h] at this
        exact val_notPresent v this
      · obtain ⟨v', hv', hv | hv | hv⟩ := partOuts_cases h <;> cases hv'
        · obtain ⟨j, rfl, -⟩ := hv
          exact inst_not_listLike j (endT_listLike ht)
        · rw [hA.topLists p hp] at hv
          cases hv
        · exact (hA.otherKind v (by rw [hp]; exact hv)).2.1 (endT_listLike ht)

theorem top_wit (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) (hm : Late.MayBePresent w ⟨Φ, l⟩) :
    WitOut w R .pass ⟨Φ, endX first l⟩ (presentWitness w.ctx ⟨Φ, l⟩) ∧
      WitRead w R .pass ⟨Φ, endX first l⟩ ⟨Φ, l⟩ := by
  obtain ⟨p, hp⟩ := hA.top.mpr hm
  refine wit_none hA ?_ (present_noValue (presentWitness_hasPresent _ _))
  rw [hp]
  exact present_mem (by simp)

/-- **`end` over a `Top` list place**: a rep exact for the closure of `T` joined with what the
search gathers is exact for the closure of `T` joined with the outcomes of the abstract step that
have a `present` source. -/
theorem end_top_exact (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) (hm : Late.MayBePresent w ⟨Φ, l⟩)
    {T : Outcome → Prop} {a : ARep}
    (ha : Exact (Clo (Union T (WitOut w R .pass ⟨Φ, endX first l⟩))) a) :
    Exact (Clo (Union T (fun o => StepOut w ⟨Φ, endX first l⟩ o ∧ o.HasPresent))) a := by
  obtain ⟨M, o₀, hA₀, hV₀, hp₀, -⟩ := end_top (w := w) (Φ := Φ) (x := endX first l) (l := l)
    (by cases first <;> simp [endX]) hm
  refine exact_transfer ha ?_ ?_
  · rintro o (hT | ⟨-, M', rs, hW, -, hs⟩)
    · exact ⟨o, Or.inl hT, WCov.same⟩
    · obtain ⟨rfl, -⟩ := top_step hA hm hW hs
      exact ⟨o₀, Or.inr ⟨⟨M, _, hA₀, hV₀⟩, hp₀⟩, WCov.present
        (Or.inl (present_noValue (presentWitness_hasPresent _ _))) hp₀⟩
  · rintro o (hT | ⟨-, hp⟩)
    · exact ⟨o, Or.inl hT, WCov.same⟩
    · exact ⟨_, Or.inr (top_wit hA hm).1, WCov.present (Or.inl (present_noValue hp))
        (presentWitness_hasPresent _ _)⟩

/-- **The reads of the search of `end` over a `Top` list place**: the list alone. -/
theorem end_top_reads (hA : Late.ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩)) (hm : Late.MayBePresent w ⟨Φ, l⟩)
    (ρ : Place) : WitRead w R .pass ⟨Φ, endX first l⟩ ρ ↔ ρ = ⟨Φ, l⟩ := by
  constructor
  · rintro ⟨-, M', rs, o, hW, -, hs, hρ⟩
    obtain ⟨-, rfl⟩ := top_step hA hm hW hs
    exact List.mem_singleton.mp hρ
  · rintro rfl
    exact (top_wit hA hm).2

/-- The step of `first` or `last` over a list place whose elements are read late reads the list
alone. -/
theorem end_cut_reads (hc : w.CutAt Φ l) {M : Memo} {rs : List Place} {o : Outcome}
    (h : Late.AStep w M ⟨Φ, endX first l⟩ rs o) : rs = [⟨Φ, l⟩] := by
  have key : ∀ x, x = endX first l → Late.Short ⟨Φ, x⟩ l rs o → rs = [⟨Φ, l⟩] := by
    rintro x rfl ⟨h | ⟨_, _, h⟩, -⟩
    · exact h
    · cases first <;> cases h
  cases first
  · change Late.AStep w M ⟨Φ, .last l⟩ rs o at h
    cases h with
    | step _ _ _ hl => exact key _ rfl (hl l rfl hc)
    | tail _ _ _ _ hn => exact absurd hc hn
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  · change Late.AStep w M ⟨Φ, .first l⟩ rs o at h
    cases h with
    | step _ _ _ hl => exact key _ rfl (hl l rfl hc)
    | head _ _ _ hn => exact absurd hc hn
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-- **Every outcome of the abstract step of `first` or `last` over a `Top` list place is one of
`PickOut`** (`FamilyUnobserved.head`), which `pick_rules` of `compute` gives; and every place it
reads is the list or the place of an element of the list (`PickRead`). -/
theorem end_top_pick {A : Annotations} (F : FamilyUnobserved w A) (hm : Late.MayBePresent w ⟨Φ, l⟩)
    (hch : w.cut → w.Changes ⟨Φ, l⟩)
    {M : Memo} {rs : List Place} {o : Outcome} (h : Late.AStep w M ⟨Φ, endX first l⟩ rs o)
    (hV : Valid w M rs) :
    RecordJoin.PickOut w ⟨Φ, endX first l⟩ o ∧ ∀ r ∈ rs, PickRead w ⟨Φ, l⟩ r := by
  obtain ⟨hp, hr, -⟩ := F.head Φ (endX first l) l (by cases first <;> simp [endX]) hm M rs o h hV
  refine ⟨⟨l, endX_picks first l, hm, ?_⟩, hr⟩
  by_cases hc : w.cut
  · have hcut : w.CutAt Φ l := ⟨hc, hch hc⟩
    left
    cases first
    · change Late.AStep w M ⟨Φ, .last l⟩ rs o at h
      cases h with
      | step _ _ _ hl =>
        intro v hv
        rcases (hl l rfl hcut).2 v hv with h | ⟨_, h⟩
        · exact h
        · cases h
      | tail _ _ _ _ hn => exact absurd hcut hn
      | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
    · change Late.AStep w M ⟨Φ, .first l⟩ rs o at h
      cases h with
      | step _ _ _ hl =>
        intro v hv
        rcases (hl l rfl hcut).2 v hv with h | ⟨_, h⟩
        · exact h
        · cases h
      | head _ _ _ hn => exact absurd hcut hn
      | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  rcases hp with ⟨t, ht, ho⟩ | hv
  · exact Or.inr ⟨t, ht, pickOut_of_force hc ho⟩
  · exact Or.inl hv

end Sets

end Lemma.Link.QueryLists
