module

public import Proofs.Query.RustSearchAt
public import Proofs.Query.AStepErrRead

/-! **The error of a search** (`SearchAt`): every place that `search` reports, the first and those
that go to `more`, is asked for by the rule of the place (`AskErr`).

A leaf of the search that misses a place `q` is a node whose step reads `q` first among the places
its memo lacks; the places before `q` hold witnesses of places fixed or given (`miss_step`). A
witness need not be an outcome of its place (a final violation stands for every final violation), so
the step is moved to a memo of outcomes of the world:

- at a searched rule by `step_cov` (`errRead_of_wit`): over the memo that holds an outcome of the
  class of each witness at the places before `q` and the memo of the leaf elsewhere, which keeps the
  values and the `present` violations, a supplied value is read by the same places
  (`readsSup_hold`);
- where the places before `q` hold values, a witness is itself an outcome of its place
  (`errRead_of_val`).

Then `q` is below the place (`below_of_errRead`), and `SearchPost` gives `AskErr`
(`SearchAt.askErr`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.WorldEnsure (AskErr Asks Below wanted_of_errRead)
open Classical

/-! ## A step read at the position `k` -/

theorem mem_take_getElem? {rs : List Place} {k : Nat} {ρ : Place} (h : ρ ∈ rs.take k) :
    ∃ j < k, rs[j]? = some ρ := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_take] at hj
  refine ⟨j, by omega, ?_⟩
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [List.getElem_take] at he
  rw [he]

theorem getElem?_mem_take {rs : List Place} {k j : Nat} {ρ : Place} (hj : j < k)
    (h : rs[j]? = some ρ) : ρ ∈ rs.take k := by
  have hl : j < rs.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.mem_iff_getElem]
  refine ⟨j, by simp; omega, ?_⟩
  simp only [List.getElem_take]
  exact Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans h)

/-- A step that reads `σ` first is an error read. -/
theorem errRead_head {w : Late.World} {ps : List Place} {π σ : Place} {M : Memo} {rs : List Place}
    {o : Outcome} (hs : Step w.ctx M π rs o) (h0 : rs[0]? = some σ) (ht : ThroughOk w π σ) : AStepErrRead w ps π σ :=
  ⟨M, rs, o, 0, hs, h0, ht, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-- The first place missing is read after places that the memo has. -/
theorem firstMissing_prefix {M : Memo} {q : Place} : ∀ {pre : List Place},
    firstMissing M pre = some q →
      ∃ k : Nat, pre[k]? = some q ∧ ∀ j < k, ∀ r, pre[j]? = some r → M r ≠ none
  | [], h => by simp [firstMissing] at h
  | r :: pre, h => by
    simp only [firstMissing] at h
    by_cases hr0 : M r = none
    · simp only [hr0, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨0, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · simp only [hr0, ↓reduceIte] at h
      obtain ⟨k, hk, hpre⟩ := firstMissing_prefix h
      refine ⟨k + 1, by simpa using hk, fun j hj r' hr' => ?_⟩
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr'
        subst hr'
        exact hr0
      · exact hpre j (by omega) r' (by simpa using hr')

/-! ## From witnesses to outcomes -/

/-- **The step of a searched rule over witnesses, moved to outcomes of the world**: at the places
before `q` an outcome of the class of each witness (`real_memo`), the memo of the step elsewhere; the
step reads the same places (`step_cov`, with `readsSup_hold` for a supplied value). -/
theorem errRead_of_wit {w : Late.World} {A : Annotations} (H : TS.Hyp w A)
    {R : Place → ARec} {ps : List Place} {π q : Place} (hk : Searched π.expr)
    (hA : ∀ ρ ∈ ps, Late.ARec.Rep w ρ (R ρ)) {M' : Memo} {rs : List Place} {o : Outcome} {k : Nat}
    (hs : Step w.ctx M' π rs o) (hq : rs[k]? = some q) (ht : ThroughOk w π q)
    (hpre : ∀ j < k, ∀ r, rs[j]? = some r → r ∈ ps ∧
      ∀ x, M' r = some x → x ∈ witnesses w.ctx r (R r).rep (modeOf π.expr)) :
    AStepErrRead w ps π q := by
  have hW : WitMemo w.ctx R (modeOf π.expr) (rs.take k) M' := fun ρ hρ x hx => by
    obtain ⟨j, hj, hr⟩ := mem_take_getElem? hρ
    exact (hpre j hj ρ hr).2 x hx
  have hA' : ∀ ρ ∈ rs.take k, Late.ARec.Rep w ρ (R ρ) := fun ρ hρ => by
    obtain ⟨j, hj, hr⟩ := mem_take_getElem? hρ
    exact hA ρ (hpre j hj ρ hr).1
  obtain ⟨M0, hV0, hC0, hK0⟩ := real_memo w.ctx R _ hW hA'
  let M : Memo := fun ρ => if ρ ∈ rs.take k then M0 ρ else M' ρ
  have hC : MCov (modeOf π.expr) M' M rs := by
    intro ρ hρ x hx
    by_cases hp : ρ ∈ rs.take k
    · simp only [M, hp, ↓reduceIte]
      exact hC0 ρ hp x hx
    · simp only [M, hp, ↓reduceIte]
      exact ⟨x, hx, WCov.same, fun _ _ _ => rfl⟩
  have hK : MHold M' M rs := by
    intro ρ hρ x hx hv
    by_cases hp : ρ ∈ rs.take k
    · simp only [M, hp, ↓reduceIte]
      exact hK0 ρ hp x hx hv
    · simp only [M, hp, ↓reduceIte]
      exact hx
  obtain ⟨o', hs', -⟩ := step_cov hs hk (fun {Φ l fb Tm rv o} hπ _ hR => by
    subst hπ
    exact readsSup_hold H hC hK rfl hR (fun ρ hρ => hρ)) hC
  refine ⟨M, rs, o', k, hs', hq, ht, fun j hj r hr => ⟨(hpre j hj r hr).1, fun o'' hM => ?_⟩⟩
  have hp := getElem?_mem_take hj hr
  simp only [M, hp, ↓reduceIte] at hM
  exact hV0 r hp o'' hM

/-- **A step over witnesses that are values before `q`** is an error read: a witness that is a
value is an outcome of its place (`real_of_witness`). -/
theorem errRead_of_val {w : Late.World} {R : Place → ARec} {ps : List Place} {m : Mode} {π q : Place}
    (hA : ∀ ρ ∈ ps, Late.ARec.Rep w ρ (R ρ)) {M : Memo} {rs : List Place} {o : Outcome} {k : Nat}
    (hs : Step w.ctx M π rs o) (hq : rs[k]? = some q) (ht : ThroughOk w π q)
    (hpre : ∀ j < k, ∀ r, rs[j]? = some r → r ∈ ps ∧
      ∀ x, M r = some x → x ∈ witnesses w.ctx r (R r).rep m)
    (hval : ∀ j < k, ∀ r, rs[j]? = some r → ∃ v, M r = some (.val v)) :
    AStepErrRead w ps π q := by
  refine ⟨M, rs, o, k, hs, hq, ht, fun j hj r hr => ⟨(hpre j hj r hr).1, fun x hx => ?_⟩⟩
  obtain ⟨v, hv⟩ := hval j hj r hr
  rw [hv] at hx
  cases hx
  obtain ⟨y, hy, -, he⟩ := real_of_witness (hA r (hpre j hj r hr).1) w.ctx m
    ((hpre j hj r hr).2 _ hv)
  rw [he (Or.inl ⟨v, rfl⟩)] at hy
  exact hy

/-! ## The error of a search -/

namespace SearchAt

variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {heap : eval.heap.Heap}
  {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
  {mode : eval.query.astep.Mode} {fixedR : List eval.outcome.Entry} {F : List Entry}

/-- **A leaf that misses a place is a step over witnesses**: it reads the place missing at the
position `k`, after places fixed or given that hold witnesses of their records. -/
theorem miss_step (P : SearchAt w A look heap ps R place π mode fixedR F) {q : Place}
    (h : Missed P.loop.K P.loop.Leaves q) :
    q ∉ ps ∧ ∃ (M : Memo) (rs : List Place) (o : Outcome) (k : Nat), ExtOf F M ∧ Step w.ctx M π rs o ∧
      rs[k]? = some q ∧ ∀ j < k, ∀ r, rs[j]? = some r → r ∈ F.map (·.place) ++ ps ∧
        ∀ x, M r = some x → x ∈ witnesses w.ctx r (R r).rep (modeOf' mode) := by
  obtain ⟨gs, ⟨hr, -⟩, hk⟩ := h
  obtain ⟨hS, hq⟩ := kindOf_miss hk
  obtain ⟨M, rs, o, hext, hs, hfm⟩ := stepRes_need hS (P.total gs hr)
  obtain ⟨hW, hdom⟩ := node_witF P.fix hr
  obtain ⟨k, hkq, hpre⟩ := firstMissing_prefix hfm
  refine ⟨hq, M, rs, o, k, extOf_prefix hext, hs, hkq, fun j hj r hr' => ?_⟩
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hpre j hj r hr')
  refine ⟨hdom r x hx, fun y hy => ?_⟩
  rw [hext _ _ hx] at hy
  cases hy
  exact hW r (hdom r x hx) x hx

/-- **The error of a search is the error of the rule** (`AskErr`), when every step over witnesses
that reads a place after places fixed or given is one over outcomes of the world. -/
theorem askErr (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hread : ∀ {M : Memo} {rs : List Place} {o : Outcome} {k : Nat} {q : Place},
      Step w.ctx M π rs o → rs[k]? = some q →
      (∀ j < k, ∀ r, rs[j]? = some r → r ∈ F.map (·.place) ++ ps ∧
        ∀ x, M r = some x → x ∈ witnesses w.ctx r (R r).rep (modeOf' mode)) →
      AStepErrRead w (F.map (·.place) ++ ps) π q)
    {more more' : alloc.vec.Vec eval.outcome.Place} {heap' : eval.heap.Heap}
    {e : eval.query.table.Halt} (h : SearchPost P.loop more (.Err e, heap', more')) :
    Kept look.ctx.program.exprs.nodes.val heap heap' ∧
      AskErr look.ctx.program.exprs.nodes.val w A ps π heap' more more' e := by
  refine ⟨h.1, ?_⟩
  cases e with
  | Stop s => exact h.2
  | Need q =>
    obtain ⟨-, σ, ms, tl, hq, hnd, hiff, hm, htl⟩ := h
    refine ⟨σ, ms, tl, hq, hm, htl, hnd, fun ρ hρ => ?_⟩
    obtain ⟨hn, M, rs, o, k, -, hs, hk, hpre⟩ := P.miss_step ((hiff ρ).mp hρ)
    exact ⟨hn, wanted_of_errRead P.env.fam P.good P.allGood (hread hs hk hpre)⟩

/-- The error of the search of a searched rule. -/
theorem askErr_searched (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hk : Searched π.expr) (hm : modeOf' mode = modeOf π.expr) (ht : ∀ q, ThroughOk w π q)
    {more more' : alloc.vec.Vec eval.outcome.Place} {heap' : eval.heap.Heap}
    {e : eval.query.table.Halt} (h : SearchPost P.loop more (.Err e, heap', more')) :
    Kept look.ctx.program.exprs.nodes.val heap heap' ∧
      AskErr look.ctx.program.exprs.nodes.val w A ps π heap' more more' e :=
  P.askErr (fun hs hq hpre => errRead_of_wit P.env.fam.hyp hk P.allRecs hs hq (ht _)
    (by rw [← hm]; exact hpre)) h

/-- The error of the search of a rule that reads a place only after values. -/
theorem askErr_values (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hval : ∀ {M : Memo} {rs : List Place} {o : Outcome} {k : Nat} {q : Place},
      Step w.ctx M π rs o → rs[k]? = some q → ∀ j < k, ∀ r, rs[j]? = some r →
        ∃ v, M r = some (.val v))
    (ht : ∀ {M : Memo} {rs : List Place} {o : Outcome} {k : Nat} {q : Place},
      Step w.ctx M π rs o → rs[k]? = some q → (∀ j < k, ∀ r, rs[j]? = some r →
        ∀ x, M r = some x → x ∈ witnesses w.ctx r (R r).rep (modeOf' mode)) → ThroughOk w π q)
    {more more' : alloc.vec.Vec eval.outcome.Place} {heap' : eval.heap.Heap}
    {e : eval.query.table.Halt} (h : SearchPost P.loop more (.Err e, heap', more')) :
    Kept look.ctx.program.exprs.nodes.val heap heap' ∧
      AskErr look.ctx.program.exprs.nodes.val w A ps π heap' more more' e :=
  P.askErr (fun hs hq hpre => errRead_of_val P.allRecs hs hq (ht hs hq fun j hj r hr => (hpre j hj r hr).2) hpre
    (hval hs hq)) h

end SearchAt

end Lemma.Link.QuerySearch
