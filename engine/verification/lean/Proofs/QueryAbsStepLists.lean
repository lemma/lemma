module

public import Proofs.QueryAbsStepSup
public import Proofs.QueryFamily

/-! The outcomes and the reads of
the list operators in the abstract step, against the world.

The list place `⟨Φ, l⟩` of a list operator is, by the record of the place:

- `Top`: no body operator has a run (`FamilyUnobserved.blocked`, `body_top`); `first`, `last`,
  `unique`, `index` and `lookup` are `Top` (`FamilyUnobserved.head`, `keys`, `lookup`), and a run
  passes the `present` source of the list on, reading the list only (`end_top`);
- one violation `y` (`hpin`): every list operator gives `y` and reads the list (`none_exact`);
- one list `v` (`hpin`):
  - `map` gives its list (`map_exact`);
  - `filter`, `sort`, `sum` and `product` are a strict operator over the element places
    (`elementwise_exact` and the four instances), so the fold lemmas of `QueryAbsStep` apply;
  - `first` and `last` give what forcing the end element gives (`end_exact`, `end_empty`);
  - `any` and `all` (`junction_outcomes`): the absorbing boolean exactly when a condition below
    `junctionReads` may be it, a `present` source exactly when every condition may be another
    outcome and one is `Top`, a violation exactly when every condition may be another outcome and
    one may be a violation, the other boolean exactly when every condition may be a value that is not
    the absorbing one (decided by `otherValue` when no condition is `Top`), and no other value;
  - `find` (`find_outcomes`): what forcing an element that may be found gives, a violation of a
    condition that every earlier one may let it read, and that nothing matches when every condition
    may be `false`.

A `lookup` of a `Top` table has a run that reads the table and the keys and passes the `present`
source of the table on (`lookup_top`). `unique` and `index` are not covered here. -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide

variable {w : Late.World}

/-! ## List operators -/

/-- The list that a list operator reads first. -/
def listOf? : Expr → Option Expr
  | .map l _ | .filter l _ | .sort l _ _ | .find l _ | .any l _ | .all l _ | .sum l _ _
  | .product l _ | .first l | .last l | .unique l | .index l => some l
  | _ => none

theorem listOp_notElement {Φ : Frame} {x l : Expr} (hx : listOf? x = some l) :
    ¬ (⟨Φ, x⟩ : Place).IsElement := by
  rintro ⟨k, hk, -⟩
  change x = _ at hk
  subst hk
  simp [listOf?] at hx

/-- A step of a list operator reads its list first; a list that is no value is the outcome. -/
theorem step_listOp {c : Ctx} {M : Memo} {Φ : Frame} {x l : Expr} {rs : List Place}
    {o : Outcome} (hx : listOf? x = some l) (hs : Step c M ⟨Φ, x⟩ rs o) :
    (∃ v rs', M ⟨Φ, l⟩ = some (.val v) ∧ rs = ⟨Φ, l⟩ :: rs') ∨
      (o.NoValue ∧ M ⟨Φ, l⟩ = some o ∧ rs = [⟨Φ, l⟩]) := by
  cases hs <;> simp only [listOf?, reduceCtorEq, Option.some.injEq] at hx <;> subst hx <;>
    first
    | exact Or.inl ⟨_, _, ‹_›, rfl⟩
    | exact Or.inr ⟨‹_›, ‹_›, rfl⟩

/-- A run of a list operator over a list place that may be a value, or the violation of the list,
read alone. -/
theorem listOp_inv {M : Memo} {Φ : Frame} {x l : Expr} {rs : List Place} {o : Outcome}
    (hx : listOf? x = some l) (hA : Late.AStep w M ⟨Φ, x⟩ rs o) (hV : Valid w M rs) :
    (∃ v, Late.MayOut w ⟨Φ, l⟩ (.val v)) ∨ (o.NoValue ∧ Late.MayOut w ⟨Φ, l⟩ o ∧ rs = [⟨Φ, l⟩]) := by
  cases hA with
  | step hs _ _ =>
    rcases step_listOp hx hs with ⟨v, rs', hl, rfl⟩ | ⟨hn, hl, rfl⟩
    · exact Or.inl ⟨v, hV _ List.mem_cons_self _ hl⟩
    · exact Or.inr ⟨hn, hV _ List.mem_cons_self _ hl, rfl⟩
  | supplied => simp [listOf?] at hx
  | openReads => simp [listOf?] at hx
  | member => simp [listOf?] at hx
  | head hl =>
    simp only [listOf?, Option.some.injEq] at hx
    subst hx
    exact Or.inl ⟨_, hl⟩
  | tail hl =>
    simp only [listOf?, Option.some.injEq] at hx
    subst hx
    exact Or.inl ⟨_, hl⟩
  | found hl =>
    simp only [listOf?, Option.some.injEq] at hx
    subst hx
    exact Or.inl ⟨_, hl⟩
  | keys hk hl =>
    rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    · simp only [listOf?, Option.some.injEq] at hx
      subst hx
      exact Or.inl ⟨_, hl⟩

/-- The step of a list operator over a list that is no value. -/
theorem step_none {c : Ctx} {M : Memo} {Φ : Frame} {x l : Expr} {y : Outcome}
    (hx : listOf? x = some l) (hM : M ⟨Φ, l⟩ = some y) (hy : y.NoValue) :
    Step c M ⟨Φ, x⟩ [⟨Φ, l⟩] y := by
  cases x <;> simp only [listOf?, reduceCtorEq, Option.some.injEq] at hx <;> subst hx <;>
    first
    | exact Step.mapNone hM hy
    | exact Step.filterNone hM hy
    | exact Step.sortNone hM hy
    | exact Step.findNone hM hy
    | exact Step.anyNone hM hy
    | exact Step.allNone hM hy
    | exact Step.sumNone hM hy
    | exact Step.productNone hM hy
    | exact Step.firstNone hM hy
    | exact Step.lastNone hM hy
    | exact Step.uniqueNone hM hy
    | exact Step.indexNone hM hy

/-- Every list operator that reads its list late reads it alone when the list has no value. -/
theorem short_none {Φ : Frame} {x l : Expr} {y : Outcome} (hx : listOf? x = some l)
    (hy : y.NoValue) : ∀ z, x.through? = some z → w.CutAt Φ z → Late.Short ⟨Φ, x⟩ z [⟨Φ, l⟩] y := by
  intro z hz _
  refine Late.Short.none (Or.inl ?_) hy
  cases x <;> simp_all [listOf?, Expr.through?]

/-- A place with one value is not read late. -/
theorem not_cutAt_of_pin (T : w.Tops) {Φ : Frame} {l : Expr} {v : Value}
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) : ¬ w.CutAt Φ l := by
  intro h
  obtain ⟨p, hp, hpp⟩ := T h.1 _ h.2
  exact present_noValue hpp v ((hpin p).mp hp)

theorem valid_nil (M : Memo) : Valid w M [] := fun r hr => by simp at hr

/-- **A list that is one violation**: every list operator gives the violation and reads the list
alone. -/
theorem none_exact {Φ : Frame} {x l : Expr} {y : Outcome} (hx : listOf? x = some l)
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = y) (hy : y.NoValue)
    (hch : ∀ l' b, x.bodyOp? = some (l', b) → ¬ w.Changes ⟨Φ, l'⟩) :
    (∀ o, (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ↔ o = y) ∧
    ∀ ρ, (∃ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔ ρ = ⟨Φ, l⟩ := by
  have run : Late.AStep w (setM (fun _ => none) ⟨Φ, l⟩ y) ⟨Φ, x⟩ [⟨Φ, l⟩] y ∧
      Valid w (setM (fun _ => none) ⟨Φ, l⟩ y) [⟨Φ, l⟩] :=
    ⟨Late.AStep.step (step_none hx (setM_at _ _ _) hy) (listOp_notElement hx) hch
      (short_none hx hy),
      valid_set (valid_nil _) ((hpin _).mpr rfl)⟩
  have inv : ∀ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o → Valid w M rs → o = y ∧ rs = [⟨Φ, l⟩] := by
    intro M rs o hA hV
    rcases listOp_inv hx hA hV with ⟨v, hv⟩ | ⟨-, ho, hrs⟩
    · exact absurd ((hpin _).mp hv) (hy v).symm
    · exact ⟨(hpin _).mp ho, hrs⟩
  refine ⟨fun o => ⟨fun ⟨M, rs, hA, hV⟩ => (inv M rs o hA hV).1, ?_⟩, fun ρ => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact ⟨_, _, run.1, run.2⟩
  · rintro ⟨M, rs, o, hA, hV, hρ⟩
    rw [(inv M rs o hA hV).2] at hρ
    exact List.mem_singleton.mp hρ
  · rintro rfl
    exact ⟨_, _, _, run.1, run.2, List.mem_singleton_self _⟩

/-! ## A list place that is `Top` -/

/-- **Blocked**: a body operator over a good list place that is `Top` has no run. -/
theorem body_top {A : Annotations} (F : FamilyUnobserved w A) {Φ : Frame} {e l b : Expr}
    (hb : e.bodyOp? = some (l, b)) (hg : Late.GoodP w A ⟨Φ, l⟩) (hm : Late.MayBePresent w ⟨Φ, l⟩) :
    ∀ M rs o, ¬ Late.AStep w M ⟨Φ, e⟩ rs o :=
  (F.blocked Φ e l b hb hg hm).2

/-- **An end of a `Top` list**: `first` and `last` of a list place that may have a `present` source
have a run that passes it on and reads the list alone; every run gives what an element may give,
reads the list and its elements, and the place may have a `present` source
(`FamilyUnobserved.head`). -/
theorem end_top {Φ : Frame} {x l : Expr} (hx : x = .first l ∨ x = .last l)
    (hm : Late.MayBePresent w ⟨Φ, l⟩) :
    ∃ M o, Late.AStep w M ⟨Φ, x⟩ [⟨Φ, l⟩] o ∧ Valid w M [⟨Φ, l⟩] ∧ o.HasPresent ∧
      Late.MayOut w ⟨Φ, l⟩ o := by
  obtain ⟨p, hp, hpp⟩ := hm
  have hlx : listOf? x = some l := by rcases hx with rfl | rfl <;> rfl
  refine ⟨setM (fun _ => none) ⟨Φ, l⟩ p, p, ?_, valid_set (valid_nil _) hp, hpp, hp⟩
  refine Late.AStep.step (step_none hlx (setM_at _ _ _) (present_noValue hpp)) (listOp_notElement hlx)
    ?_ (short_none hlx (present_noValue hpp))
  intro l' b' hb
  rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at hb

/-! ## A list place that is one list -/

theorem gets_congr {M M' : Memo} : ∀ {ps : List Place} {os : List Outcome}, Gets M ps os →
    (∀ r ∈ ps, M' r = M r) → Gets M' ps os
  | _, _, .nil, _ => .nil
  | _, _, .cons h hr, he =>
    .cons ((he _ List.mem_cons_self).trans h) (gets_congr hr fun r hr' => he r (List.mem_cons_of_mem _ hr'))

/-- A rule that reads its list `ρ`, pinned to `v`, and then the places `ps`, all of them, applying
`op` to their outcomes: its outcomes are those of `op` over the places, and
it reads the list and the places whenever it has one. -/
theorem pinned_iff {π ρ : Place} {ps : List Place} {v : Value} {op : List Outcome → Option Outcome}
    (hpin : ∀ o, Late.MayOut w ρ o ↔ o = .val v) (hρ : ρ ∉ ps)
    (hrun : ∀ M os o, M ρ = some (.val v) → Gets M ps os → op os = some o →
      Late.AStep w M π (ρ :: ps) o)
    (hinv : ∀ M rs o, Late.AStep w M π rs o → Valid w M rs →
      rs = ρ :: ps ∧ ∃ os, Gets M ps os ∧ op os = some o) :
    (∀ o, (∃ M rs, Late.AStep w M π rs o ∧ Valid w M rs) ↔ Out w ps op o) ∧
    ∀ r, (∃ M rs o, Late.AStep w M π rs o ∧ Valid w M rs ∧ r ∈ rs) ↔
      (∃ o, Out w ps op o) ∧ (r = ρ ∨ r ∈ ps) := by
  have run : ∀ o, Out w ps op o →
      ∃ M, Late.AStep w M π (ρ :: ps) o ∧ Valid w M (ρ :: ps) := by
    rintro o ⟨M, ⟨os, hg, hop⟩, hV⟩
    have hg' := gets_congr (M' := setM M ρ (.val v)) hg
      (fun r hr => setM_ne _ (fun h => hρ (h ▸ hr)))
    exact ⟨_, hrun _ os o (setM_at _ _ _) hg' hop, valid_set hV ((hpin _).mpr rfl)⟩
  refine ⟨fun o => ⟨?_, ?_⟩, fun r => ⟨?_, ?_⟩⟩
  · rintro ⟨M, rs, hA, hV⟩
    obtain ⟨rfl, hg⟩ := hinv M rs o hA hV
    exact ⟨M, hg, valid_tail hV⟩
  · intro ho
    obtain ⟨M, hA, hV⟩ := run o ho
    exact ⟨M, _, hA, hV⟩
  · rintro ⟨M, rs, o, hA, hV, hr⟩
    obtain ⟨rfl, hg⟩ := hinv M rs o hA hV
    exact ⟨⟨o, M, hg, valid_tail hV⟩, List.mem_cons.mp hr⟩
  · rintro ⟨⟨o, ho⟩, hr⟩
    obtain ⟨M, hA, hV⟩ := run o ho
    exact ⟨M, _, o, hA, hV, List.mem_cons.mpr hr⟩

section Pinned

variable {Φ : Frame} {l : Expr} {v : Value} {ts : List Thunk}

theorem pin_list {M : Memo} {rs : List Place} {v' : Value}
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hV : Valid w M (⟨Φ, l⟩ :: rs))
    (hl : M ⟨Φ, l⟩ = some (.val v')) : v' = v := by
  have := (hpin _).mp (hV _ List.mem_cons_self _ hl)
  cases this
  rfl

theorem pin_none {M : Memo} {rs : List Place} {o : Outcome}
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hV : Valid w M (⟨Φ, l⟩ :: rs))
    (hl : M ⟨Φ, l⟩ = some o) (hn : o.NoValue) : False :=
  hn v ((hpin _).mp (hV _ List.mem_cons_self _ hl))

/-- **`filter` over the one list `v` of its list place**: a strict operator over the conditions. -/
theorem filter_exact {cond : Expr} (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hv : v.asList? = some ts) (hch : ¬ w.Changes ⟨Φ, l⟩) :
    let ps := elementPlaces (.filter l cond) Φ ts cond
    let op := fun os => strict os (fun vs => some (.val (.list (keep ts vs))))
    (∀ o, (∃ M rs, Late.AStep w M ⟨Φ, .filter l cond⟩ rs o ∧ Valid w M rs) ↔
      Out w ps op o) ∧
    ∀ r, (∃ M rs o, Late.AStep w M ⟨Φ, .filter l cond⟩ rs o ∧ Valid w M rs ∧ r ∈ rs) ↔
      (∃ o, Out w ps op o) ∧ (r = ⟨Φ, l⟩ ∨ r ∈ ps) := by
  refine pinned_iff hpin (not_mem_elementPlaces _ _ _ _ _) ?_ ?_
  · intro M os o hM hg ho
    exact Late.AStep.step (Step.filter hM hv hg ho) (listOp_notElement rfl) (notChanges_of rfl hch)
  · intro M rs o hA hV
    cases hA with
    | step hs _ _ =>
      cases hs with
      | filter hl hv' hg ho =>
        cases pin_list hpin hV hl
        rw [hv] at hv'
        cases hv'
        exact ⟨rfl, _, hg, ho⟩
      | filterNone hl hn => exact (pin_none hpin hV hl hn).elim
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-- **`sort` over the one list `v` of its list place**: a strict operator over the keys. -/
theorem sort_exact {key : Expr} {dir : Direction} (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hv : v.asList? = some ts) (hch : ¬ w.Changes ⟨Φ, l⟩) :
    let ps := elementPlaces (.sort l key dir) Φ ts key
    let op := fun os => strict os (fun vs => some (.val (.list (sortThunks (dir == .desc) ts vs))))
    (∀ o, (∃ M rs, Late.AStep w M ⟨Φ, .sort l key dir⟩ rs o ∧ Valid w M rs) ↔
      Out w ps op o) ∧
    ∀ r, (∃ M rs o, Late.AStep w M ⟨Φ, .sort l key dir⟩ rs o ∧ Valid w M rs ∧ r ∈ rs) ↔
      (∃ o, Out w ps op o) ∧ (r = ⟨Φ, l⟩ ∨ r ∈ ps) := by
  refine pinned_iff hpin (not_mem_elementPlaces _ _ _ _ _) ?_ ?_
  · intro M os o hM hg ho
    exact Late.AStep.step (Step.sort hM hv hg ho) (listOp_notElement rfl) (notChanges_of rfl hch)
  · intro M rs o hA hV
    cases hA with
    | step hs _ _ =>
      cases hs with
      | sort hl hv' hg ho =>
        cases pin_list hpin hV hl
        rw [hv] at hv'
        cases hv'
        exact ⟨rfl, _, hg, ho⟩
      | sortNone hl hn => exact (pin_none hpin hV hl hn).elim
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-- **`sum` over the one list `v` of its list place**: a strict operator over the bodies. -/
theorem sum_exact {body : Expr} {ty : Elem} (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hv : v.asList? = some ts) (hch : ¬ w.Changes ⟨Φ, l⟩) :
    let ps := elementPlaces (.sum l body ty) Φ ts body
    let op := fun os => strict os (sumOut w.ctx Φ ty)
    (∀ o, (∃ M rs, Late.AStep w M ⟨Φ, .sum l body ty⟩ rs o ∧ Valid w M rs) ↔
      Out w ps op o) ∧
    ∀ r, (∃ M rs o, Late.AStep w M ⟨Φ, .sum l body ty⟩ rs o ∧ Valid w M rs ∧ r ∈ rs) ↔
      (∃ o, Out w ps op o) ∧ (r = ⟨Φ, l⟩ ∨ r ∈ ps) := by
  refine pinned_iff hpin (not_mem_elementPlaces _ _ _ _ _) ?_ ?_
  · intro M os o hM hg ho
    exact Late.AStep.step (Step.sum hM hv hg ho) (listOp_notElement rfl) (notChanges_of rfl hch)
  · intro M rs o hA hV
    cases hA with
    | step hs _ _ =>
      cases hs with
      | sum hl hv' hg ho =>
        cases pin_list hpin hV hl
        rw [hv] at hv'
        cases hv'
        exact ⟨rfl, _, hg, ho⟩
      | sumNone hl hn => exact (pin_none hpin hV hl hn).elim
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-- **`product` over the one list `v` of its list place**: a strict operator over the bodies. -/
theorem product_exact {body : Expr} (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hv : v.asList? = some ts) (hch : ¬ w.Changes ⟨Φ, l⟩) :
    let ps := elementPlaces (.product l body) Φ ts body
    let op := fun os => strict os (productOut w.ctx Φ)
    (∀ o, (∃ M rs, Late.AStep w M ⟨Φ, .product l body⟩ rs o ∧ Valid w M rs) ↔
      Out w ps op o) ∧
    ∀ r, (∃ M rs o, Late.AStep w M ⟨Φ, .product l body⟩ rs o ∧ Valid w M rs ∧ r ∈ rs) ↔
      (∃ o, Out w ps op o) ∧ (r = ⟨Φ, l⟩ ∨ r ∈ ps) := by
  refine pinned_iff hpin (not_mem_elementPlaces _ _ _ _ _) ?_ ?_
  · intro M os o hM hg ho
    exact Late.AStep.step (Step.product hM hv hg ho) (listOp_notElement rfl) (notChanges_of rfl hch)
  · intro M rs o hA hV
    cases hA with
    | step hs _ _ =>
      cases hs with
      | product hl hv' hg ho =>
        cases pin_list hpin hV hl
        rw [hv] at hv'
        cases hv'
        exact ⟨rfl, _, hg, ho⟩
      | productNone hl hn => exact (pin_none hpin hV hl hn).elim
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-- **`map` over the one list `v` of its list place**: the list of its bodies, read from the list
alone. -/
theorem map_exact {body : Expr} (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hv : v.asList? = some ts) (hch : ¬ w.Changes ⟨Φ, l⟩) :
    let m : Outcome :=
      .val (.list (ts.mapIdx fun j t => Thunk.pending body (Φ.extend (.map l body) t (j + 1))))
    (∀ o, (∃ M rs, Late.AStep w M ⟨Φ, .map l body⟩ rs o ∧ Valid w M rs) ↔
      o = m) ∧
    ∀ r, (∃ M rs o, Late.AStep w M ⟨Φ, .map l body⟩ rs o ∧ Valid w M rs ∧ r ∈ rs) ↔
      r = ⟨Φ, l⟩ := by
  intro m
  have inv : ∀ M rs o, Late.AStep w M ⟨Φ, .map l body⟩ rs o → Valid w M rs →
      o = m ∧ rs = [⟨Φ, l⟩] := by
    intro M rs o hA hV
    cases hA with
    | step hs _ _ =>
      cases hs with
      | map hl hv' =>
        cases pin_list hpin hV hl
        rw [hv] at hv'
        cases hv'
        exact ⟨rfl, rfl⟩
      | mapNone hl hn => exact (pin_none hpin hV hl hn).elim
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  have run :
      Late.AStep w (setM (fun _ => none) ⟨Φ, l⟩ (.val v)) ⟨Φ, .map l body⟩ [⟨Φ, l⟩] m ∧
        Valid w (setM (fun _ => none) ⟨Φ, l⟩ (.val v)) [⟨Φ, l⟩] :=
    ⟨Late.AStep.step (Step.map (setM_at _ _ _) hv) (listOp_notElement rfl) (notChanges_of rfl hch),
      valid_set (valid_nil _) ((hpin _).mpr rfl)⟩
  refine ⟨fun o => ⟨fun ⟨M, rs, hA, hV⟩ => ?_, ?_⟩, fun r => ⟨?_, ?_⟩⟩
  · exact (inv M rs o hA hV).1
  · rintro rfl
    exact ⟨_, _, run.1, run.2⟩
  · rintro ⟨M, rs, o, hA, hV, hr⟩
    obtain ⟨-, rfl⟩ := inv M rs o hA hV
    exact List.mem_singleton.mp hr
  · rintro rfl
    exact ⟨_, _, _, run.1, run.2, List.mem_singleton_self _⟩

/-- A thunk forced to an outcome of the world, by a memo whose every entry is an outcome of the
world. -/
theorem force_run {t : Thunk} {o : Outcome} (h : Late.ForceOut w t o) :
    ∃ M, Forces M t t.reads o ∧ ∀ r x, M r = some x → Late.MayOut w r x := by
  cases h with
  | ready => exact ⟨fun _ => none, .ready, fun _ _ hx => by cases hx⟩
  | @pending e Ψ o hm =>
    refine ⟨setM (fun _ => none) ⟨Ψ, e⟩ o, .pending (setM_at _ _ _), ?_⟩
    intro r x hx
    by_cases hr : r = ⟨Ψ, e⟩
    · subst hr
      rw [setM_at] at hx
      cases hx
      exact hm
    · rw [setM_ne _ hr] at hx
      cases hx

/-- An end element of a list read: what forcing it gives, and its reads after the list. -/
theorem end_iff {x : Expr} {t : Thunk}
    (hrun : ∀ M o, Forces M t t.reads o → Late.AStep w M ⟨Φ, x⟩ (⟨Φ, l⟩ :: t.reads) o)
    (hinv : ∀ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o → Valid w M rs →
      ∃ rt, Forces M t rt o ∧ rs = ⟨Φ, l⟩ :: rt) :
    (∀ o, (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ↔ Late.ForceOut w t o) ∧
    ∀ r, (∃ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ r ∈ rs) ↔
      (∃ o, Late.ForceOut w t o) ∧ (r = ⟨Φ, l⟩ ∨ r ∈ t.reads) := by
  have run : ∀ o, Late.ForceOut w t o → ∃ M, Late.AStep w M ⟨Φ, x⟩ (⟨Φ, l⟩ :: t.reads) o ∧
      Valid w M (⟨Φ, l⟩ :: t.reads) := by
    intro o ho
    obtain ⟨M, hF, hM⟩ := force_run ho
    exact ⟨M, hrun M o hF, fun r _ y hy => hM r y hy⟩
  refine ⟨fun o => ⟨?_, ?_⟩, fun r => ⟨?_, ?_⟩⟩
  · rintro ⟨M, rs, hA, hV⟩
    obtain ⟨rt, hF, rfl⟩ := hinv M rs o hA hV
    exact forceOut_of_forces hF (valid_tail hV)
  · intro ho
    obtain ⟨M, hA, hV⟩ := run o ho
    exact ⟨M, _, hA, hV⟩
  · rintro ⟨M, rs, o, hA, hV, hr⟩
    obtain ⟨rt, hF, rfl⟩ := hinv M rs o hA hV
    refine ⟨⟨o, forceOut_of_forces hF (valid_tail hV)⟩, ?_⟩
    rw [← forces_reads hF]
    exact List.mem_cons.mp hr
  · rintro ⟨⟨o, ho⟩, hr⟩
    obtain ⟨M, hA, hV⟩ := run o ho
    exact ⟨M, _, o, hA, hV, List.mem_cons.mpr hr⟩

/-- **`first` of the one list `v` of its list place, not empty**: what forcing its first element
gives (`AStep.head`, every outcome of the element's place), read after the list. -/
theorem first_exact {t : Thunk} {ts' : List Thunk} (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hcut : ¬ w.CutAt Φ l)
    (hv : v.asList? = some (t :: ts')) :
    (∀ o, (∃ M rs, Late.AStep w M ⟨Φ, .first l⟩ rs o ∧ Valid w M rs) ↔ Late.ForceOut w t o) ∧
    ∀ r, (∃ M rs o, Late.AStep w M ⟨Φ, .first l⟩ rs o ∧ Valid w M rs ∧ r ∈ rs) ↔
      (∃ o, Late.ForceOut w t o) ∧ (r = ⟨Φ, l⟩ ∨ r ∈ t.reads) := by
  refine end_iff (fun M o hF => Late.AStep.head ((hpin _).mpr rfl) hv hF) ?_
  intro M rs o hA hV
  cases hA with
  | step hs _ _ =>
    cases hs with
    | first hl hv' hF =>
      cases pin_list hpin hV hl
      rw [hv] at hv'
      cases hv'
      exact ⟨_, hF, rfl⟩
    | firstEmpty hl hv' =>
      cases pin_list hpin hV hl
      rw [hv] at hv'
      cases hv'
    | firstNone hl hn => exact (pin_none hpin hV hl hn).elim
  | head hl hv' hF =>
    cases (hpin _).mp hl
    rw [hv] at hv'
    cases hv'
    exact ⟨_, hF, rfl⟩
  | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-- **`last` of the one list `v` of its list place, not empty**: as `first_exact`, of its last
element. -/
theorem last_exact {t : Thunk} (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hcut : ¬ w.CutAt Φ l)
    (hv : v.asList? = some ts) (ht : ts.getLast? = some t) :
    (∀ o, (∃ M rs, Late.AStep w M ⟨Φ, .last l⟩ rs o ∧ Valid w M rs) ↔ Late.ForceOut w t o) ∧
    ∀ r, (∃ M rs o, Late.AStep w M ⟨Φ, .last l⟩ rs o ∧ Valid w M rs ∧ r ∈ rs) ↔
      (∃ o, Late.ForceOut w t o) ∧ (r = ⟨Φ, l⟩ ∨ r ∈ t.reads) := by
  refine end_iff (fun M o hF => Late.AStep.tail ((hpin _).mpr rfl) hv ht hF) ?_
  intro M rs o hA hV
  cases hA with
  | step hs _ _ =>
    cases hs with
    | last hl hv' ht' hF =>
      cases pin_list hpin hV hl
      rw [hv] at hv'
      cases hv'
      rw [ht] at ht'
      cases ht'
      exact ⟨_, hF, rfl⟩
    | lastEmpty hl hv' =>
      cases pin_list hpin hV hl
      rw [hv] at hv'
      cases hv'
      simp at ht
    | lastNone hl hn => exact (pin_none hpin hV hl hn).elim
  | tail hl hv' ht' hF =>
    cases (hpin _).mp hl
    rw [hv] at hv'
    cases hv'
    rw [ht] at ht'
    cases ht'
    exact ⟨_, hF, rfl⟩
  | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-- **An end of the one list `v` of its list place, empty**: the violation that the list is not
empty, read from the list alone. -/
theorem end_empty {x : Expr} (hx : x = .first l ∨ x = .last l)
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some []) :
    (∀ o, (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ↔
      o = w.ctx.raise Φ .listNotEmpty) ∧
    ∀ r, (∃ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ r ∈ rs) ↔ r = ⟨Φ, l⟩ := by
  have hn : (w.ctx.raise Φ .listNotEmpty).NoValue := by
    intro v h
    simp [Ctx.raise] at h
  have inv : ∀ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o → Valid w M rs →
      o = w.ctx.raise Φ .listNotEmpty ∧ rs = [⟨Φ, l⟩] := by
    intro M rs o hA hV
    rcases hx with rfl | rfl
    · cases hA with
      | step hs _ _ =>
        cases hs with
        | first hl hv' =>
          cases pin_list hpin hV hl
          rw [hv] at hv'
          cases hv'
        | firstEmpty => exact ⟨rfl, rfl⟩
        | firstNone hl hn => exact (pin_none hpin hV hl hn).elim
      | head hl hv' =>
        cases (hpin _).mp hl
        rw [hv] at hv'
        cases hv'
      | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
    · cases hA with
      | step hs _ _ =>
        cases hs with
        | last hl hv' ht =>
          cases pin_list hpin hV hl
          rw [hv] at hv'
          cases hv'
          simp at ht
        | lastEmpty => exact ⟨rfl, rfl⟩
        | lastNone hl hn => exact (pin_none hpin hV hl hn).elim
      | tail hl hv' ht =>
        cases (hpin _).mp hl
        rw [hv] at hv'
        cases hv'
        simp at ht
      | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  have run : Late.AStep w (setM (fun _ => none) ⟨Φ, l⟩ (.val v)) ⟨Φ, x⟩ [⟨Φ, l⟩]
      (w.ctx.raise Φ .listNotEmpty) := by
    have hlx : listOf? x = some l := by rcases hx with rfl | rfl <;> rfl
    refine Late.AStep.step ?_ (listOp_notElement hlx) ?_ (short_none hlx hn)
    · rcases hx with rfl | rfl
      · exact Step.firstEmpty (setM_at _ _ _) hv
      · exact Step.lastEmpty (setM_at _ _ _) hv
    · intro l' b' hb
      rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at hb
  have hV : Valid w (setM (fun _ => none) ⟨Φ, l⟩ (.val v)) [⟨Φ, l⟩] :=
    valid_set (valid_nil _) ((hpin _).mpr rfl)
  refine ⟨fun o => ⟨fun ⟨M, rs, hA, hV'⟩ => (inv M rs o hA hV').1, ?_⟩, fun r => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact ⟨_, _, run, hV⟩
  · rintro ⟨M, rs, o, hA, hV', hr⟩
    rw [(inv M rs o hA hV').2] at hr
    exact List.mem_singleton.mp hr
  · rintro rfl
    exact ⟨_, _, _, run, hV, List.mem_singleton_self _⟩

end Pinned

/-! ## `any` and `all` -/

/-- The rep may be a value that is not the boolean `b` (`may_other_value` of `astep/lists.rs`);
exact when the rep is not `Top`. -/
def otherValue (b : Bool) : ARep → Bool
  | .top _ => true
  | .single (.bool x) => x != b
  | .single _ => true
  | .plain _ p => !p.isEmpty

theorem rep_otherValue {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) (hnt : ∀ p, a.rep ≠ .top p)
    (b : Bool) : otherValue b a.rep = true ↔
      ∃ v, Late.MayOut w ρ (.val v) ∧ (Outcome.val v).IsBool b = false := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · exact absurd hr (hnt p)
  · have hs := (h.single r hr).2
    constructor
    · intro hm
      refine ⟨r, (hs _).mpr rfl, ?_⟩
      cases r with
      | bool x =>
        simp only [otherValue, bne_iff_ne, ne_eq] at hm
        simp [Outcome.IsBool, hm]
      | _ => rfl
    · rintro ⟨v, ho, hb⟩
      have := (hs _).mp ho
      simp only [Outcome.val.injEq] at this
      subst this
      cases v with
      | bool x =>
        simp only [Outcome.IsBool, beq_eq_false_iff_ne, ne_eq] at hb
        simp [otherValue, hb]
      | _ => rfl
  · simp only [otherValue, Bool.not_eq_true']
    constructor
    · intro hp
      obtain ⟨v, ho, hv⟩ := rep_plain_parts h hr hp
      exact ⟨v, ho, rigid_isBool hv b⟩
    · rintro ⟨v, ho, -⟩
      exact rep_plain_value h hr ho

section Junction

variable {b : Bool}

/-- A run of a junction over a memo of a function, none of whose outcomes is the absorbing
boolean, reads every place. -/
theorem gj_full (ch : Place → Outcome) : ∀ ps : List Place, (∀ ρ ∈ ps, (ch ρ).IsBool b = false) →
    GetJunction (fun r => some (ch r)) b ps ps (ps.map ch)
  | [], _ => .nil
  | _ :: ps, h =>
    .next rfl (h _ List.mem_cons_self) (gj_full ch ps fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- A run whose outcomes have no absorbing boolean reads every place. -/
theorem gj_noHit {M : Memo} : ∀ {ps rs : List Place} {os : List Outcome},
    GetJunction M b ps rs os → os.any (Outcome.IsBool b) = false → rs = ps ∧ Gets M ps os
  | _, _, _, .nil, _ => ⟨rfl, .nil⟩
  | _, _, _, .hit _ hd, h => by simp [hd] at h
  | _, _, _, .next hm hd hr, h => by
    simp only [List.any_cons, hd, Bool.false_or] at h
    obtain ⟨rfl, hg⟩ := gj_noHit hr h
    exact ⟨rfl, .cons hm hg⟩

theorem gets_out {M : Memo} : ∀ {ps : List Place} {os : List Outcome}, Gets M ps os →
    Valid w M ps → ∀ x ∈ os, ∃ ρ ∈ ps, Late.MayOut w ρ x
  | _, _, .nil, _, _, hx => by simp at hx
  | _, _, .cons hm hr, hV, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hV _ List.mem_cons_self _ hm⟩
    · obtain ⟨ρ, hρ, ho⟩ := gets_out hr (valid_tail hV) x hx
      exact ⟨ρ, List.mem_cons_of_mem _ hρ, ho⟩

theorem gets_at {M : Memo} : ∀ {ps : List Place} {os : List Outcome}, Gets M ps os →
    ∀ ρ ∈ ps, ∃ x ∈ os, M ρ = some x
  | _, _, .nil, _, hρ => by simp at hρ
  | _, _, .cons hm hr, ρ, hρ => by
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact ⟨_, List.mem_cons_self, hm⟩
    · obtain ⟨x, hx, hm'⟩ := gets_at hr ρ hρ
      exact ⟨x, List.mem_cons_of_mem _ hx, hm'⟩

theorem junctionCompletes_of_reads : ∀ {rs : List ARep}, 0 < junctionReads b rs →
    junctionCompletes b rs = true
  | [], h => by simp [junctionReads] at h
  | r :: rs, h => by
    by_contra hc
    simp [junctionReads, hc] at h

/-- The outcomes that a junction over the places `ps` may give, over outcomes of the world. -/
def JOut (w : Late.World) (b : Bool) (ps : List Place) (o : Outcome) : Prop :=
  ∃ M rs os, GetJunction M b ps rs os ∧ Valid w M rs ∧ junction b os = some o

theorem junction_bool_iff (os : List Outcome) :
    junction b os = some (.val (.bool b)) ↔ os.any (Outcome.IsBool b) = true := by
  unfold junction
  by_cases h1 : os.any (Outcome.IsBool b) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, iff_false]
    by_cases h2 : os.all Outcome.IsVal = true
    · simp only [h2, ↓reduceIte, Option.some.injEq, Outcome.val.injEq, Value.bool.injEq]
      cases b <;> simp
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨o', ho', hon', -⟩ := combined_some h2
      rw [ho']
      intro h
      cases h
      exact hon' _ rfl

/-- The outcomes of a junction that reads every place and has no absorbing boolean. -/
theorem junction_noHit {os : List Outcome} {o : Outcome} (ho : junction b os = some o)
    (hn : o ≠ .val (.bool b)) : os.any (Outcome.IsBool b) = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  exact hn (Option.some.inj (ho.symm.trans ((junction_bool_iff os).mpr h)))

/-- **The absorbing boolean**: a junction over distinct places with exact reps may be the absorbing
boolean exactly when a condition it may read (below `junctionReads`) may be it. -/
theorem hit_iff (b : Bool) : ∀ {ps : List Place} {ars : List ARec}, ps.Nodup →
    List.Forall₂ (Late.ARec.Rep w) ps ars →
    (JOut w b ps (.val (.bool b)) ↔
      ∃ k a, k < junctionReads b (ars.map (·.rep)) ∧ ars[k]? = some a ∧ a.rep.mayBool b = true)
  | [], [], _, .nil => by
    constructor
    · rintro ⟨M, rs, os, hj, -, ho⟩
      cases hj
      simp [junction] at ho
    · rintro ⟨k, a, hk, -⟩
      simp [junctionReads] at hk
  | ρ :: ps, a :: ars, hnd, .cons ha hr => by
    have hρ : ρ ∉ ps := (List.nodup_cons.mp hnd).1
    have ih := hit_iff b (List.nodup_cons.mp hnd).2 hr
    simp only [List.map_cons]
    constructor
    · rintro ⟨M, rs, os, hj, hv, ho⟩
      have hany := (junction_bool_iff os).mp ho
      cases hj with
      | hit h hd =>
        have hb := (rep_mayBool ha b).mpr (by
          rw [← isBool_true hd]
          exact hv ρ List.mem_cons_self _ h)
        have hc : junctionCompletes b (a.rep :: ars.map (·.rep)) = true := by
          simp [junctionCompletes, hb]
        refine ⟨0, a, ?_, rfl, hb⟩
        simp only [junctionReads, hc, ↓reduceIte]
        omega
      | next h hd hj' =>
        simp only [List.any_cons, hd, Bool.false_or] at hany
        obtain ⟨k, a', hk, hka, hmb⟩ :=
          ih.mp ⟨M, _, _, hj', valid_tail hv, (junction_bool_iff _).mpr hany⟩
        have hn := (rep_mayNot ha b).mpr ⟨_, hv ρ List.mem_cons_self _ h, hd⟩
        have hc : junctionCompletes b (a.rep :: ars.map (·.rep)) = true := by
          simp [junctionCompletes, hn, junctionCompletes_of_reads (b := b) (rs := ars.map (·.rep)) (by omega)]
        refine ⟨k + 1, a', ?_, by simpa using hka, hmb⟩
        simp only [junctionReads, hc, hn, ↓reduceIte]
        omega
    · rintro ⟨k, a', hk, hka, hmb⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hka
        subst hka
        refine ⟨setM (fun _ => none) ρ (.val (.bool b)), [ρ], [.val (.bool b)],
          .hit (setM_at _ _ _) (by simp [Outcome.IsBool]), ?_, by simp [junction, Outcome.IsBool]⟩
        exact valid_set (valid_nil _) ((rep_mayBool ha b).mp hmb)
      | succ k =>
        unfold junctionReads at hk
        split_ifs at hk with h1 h2
        · obtain ⟨M, rs, os, hj, hv, ho⟩ := ih.mpr ⟨k, a', by omega, by simpa using hka, hmb⟩
          obtain ⟨o, hoo, hob⟩ := (rep_mayNot ha b).mp h2
          refine ⟨setM M ρ o, ρ :: rs, o :: os,
            .next (setM_at _ _ _) hob (gj_congr hj fun r hr' => setM_ne o (fun h => hρ (h ▸ hr'))),
            valid_set hv hoo, ?_⟩
          rw [junction_bool_iff] at ho ⊢
          simp [ho]
        · omega
        · omega

/-- The full runs of a junction: every place read, each with an outcome that is not the absorbing
boolean. -/
theorem full_iff {ps : List Place} {o : Outcome} (hn : o ≠ .val (.bool b)) :
    JOut w b ps o ↔ ∃ ch : Place → Outcome, (∀ ρ ∈ ps, Late.MayOut w ρ (ch ρ) ∧
      (ch ρ).IsBool b = false) ∧ junction b (ps.map ch) = some o := by
  constructor
  · rintro ⟨M, rs, os, hj, hv, ho⟩
    have hany := junction_noHit ho hn
    obtain ⟨rfl, hg⟩ := gj_noHit hj hany
    let ch : Place → Outcome := fun r => (M r).getD o
    have hmap : rs.map ch = os := by
      have key : ∀ {ps : List Place} {os : List Outcome}, Gets M ps os → ps.map ch = os := by
        intro ps os h
        induction h with
        | nil => rfl
        | cons hm _ ih => simp [ch, hm, ih]
      exact key hg
    refine ⟨ch, fun ρ hρ => ?_, by rw [hmap]; exact ho⟩
    obtain ⟨x, hx, hm⟩ := gets_at hg ρ hρ
    have hc : ch ρ = x := by simp [ch, hm]
    rw [hc]
    refine ⟨hv ρ hρ x hm, ?_⟩
    have := List.any_eq_false.mp hany x hx
    simpa using this
  · rintro ⟨ch, hch, ho⟩
    exact ⟨_, _, _, gj_full ch ps (fun ρ hρ => (hch ρ hρ).2),
      valid_fun (fun ρ hρ => (hch ρ hρ).1), ho⟩

theorem junction_full {os : List Outcome} (h : os.any (Outcome.IsBool b) = false) :
    junction b os = if os.all Outcome.IsVal then some (.val (.bool (!b))) else Outcome.combined os := by
  unfold junction
  simp [h]

theorem not_bool_noValue {o : Outcome} (h : o.NoValue) (b' : Bool) : o ≠ .val (.bool b') :=
  fun he => h _ he

theorem any_false_map {ps : List Place} {ch : Place → Outcome}
    (h : ∀ ρ ∈ ps, (ch ρ).IsBool b = false) : (ps.map ch).any (Outcome.IsBool b) = false := by
  rw [List.any_eq_false]
  intro x hx
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
  simp [h ρ hρ]

/-- A choice of an outcome per place that is not the absorbing boolean, `q` at `ρ₀`. -/
noncomputable def chWith (w : Late.World) (b : Bool) (ρ₀ : Place) (q : Outcome) (r : Place) : Outcome :=
  if r = ρ₀ then q else if h : ∃ x, Late.MayOut w r x ∧ x.IsBool b = false then h.choose else q

theorem chWith_spec {ps : List Place} {ρ₀ : Place} {q : Outcome}
    (hne : ∀ ρ ∈ ps, ∃ x, Late.MayOut w ρ x ∧ x.IsBool b = false) (hq : Late.MayOut w ρ₀ q)
    (hqb : q.IsBool b = false) :
    ∀ ρ ∈ ps, Late.MayOut w ρ (chWith w b ρ₀ q ρ) ∧ (chWith w b ρ₀ q ρ).IsBool b = false := by
  intro ρ hρ
  unfold chWith
  by_cases h1 : ρ = ρ₀
  · subst h1
    simp only [↓reduceIte]
    exact ⟨hq, hqb⟩
  · simp only [h1, ↓reduceIte]
    rw [dite_eq_left_of_eq_true (eq_true (hne ρ hρ))]
    exact (hne ρ hρ).choose_spec

/-- **A violation**: a junction may give a violation (with `present` sources among its operands'
exactly as `hp` says) exactly when every place may be another outcome than the absorbing boolean
and one may be such a violation. -/
theorem violation_iff {ps : List Place} (P : Outcome → Prop)
    (hP : ∀ os o, Outcome.combined os = some o → (P o ↔ ∃ x ∈ os, P x)) (hPn : ∀ x, P x → x.NoValue) :
    (∃ o, JOut w b ps o ∧ P o) ↔
      (∀ ρ ∈ ps, ∃ x, Late.MayOut w ρ x ∧ x.IsBool b = false) ∧ ∃ ρ ∈ ps, ∃ x, Late.MayOut w ρ x ∧ P x := by
  constructor
  · rintro ⟨o, ho, hpo⟩
    obtain ⟨ch, hch, hj⟩ := (full_iff (not_bool_noValue (hPn o hpo) b)).mp ho
    refine ⟨fun ρ hρ => ⟨ch ρ, hch ρ hρ⟩, ?_⟩
    rw [junction_full (any_false_map (fun ρ hρ => (hch ρ hρ).2))] at hj
    split_ifs at hj with hall
    · cases hj
      exact absurd rfl (hPn _ hpo _)
    · obtain ⟨x, hx, hpx⟩ := (hP _ _ hj).mp hpo
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
      exact ⟨ρ, hρ, ch ρ, (hch ρ hρ).1, hpx⟩
  · rintro ⟨hne, ρ₀, hρ₀, q, hq, hpq⟩
    have hqb : q.IsBool b = false := noValue_isBool (hPn q hpq) b
    have hs := chWith_spec hne hq hqb
    have hq0 : chWith w b ρ₀ q ρ₀ = q := by simp [chWith]
    have hnv : ¬ (ps.map (chWith w b ρ₀ q)).all Outcome.IsVal = true := by
      intro hall
      have := List.all_eq_true.mp hall q (List.mem_map.mpr ⟨ρ₀, hρ₀, hq0⟩)
      cases q with
      | val v => exact hPn _ hpq v rfl
      | violation => simp [Outcome.IsVal] at this
    obtain ⟨o, ho, hon, -⟩ := combined_some hnv
    refine ⟨o, (full_iff (not_bool_noValue hon b)).mpr ⟨_, hs, ?_⟩, ?_⟩
    · rw [junction_full (any_false_map (fun ρ hρ => (hs ρ hρ).2)),
        ite_eq_right_of_eq_false _ _ (eq_false hnv)]
      exact ho
    · exact (hP _ _ ho).mpr ⟨q, List.mem_map.mpr ⟨ρ₀, hρ₀, hq0⟩, hpq⟩


theorem f2_forall {α β : Type} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    (hPQ : ∀ x y, R x y → (P x ↔ Q y)) : ∀ {l : List α} {u : List β}, List.Forall₂ R l u →
    ((∀ x ∈ l, P x) ↔ ∀ y ∈ u, Q y)
  | _, _, .nil => by simp
  | _, _, .cons h hr => by
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [hPQ _ _ h, f2_forall hPQ hr]

theorem f2_exists {α β : Type} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    (hPQ : ∀ x y, R x y → (P x ↔ Q y)) : ∀ {l : List α} {u : List β}, List.Forall₂ R l u →
    ((∃ x ∈ l, P x) ↔ ∃ y ∈ u, Q y)
  | _, _, .nil => by simp
  | _, _, .cons h hr => by
    simp only [List.mem_cons, exists_eq_or_imp]
    rw [hPQ _ _ h, f2_exists hPQ hr]

theorem f2_with {α β : Type} {R : α → β → Prop} {S : β → Prop} : ∀ {l : List α} {u : List β},
    List.Forall₂ R l u → (∀ y ∈ u, S y) → List.Forall₂ (fun x y => R x y ∧ S y) l u
  | _, _, .nil, _ => .nil
  | _, _, .cons h hr, hs =>
    .cons ⟨h, hs _ List.mem_cons_self⟩ (f2_with hr fun y hy => hs y (List.mem_cons_of_mem _ hy))

theorem combined_noValue {os : List Outcome} {o : Outcome} (ho : Outcome.combined os = some o) :
    o.NoValue ∧ ∃ x ∈ os, x.NoValue := by
  obtain ⟨-, hne⟩ := violationOf_sources ho
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
  have hs' := (combined_src ho).mpr (List.mem_flatMap.mp ((Sources.mem_dedup).mp hs))
  obtain ⟨x, hx, hsx⟩ := List.mem_flatMap.mp ((Sources.mem_dedup).mp hs)
  refine ⟨fun v hv => ?_, x, hx, fun v hv => ?_⟩
  · subst hv
    simp [Outcome.sources] at hs'
  · subst hv
    simp [Outcome.sources] at hsx

theorem junction_val {os : List Outcome} {v : Value} (ho : junction b os = some (.val v)) :
    ∃ b', v = .bool b' := by
  unfold junction at ho
  split_ifs at ho with h1 h2
  · cases ho
    exact ⟨_, rfl⟩
  · cases ho
    exact ⟨_, rfl⟩
  · exact absurd rfl ((combined_noValue ho).1 v)

/-- **The other boolean**: a junction may be the other boolean exactly when every place may be a
value that is not the absorbing boolean. -/
theorem other_iff {ps : List Place} :
    JOut w b ps (.val (.bool (!b))) ↔
      ∀ ρ ∈ ps, ∃ v, Late.MayOut w ρ (.val v) ∧ (Outcome.val v).IsBool b = false := by
  have hn : (Outcome.val (.bool (!b))) ≠ .val (.bool b) := by cases b <;> simp
  rw [full_iff hn]
  constructor
  · rintro ⟨ch, hch, hj⟩
    rw [junction_full (any_false_map (fun ρ hρ => (hch ρ hρ).2))] at hj
    split_ifs at hj with hall
    · intro ρ hρ
      have := List.all_eq_true.mp hall (ch ρ) (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)
      obtain ⟨h1, h2⟩ := hch ρ hρ
      cases hc : ch ρ with
      | val v =>
        rw [hc] at h1 h2
        exact ⟨v, h1, h2⟩
      | violation => rw [hc] at this; simp [Outcome.IsVal] at this
    · exact absurd rfl ((combined_noValue hj).1 _)
  · intro h
    let ch : Place → Outcome := fun r =>
      if hr : ∃ v, Late.MayOut w r (.val v) ∧ (Outcome.val v).IsBool b = false then .val hr.choose
      else .val (.bool (!b))
    have hch : ∀ ρ ∈ ps, Late.MayOut w ρ (ch ρ) ∧ (ch ρ).IsBool b = false := by
      intro ρ hρ
      simp only [ch]
      rw [dite_eq_left_of_eq_true (eq_true (h ρ hρ))]
      exact (h ρ hρ).choose_spec
    have hall : (ps.map ch).all Outcome.IsVal = true := by
      rw [List.all_eq_true]
      intro x hx
      obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp hx
      simp only [ch]
      split <;> rfl
    refine ⟨ch, hch, ?_⟩
    rw [junction_full (any_false_map (fun ρ hρ => (hch ρ hρ).2)), ite_eq_left_of_eq_true _ _ (eq_true hall)]

/-- The runs of `any` (absorbing `true`) and `all` (absorbing `false`) over the one list `v` of
their list place are the runs of the junction over the conditions, after the list. -/
theorem junction_step_iff {x cond : Expr} (hx : (x = .any l cond ∧ b = true) ∨ (x = .all l cond ∧ b = false))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hch : ¬ w.Changes ⟨Φ, l⟩) (o : Outcome) :
    (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ↔ JOut w b (elementPlaces x Φ ts cond) o := by
  constructor
  · rintro ⟨M, rs, hA, hV⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hA with
      | step hs _ _ =>
        cases hs with
        | any hl hv' hj ho =>
          cases pin_list hpin hV hl
          rw [hv] at hv'
          cases hv'
          exact ⟨M, _, _, hj, valid_tail hV, ho⟩
        | anyNone hl hn => exact (pin_none hpin hV hl hn).elim
      | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
    · cases hA with
      | step hs _ _ =>
        cases hs with
        | all hl hv' hj ho =>
          cases pin_list hpin hV hl
          rw [hv] at hv'
          cases hv'
          exact ⟨M, _, _, hj, valid_tail hV, ho⟩
        | allNone hl hn => exact (pin_none hpin hV hl hn).elim
      | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  · rintro ⟨M, rs, os, hj, hV, ho⟩
    have hj' := gj_congr (M' := setM M ⟨Φ, l⟩ (.val v)) hj fun r hr =>
      setM_ne _ (fun h => not_mem_elementPlaces x Φ ts cond l (h ▸ hr))
    refine ⟨_, _, ?_, valid_set hV ((hpin _).mpr rfl)⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Late.AStep.step (Step.any (setM_at _ _ _) hv hj' ho)
        (not_element_of (by intro k h; cases h)) (notChanges_of rfl hch)
    · exact Late.AStep.step (Step.all (setM_at _ _ _) hv hj' ho)
        (not_element_of (by intro k h; cases h)) (notChanges_of rfl hch)

/-- **`any` and `all` over the one list `v` of their list place** (`junction` of `astep/lists.rs`),
with exact records of the conditions: the absorbing boolean exactly when a condition below
`junctionReads` may be it; a `present` source exactly when every condition may be another outcome
and one is `Top`; a violation exactly when every condition may be another outcome and one may be a
violation; when no condition is `Top`, the other boolean exactly when every condition may be a value
that is not the absorbing one; and no value but a boolean. The places read are those of
`any_exact` and `all_exact`. -/
theorem junction_outcomes {x cond : Expr}
    (hx : (x = .any l cond ∧ b = true) ∨ (x = .all l cond ∧ b = false))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hch : ¬ w.Changes ⟨Φ, l⟩) {ars : List ARec}
    (hr : List.Forall₂ (Late.ARec.Rep w) (elementPlaces x Φ ts cond) ars) :
    ((∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs (.val (.bool b)) ∧ Valid w M rs) ↔
      ∃ k a, k < junctionReads b (ars.map (·.rep)) ∧ ars[k]? = some a ∧ a.rep.mayBool b = true) ∧
    ((∃ o, (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ∧ o.HasPresent) ↔
      (∀ a ∈ ars, a.rep.mayNot b = true) ∧ ∃ a ∈ ars, ∃ p, a.rep = .top p) ∧
    ((∃ o, (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ∧ o.NoValue) ↔
      (∀ a ∈ ars, a.rep.mayNot b = true) ∧ ∃ a ∈ ars, a.rep.mayViolation = true) ∧
    ((∀ a ∈ ars, ∀ p, a.rep ≠ .top p) →
      ((∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs (.val (.bool (!b))) ∧ Valid w M rs) ↔
        ∀ a ∈ ars, otherValue b a.rep = true)) ∧
    ∀ v', (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs (.val v') ∧ Valid w M rs) → ∃ b', v' = .bool b' := by
  have hS := junction_step_iff (Φ := Φ) (ts := ts) hx hpin hv hch
  have hnd := elementPlaces_nodup x Φ ts cond
  have hnot : ∀ ps : List Place, List.Forall₂ (Late.ARec.Rep w) ps ars →
      ((∀ ρ ∈ ps, ∃ x, Late.MayOut w ρ x ∧ x.IsBool b = false) ↔ ∀ a ∈ ars, a.rep.mayNot b = true) :=
    fun _ h => f2_forall (P := fun ρ => ∃ x, Late.MayOut w ρ x ∧ x.IsBool b = false)
      (Q := fun a => a.rep.mayNot b = true) (fun _ _ hρ => (rep_mayNot hρ b).symm) h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hS]
    exact hit_iff b hnd hr
  · simp only [hS]
    rw [violation_iff (b := b) Outcome.HasPresent (fun os o ho => ⟨fun ⟨s, hs, hp⟩ => by
        obtain ⟨y, hy, hsy⟩ := (combined_src ho).mp hs
        exact ⟨y, hy, s, hsy, hp⟩, fun ⟨y, hy, s, hsy, hp⟩ => ⟨s, (combined_src ho).mpr ⟨y, hy, hsy⟩, hp⟩⟩)
      (fun _ h => present_noValue h), hnot _ hr]
    rw [f2_exists (P := fun ρ => ∃ x, Late.MayOut w ρ x ∧ x.HasPresent)
      (Q := fun a => ∃ p, a.rep = .top p) (fun ρ a hρ => (hρ.top).symm) hr]
  · simp only [hS]
    rw [violation_iff (b := b) Outcome.NoValue (fun os o ho =>
        ⟨fun _ => (combined_noValue ho).2, fun _ => (combined_noValue ho).1⟩) (fun _ h => h),
      hnot _ hr, f2_exists (P := fun ρ => ∃ x, Late.MayOut w ρ x ∧ x.NoValue)
        (Q := fun a => a.rep.mayViolation = true) (fun ρ a hρ => (rep_mayViolation hρ).symm) hr]
  · intro hnt
    rw [hS, other_iff]
    exact f2_forall (fun ρ a hρ => (rep_otherValue hρ.1 hρ.2 b).symm)
      (f2_with hr (fun a ha p => hnt a ha p))
  · intro v' h
    obtain ⟨M, rs, os, -, -, ho⟩ := (hS _).mp h
    exact junction_val ho

end Junction

/-! ## `find` -/

section FindOut

variable {c : Ctx} {op : Expr} {Φ : Frame} {cond : Expr}

theorem shift (k j : Nat) : k + 1 + j = k + (j + 1) := by omega

/-- A run of `find` that ends at the condition `j`, which is no value, after conditions that are
`false`. -/
theorem finds_other {M : Memo} {o : Outcome} (hn : o.NoValue) :
    ∀ (k : Nat) (ts : List Thunk) (j : Nat) (t : Thunk), ts[j]? = some t →
    (∀ j' t', j' < j → ts[j']? = some t' →
      M ⟨Φ.extend op t' (k + j'), cond⟩ = some (.val (.bool false))) →
    M ⟨Φ.extend op t (k + j), cond⟩ = some o →
    Finds c M op Φ cond k ts (condPlaces op Φ cond k (ts.take (j + 1))) o
  | _, [], _, _, ht, _, _ => by simp at ht
  | k, t :: ts, 0, t', ht, _, hM => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
    subst ht
    simp only [Nat.add_zero] at hM
    exact Finds.other hM hn
  | k, t :: ts, j + 1, t', ht, hf, hM => by
    have h0 := hf 0 t (Nat.zero_lt_succ _) rfl
    simp only [Nat.add_zero] at h0
    have ih := finds_other hn (k + 1) ts j t' (by simpa using ht) (fun j' t'' hj' ht'' => by
      have := hf (j' + 1) t'' (by omega) (by simpa using ht'')
      rwa [← shift] at this) (by rwa [← shift] at hM)
    exact Finds.isFalse h0 ih

/-- A run of `find` whose conditions are all `false`. -/
theorem finds_none {M : Memo} : ∀ (k : Nat) (ts : List Thunk),
    (∀ j t, ts[j]? = some t → M ⟨Φ.extend op t (k + j), cond⟩ = some (.val (.bool false))) →
    Finds c M op Φ cond k ts (condPlaces op Φ cond k ts) (c.raise Φ (.match_ []))
  | _, [], _ => Finds.nil
  | k, t :: ts, h =>
    Finds.isFalse (by simpa using h 0 t rfl) (finds_none (k + 1) ts (fun j t' ht => by
      have := h (j + 1) t' (by simpa using ht)
      rwa [← shift] at this))

/-- The conditions before `j` may all be `false`. -/
def Earlier (w : Late.World) (op : Expr) (Φ : Frame) (cond : Expr) (k : Nat) (ts : List Thunk)
    (j : Nat) : Prop :=
  ∀ j' t', j' < j → ts[j']? = some t' →
    Late.MayOut w ⟨Φ.extend op t' (k + j'), cond⟩ (.val (.bool false))

theorem earlier_succ {k : Nat} {t : Thunk} {ts : List Thunk} {j : Nat}
    (h0 : Late.MayOut w ⟨Φ.extend op t k, cond⟩ (.val (.bool false)))
    (h : Earlier w op Φ cond (k + 1) ts j) : Earlier w op Φ cond k (t :: ts) (j + 1) := by
  intro j' t' hj' ht'
  cases j' with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht'
    subst ht'
    simpa using h0
  | succ j' =>
    have := h j' t' (by omega) (by simpa using ht')
    rwa [shift] at this

/-- What a run of `find` gives, by the outcomes of the world it reads: an element found and forced,
a condition with no value, or nothing matched. -/
theorem finds_cases {M : Memo} : ∀ {k : Nat} {ts : List Thunk} {rs : List Place} {o : Outcome},
    Finds c M op Φ cond k ts rs o → Valid w M rs →
    (∃ j t, ts[j]? = some t ∧ Earlier w op Φ cond k ts j ∧
      Late.MayOut w ⟨Φ.extend op t (k + j), cond⟩ (.val (.bool true)) ∧ Late.ForceOut w t o) ∨
    (∃ j t, ts[j]? = some t ∧ Earlier w op Φ cond k ts j ∧
      Late.MayOut w ⟨Φ.extend op t (k + j), cond⟩ o ∧ o.NoValue) ∨
    (o = c.raise Φ (.match_ []) ∧ ∀ j t, ts[j]? = some t →
      Late.MayOut w ⟨Φ.extend op t (k + j), cond⟩ (.val (.bool false)))
  | _, _, _, _, .nil, _ => Or.inr (Or.inr ⟨rfl, fun j t h => by simp at h⟩)
  | _, _, _, _, .isTrue hc hf, hV =>
    Or.inl ⟨0, _, rfl, fun j' _ hj' => absurd hj' (Nat.not_lt_zero _),
      by simpa using hV _ List.mem_cons_self _ hc, forceOut_of_forces hf (valid_tail hV)⟩
  | _, _, _, _, .other hc hn, hV =>
    Or.inr (Or.inl ⟨0, _, rfl, fun j' _ hj' => absurd hj' (Nat.not_lt_zero _),
      by simpa using hV _ List.mem_cons_self _ hc, hn⟩)
  | _, _, _, _, .isFalse hc hr, hV => by
    have h0 := hV _ List.mem_cons_self _ hc
    rcases finds_cases hr (valid_tail hV) with ⟨j, t, ht, he, htr, hf⟩ | ⟨j, t, ht, he, ho, hn⟩ |
      ⟨rfl, hall⟩
    · refine Or.inl ⟨j + 1, t, by simpa using ht, earlier_succ h0 he, ?_, hf⟩
      rwa [← shift]
    · refine Or.inr (Or.inl ⟨j + 1, t, by simpa using ht, earlier_succ h0 he, ?_, hn⟩)
      rwa [← shift]
    · refine Or.inr (Or.inr ⟨rfl, fun j t ht => ?_⟩)
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
        subst ht
        simpa using h0
      | succ j =>
        have := hall j t (by simpa using ht)
        rwa [shift] at this

end FindOut

section FindExact

variable {Φ : Frame} {l cond : Expr} {v : Value} {ts : List Thunk}

theorem condPlaces_mem_get {op : Expr} {k : Nat} {ts : List Thunk} {r : Place}
    (h : r ∈ condPlaces op Φ cond k ts) :
    ∃ i t, ts[i]? = some t ∧ r = ⟨Φ.extend op t (k + i), cond⟩ := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  rw [condPlaces_get] at hi
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨i, t, ht, rfl⟩

/-- The runs of the abstract step at `find` over the one list `v`, with their outcome: a run of
`Finds` (`AStep.step`) or an element found (`AStep.found`). -/
theorem find_inv_out {M : Memo} {rs : List Place} {o : Outcome}
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hA : Late.AStep w M ⟨Φ, .find l cond⟩ rs o) (hvalid : Valid w M rs) :
    (∃ rs', Finds w.ctx M (.find l cond) Φ cond 1 ts rs' o ∧ rs = ⟨Φ, l⟩ :: rs') ∨
    ∃ j t rt, ts[j]? = some t ∧
      (∀ j' t', j' < j → ts[j']? = some t' →
        Late.MayOut w ⟨Φ.extend (.find l cond) t' (j' + 1), cond⟩ (.val (.bool false))) ∧
      Late.MayOut w ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ (.val (.bool true)) ∧
      Forces M t rt o ∧ ∀ r ∈ rt, r ∈ rs := by
  cases hA with
  | step hs _ _ =>
    cases hs with
    | find hl hv' hF =>
      cases pin_list hpin hvalid hl
      rw [hv] at hv'
      cases hv'
      exact Or.inl ⟨_, hF, rfl⟩
    | findNone hl hn => exact (pin_none hpin hvalid hl hn).elim
  | found hl hv' ht hf hc h _ =>
    cases (hpin _).mp hl
    rw [hv] at hv'
    cases hv'
    exact Or.inr ⟨_, _, _, ht, hf, hc, h, fun r hr => by simp [hr]⟩
  | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

theorem earlier_one {j : Nat} :
    Earlier w (.find l cond) Φ cond 1 ts j ↔ ∀ j' t', j' < j → ts[j']? = some t' →
      Late.MayOut w ⟨Φ.extend (.find l cond) t' (j' + 1), cond⟩ (.val (.bool false)) := by
  unfold Earlier
  simp only [Nat.add_comm 1]

/-- **`find` over the one list `v` of its list place** (`find` of `astep/lists.rs`): its outcomes
are what forcing an element that may be found gives (`foundAt`, `foundAt_exact`), a violation of a
condition that every earlier condition may let it read, and that nothing matches when every
condition may be `false`. The places read are those of `find_exact`. -/
theorem find_outcomes (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hch : ¬ w.Changes ⟨Φ, l⟩) (o : Outcome) :
    (∃ M rs, Late.AStep w M ⟨Φ, .find l cond⟩ rs o ∧ Valid w M rs) ↔
      (∃ j t, ts[j]? = some t ∧ Earlier w (.find l cond) Φ cond 1 ts j ∧
        Late.MayOut w ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ (.val (.bool true)) ∧ Late.ForceOut w t o) ∨
      (∃ j t, ts[j]? = some t ∧ Earlier w (.find l cond) Φ cond 1 ts j ∧
        Late.MayOut w ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ o ∧ o.NoValue) ∨
      (o = w.ctx.raise Φ (.match_ []) ∧ ∀ j t, ts[j]? = some t →
        Late.MayOut w ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ (.val (.bool false))) := by
  have hne : ∀ {r : Place}, r ∈ condPlaces (.find l cond) Φ cond 1 ts → r ≠ ⟨Φ, l⟩ :=
    fun hr h => not_mem_condPlaces l (h ▸ hr)
  constructor
  · rintro ⟨M, rs, hA, hV⟩
    rcases find_inv_out hpin hv hA hV with ⟨rs', hF, rfl⟩ | ⟨j, t, rt, ht, hf, hc, hF, hrt⟩
    · rcases finds_cases hF (valid_tail hV) with ⟨j, t, ht, he, htr, hf⟩ |
        ⟨j, t, ht, he, ho, hn⟩ | h3
      · exact Or.inl ⟨j, t, ht, he, by rwa [Nat.add_comm] at htr, hf⟩
      · exact Or.inr (Or.inl ⟨j, t, ht, he, by rwa [Nat.add_comm] at ho, hn⟩)
      · refine Or.inr (Or.inr ⟨h3.1, fun j t ht => ?_⟩)
        have := h3.2 j t ht
        rwa [Nat.add_comm] at this
    · exact Or.inl ⟨j, t, ht, earlier_one.mpr hf, hc, forceOut_of_forces hF (Decide.valid_sub hV hrt)⟩
  · rintro (⟨j, t, ht, he, htr, hf⟩ | ⟨j, t, ht, he, ho, hn⟩ | ⟨rfl, hall⟩)
    · obtain ⟨M, hF, hM⟩ := force_run hf
      exact ⟨M, _, Late.AStep.found ((hpin _).mpr rfl) hv ht (earlier_one.mp he) htr hF hch,
        fun r _ x hx => hM r x hx⟩
    · let ρj : Place := ⟨Φ.extend (.find l cond) t (1 + j), cond⟩
      let ch : Place → Outcome := fun r => if r = ρj then o else .val (.bool false)
      let M := setM (fun r => some (ch r)) ⟨Φ, l⟩ (.val v)
      have hcond : ∀ {r : Place}, r ∈ condPlaces (.find l cond) Φ cond 1 ts → M r = some (ch r) :=
        fun hr => setM_ne _ (hne hr)
      have hmem : ∀ j' t', ts[j']? = some t' →
          (⟨Φ.extend (.find l cond) t' (1 + j'), cond⟩ : Place) ∈
            condPlaces (.find l cond) Φ cond 1 ts := by
        intro j' t' ht'
        apply List.mem_of_getElem? (i := j')
        rw [condPlaces_get, ht']
        rfl
      have hF : Finds w.ctx M (.find l cond) Φ cond 1 ts
          (condPlaces (.find l cond) Φ cond 1 (ts.take (j + 1))) o := by
        refine finds_other hn 1 ts j t ht (fun j' t' hj' ht' => ?_) ?_
        · rw [hcond (hmem j' t' ht')]
          have hne' : (⟨Φ.extend (.find l cond) t' (1 + j'), cond⟩ : Place) ≠ ρj := by
            intro h
            simp only [ρj, Place.mk.injEq, and_true] at h
            have := extend_pos h
            omega
          simp [ch, hne']
        · rw [hcond (hmem j t ht)]
          simp [ch, ρj]
      refine ⟨M, _, Late.AStep.step (Step.find (setM_at _ _ _) hv hF)
        (not_element_of (by intro k h; cases h)) (notChanges_of rfl hch), ?_⟩
      refine valid_set (fun r hr x hx => ?_) ((hpin _).mpr rfl)
      obtain ⟨i, t', hti, rfl⟩ := condPlaces_mem_get hr
      have hil : i < j + 1 := by
        by_contra hge
        have hlen : (ts.take (j + 1)).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none hlen] at hti
        cases hti
      rw [List.getElem?_take_of_lt hil] at hti
      cases hx
      by_cases hij : i = j
      · subst hij
        rw [ht] at hti
        cases hti
        simp only [ch, ρj, ↓reduceIte]
        rwa [Nat.add_comm]
      · have hne' : (⟨Φ.extend (.find l cond) t' (1 + i), cond⟩ : Place) ≠ ρj := by
          intro h
          simp only [ρj, Place.mk.injEq, and_true] at h
          have := extend_pos h
          omega
        simp only [ch, hne', ↓reduceIte]
        exact he i t' (by omega) hti
    · let M := setM (fun _ => some (.val (.bool false))) ⟨Φ, l⟩ (.val v)
      have hF : Finds w.ctx M (.find l cond) Φ cond 1 ts (condPlaces (.find l cond) Φ cond 1 ts)
          (w.ctx.raise Φ (.match_ [])) := by
        refine finds_none 1 ts (fun j t ht => ?_)
        refine setM_ne _ (hne ?_)
        apply List.mem_of_getElem? (i := j)
        rw [condPlaces_get, ht]
        rfl
      have hn : (w.ctx.raise Φ (.match_ [])).NoValue := by
        intro v h
        simp [Ctx.raise] at h
      refine ⟨M, _, Late.AStep.step (Step.find (setM_at _ _ _) hv hF)
        (not_element_of (by intro k h; cases h)) (notChanges_of rfl hch), ?_⟩
      refine valid_set (fun r hr x hx => ?_) ((hpin _).mpr rfl)
      cases hx
      obtain ⟨i, t', hti, rfl⟩ := condPlaces_mem_get hr
      have := hall i t' hti
      rwa [Nat.add_comm] at this

end FindExact

/-! ## `lookup` with a `Top` table -/

/-- **`lookup` of a `Top` table** (`lookup` of `astep/lists.rs`): with every key place that may have
an outcome, a run reads the table and the keys and passes the `present` source of the table on.
What a run gives besides is an element of the table (`FamilyUnobserved.lookup`). -/
theorem lookup_top {Φ : Frame} {tb : Expr} {ks : List Expr} (hm : Late.MayBePresent w ⟨Φ, tb⟩)
    (hk : ∀ e ∈ ks, ∃ x, Late.MayOut w ⟨Φ, e⟩ x) :
    ∃ M o, Late.AStep w M ⟨Φ, .lookup tb ks⟩ ((⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩) o ∧
      Valid w M ((⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩) ∧ o.HasPresent := by
  obtain ⟨p, hp, hpp⟩ := hm
  let ch : Place → Outcome := fun r =>
    if r = ⟨Φ, tb⟩ then p else if h : ∃ x, Late.MayOut w r x then h.choose else p
  have hch : ∀ r ∈ ((⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩), Late.MayOut w r (ch r) := by
    intro r hr
    by_cases h1 : r = ⟨Φ, tb⟩
    · subst h1
      simp only [ch, ↓reduceIte]
      exact hp
    · rcases List.mem_cons.mp hr with h | h
      · exact absurd h h1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        simp only [ch, h1, ↓reduceIte]
        rw [dite_eq_left_of_eq_true (eq_true (hk e he))]
        exact (hk e he).choose_spec
  have hnv : ¬ ((((⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩)).map ch).all Outcome.IsVal = true := by
    intro hall
    have := List.all_eq_true.mp hall (ch ⟨Φ, tb⟩) (List.mem_map_of_mem List.mem_cons_self)
    simp only [ch, ↓reduceIte] at this
    cases p with
    | val v => exact present_noValue hpp v rfl
    | violation => simp [Outcome.IsVal] at this
  obtain ⟨o, ho, -, hop⟩ := combined_some hnv
  have hs : strict (((⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩).map ch) (lookupOut w.ctx Φ) =
      some o := by
    unfold strict
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnv)]
    exact ho
  have hop' : o.HasPresent :=
    hop.mpr ⟨p, List.mem_map.mpr ⟨⟨Φ, tb⟩, List.mem_cons_self, by simp [ch]⟩, hpp⟩
  refine ⟨fun r => some (ch r), o, Late.AStep.step (Step.lookup (gets_fun ch _) hs)
    (not_element_of (by intro k h; cases h)) (fun l b h => by simp [Expr.bodyOp?] at h)
    (fun _ _ _ => Late.Short.none (Or.inr ⟨_, _, rfl⟩) (present_noValue hop')), valid_fun hch, hop'⟩

end AbsStep

end Lemma.Ir
