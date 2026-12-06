module
public import Proofs.QueryTwoDefs
public import Proofs.QueryTwoMergeSup

/-! Part F1 of the finite world (`sim_plan.md` section F), the merge of two runs of a rule
(`Step.merge`): the rule of a place runs on `mergeMemo` of two runs of it, which has at a place both
read with different outcomes an outcome with no value. A rule that reads a place with no value
stops there or reads less (`*None`, `other`, `Keys.none`, the sizes of no instance), save a
junction, which reads on as one of the two runs did (`gj_two`), and the paths of a supplied amount,
which the two runs read alike (`hpath`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace QueryTwo

theorem mm_left {M₁ M₂ : Memo} {rs₁ rs₂ : List Place} {P : Place → Outcome} {r : Place}
    (hr : r ∈ rs₁) : mergeMemo M₁ M₂ rs₁ rs₂ P r = M₁ r ∨
      (r ∈ rs₂ ∧ M₁ r ≠ M₂ r ∧ mergeMemo M₁ M₂ rs₁ rs₂ P r = some (P r)) := by
  unfold mergeMemo
  split
  · rename_i hd
    exact Or.inr ⟨hd.2.1, hd.2.2, rfl⟩
  · exact Or.inl rfl

theorem mm_right {M₁ M₂ : Memo} {rs₁ rs₂ : List Place} {P : Place → Outcome} {r : Place}
    (hr : r ∈ rs₂) : mergeMemo M₁ M₂ rs₁ rs₂ P r = M₂ r ∨
      (r ∈ rs₁ ∧ M₁ r ≠ M₂ r ∧ mergeMemo M₁ M₂ rs₁ rs₂ P r = some (P r)) := by
  unfold mergeMemo
  split
  · rename_i hd
    exact Or.inr ⟨hd.1, hd.2.2, rfl⟩
  · rename_i hd
    split
    · rename_i h1
      left
      by_contra hne
      exact hd ⟨h1, hr, hne⟩
    · exact Or.inl rfl

theorem mm_both {M₁ M₂ : Memo} {rs₁ rs₂ : List Place} {P : Place → Outcome} {r : Place}
    (h1 : r ∈ rs₁) (he : M₁ r = M₂ r) : mergeMemo M₁ M₂ rs₁ rs₂ P r = M₁ r := by
  rcases mm_left (P := P) (M₂ := M₂) (rs₂ := rs₂) h1 with h | ⟨-, hne, -⟩
  · exact h
  · exact absurd he hne

theorem sizeOut_noValue {c : Ctx} {Φ : Frame} {m u : Nat} {x : Outcome} (h : x.NoValue) :
    sizeOut c Φ m u x = some x := by
  cases x with
  | val v => exact absurd rfl (h v)
  | violation S hS => rfl

theorem gets_defd_of {N : Memo} {ps : List Place} {os : List Outcome} (h : Gets N ps os) :
    ∀ r ∈ ps, ∃ o, N r = some o := by
  induction h with
  | nil => intro r hr; simp at hr
  | cons hm _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, hm⟩
    · exact ih r hr

/-- A junction over places read after the places `pre`, which both runs read alike. -/
theorem gj_after {M₁ M₂ M : Memo} {b : Bool} {pre ps r₁ r₂ : List Place} {os₁ os₂ : List Outcome}
    (h₁ : GetJunction M₁ b ps r₁ os₁) (h₂ : GetJunction M₂ b ps r₂ os₂)
    (he : ∀ r ∈ pre, M₁ r = M₂ r)
    (hL : ∀ r ∈ pre ++ r₁, M r = M₁ r ∨
      (r ∈ pre ++ r₂ ∧ M₁ r ≠ M₂ r ∧ ∃ x, M r = some x ∧ x.NoValue))
    (hR : ∀ r ∈ pre ++ r₂, M r = M₂ r ∨
      (r ∈ pre ++ r₁ ∧ M₁ r ≠ M₂ r ∧ ∃ x, M r = some x ∧ x.NoValue))
    (hb : ∀ r ∈ pre ++ r₁, M₁ r = M₂ r → M r = M₁ r) :
    ∃ rs os, GetJunction M b ps rs os := by
  refine gj_two h₁ h₂ (fun r hr => ?_) (fun r hr => ?_)
    (fun r h1 _ e => hb r (List.mem_append_right _ h1) e)
  · rcases hL r (List.mem_append_right _ hr) with e | ⟨hm, hne, x, hx, hn⟩
    · exact Or.inl e
    · rcases List.mem_append.mp hm with hm | hm
      · exact absurd (he r hm) hne
      · exact Or.inr ⟨x, hx, hn, Or.inl ⟨hm, hne⟩⟩
  · rcases hR r (List.mem_append_right _ hr) with e | ⟨hm, hne, x, hx, hn⟩
    · exact Or.inl e
    · rcases List.mem_append.mp hm with hm | hm
      · exact absurd (he r hm) hne
      · exact Or.inr ⟨x, hx, hn, Or.inl ⟨hm, hne⟩⟩

/-- The list place read first by two runs with a value in the merge: both runs read it with that
value. -/
theorem both_val {M₂ M : Memo} {rs₂ : List Place} {r : Place} {v : Value} {o₂ : Outcome}
    (hk₂ : Keeps M₂ M rs₂) (hr : r ∈ rs₂) (hm₂ : M₂ r = some o₂) (h : M r = some (.val v)) :
    o₂ = .val v := by
  rcases keep_at hk₂ hr hm₂ with h' | ⟨x, hx, hn⟩
  · rw [h] at h'; cases h'; rfl
  · rw [h] at hx; cases hx; exact absurd rfl (hn v)

/-- The rules whose run on a memo that keeps a run needs more than the run: a junction (`and`, `or`,
and `any`, `all` of a list that the run reads as a value), which reads on past an outcome with no
value, and a `given` that the request supplies, which reads the paths its value names. -/
def Special (c : Ctx) (M₁ : Memo) (π : Place) : Prop :=
  (∃ es, π.expr = .and es ∨ π.expr = .or es) ∨
  (∃ l cond v, (π.expr = .any l cond ∨ π.expr = .all l cond) ∧
    M₁ ⟨π.frame, l⟩ = some (.val v)) ∨
  (∃ l fb rv, π.expr = .given l fb ∧ π.frame.instance.argument l = none ∧
    c.req (π.frame.instance.path ++ [.label l]) = some rv)

/-- **A memo that keeps a run of a rule runs the rule**, given a run for the rules that need more
(`Special`). -/
theorem Step.keepGen {c : Ctx} {M₁ M : Memo} {π : Place} {rs₁ : List Place} {o₁ : Outcome}
    (hk₁ : Keeps M₁ M rs₁) (hesc : Special c M₁ π → ∃ rs o, Step c M π rs o)
    (h₁ : Step c M₁ π rs₁ o₁) : ∃ rs o, Step c M π rs o := by
  cases h₁ with
  | boolean => exact ⟨_, _, Step.boolean⟩
  | number => exact ⟨_, _, Step.number⟩
  | text => exact ⟨_, _, Step.text⟩
  | self => exact ⟨_, _, Step.self⟩
  | apply => exact ⟨_, _, Step.apply⟩
  | list => exact ⟨_, _, Step.list⟩
  | name hD hm hh =>
    obtain ⟨x, hx⟩ := keep_some hk₁ (by simp) hh
    exact ⟨_, _, Step.name hD hm hx⟩
  | binder ht hf =>
    obtain ⟨o', hf', -⟩ := forces_keep hf hk₁
    exact ⟨_, _, Step.binder ht hf'⟩
  | project he hD hm hh =>
    rcases keep_at hk₁ (by simp) he with h' | ⟨x, hx, hn⟩
    · obtain ⟨y, hy⟩ := keep_some hk₁ (by simp) hh
      exact ⟨_, _, Step.project h' hD hm hy⟩
    · exact ⟨_, _, Step.projectNone hx hn⟩
  | projectNone he hn =>
    rcases keep_at hk₁ (by simp) he with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.projectNone h' hn⟩
    · exact ⟨_, _, Step.projectNone hx hn'⟩
  | givenBound hbd hf =>
    obtain ⟨o', hf', -⟩ := forces_keep hf hk₁
    exact ⟨_, _, Step.givenBound hbd hf'⟩
  | givenSupplied hbd hD hm hr h =>
    exact hesc (Or.inr (Or.inr ⟨_, _, _, rfl, hbd, hr⟩))
  | givenFallback hbd hr h =>
    obtain ⟨x, hx⟩ := keep_some hk₁ (by simp) h
    exact ⟨_, _, Step.givenFallback hbd hr hx⟩
  | givenPresent hbd hr => exact ⟨_, _, Step.givenPresent hbd hr⟩
  | @unit Φ fs os osS o h hs ho =>
    obtain ⟨os₃, hg₃, hf⟩ := gets_keep h (hk₁.sub fun r hr => List.mem_append_left _ hr)
    by_cases heq : os₃ = os
    · subst heq
      obtain ⟨osS₃, hgS, hfS⟩ := gets_keep hs (hk₁.sub fun r hr => List.mem_append_right _ hr)
      obtain ⟨o₃, ho₃, -⟩ := strict_near (os' := os₃ ++ osS₃) ho (fun hv => by
        simp only [List.all_append, Bool.and_eq_true] at hv
        rw [near_all hfS hv.2])
      exact ⟨_, _, Step.unit hg₃ hgS ho₃⟩
    · obtain ⟨osS₃, hgS⟩ := gets_defd (M := M) (sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os₃)
        (fun r hr => by
          have hr' := sizePlaces_sub hf _ r hr
          obtain ⟨y, hy⟩ := gets_defd_of hs r hr'
          exact keep_some hk₁ (List.mem_append_right _ hr') hy)
      obtain ⟨o₃, ho₃, -⟩ := strict_near (os' := os₃ ++ osS₃) ho (fun hv => by
        simp only [List.all_append, Bool.and_eq_true] at hv
        exact absurd (near_all hf hv.1) heq)
      exact ⟨_, _, Step.unit hg₃ hgS ho₃⟩
  | sizeOf hΦ hD he h ho =>
    rcases keep_at hk₁ (by simp) h with h' | ⟨x, hx, hn⟩
    · exact ⟨_, _, Step.sizeOf hΦ hD he h' ho⟩
    · exact ⟨_, _, Step.sizeOf hΦ hD he hx (sizeOut_noValue hn)⟩
  | prim h ho =>
    obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho hk₁
    exact ⟨_, _, Step.prim hg ho'⟩
  | range h ho =>
    obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho hk₁
    exact ⟨_, _, Step.range hg ho'⟩
  | lower h ho =>
    obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho hk₁
    exact ⟨_, _, Step.lower hg ho'⟩
  | upper h ho =>
    obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho hk₁
    exact ⟨_, _, Step.upper hg ho'⟩
  | member h ho =>
    obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho hk₁
    exact ⟨_, _, Step.member hg ho'⟩
  | violate h ho =>
    obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho hk₁
    exact ⟨_, _, Step.violate hg ho'⟩
  | append h ho =>
    obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho hk₁
    exact ⟨_, _, Step.append hg ho'⟩
  | top h ho =>
    obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho hk₁
    exact ⟨_, _, Step.top hg ho'⟩
  | lookup h ho =>
    obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho hk₁
    exact ⟨_, _, Step.lookup hg ho'⟩
  | and h ho => exact hesc (Or.inl ⟨_, Or.inl rfl⟩)
  | or h ho => exact hesc (Or.inl ⟨_, Or.inr rfl⟩)
  | choose h =>
    obtain ⟨rs', o', h'⟩ := chooses_keep h hk₁
    exact ⟨_, _, Step.choose h'⟩
  | map hl hv =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · exact ⟨_, _, Step.map h' hv⟩
    · exact ⟨_, _, Step.mapNone hx hn⟩
  | mapNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.mapNone h' hn⟩
    · exact ⟨_, _, Step.mapNone hx hn'⟩
  | filter hl hv h ho =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho (hk₁.sub fun r hr => List.mem_cons_of_mem _ hr)
      exact ⟨_, _, Step.filter h' hv hg ho'⟩
    · exact ⟨_, _, Step.filterNone hx hn⟩
  | filterNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.filterNone h' hn⟩
    · exact ⟨_, _, Step.filterNone hx hn'⟩
  | sort hl hv h ho =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho (hk₁.sub fun r hr => List.mem_cons_of_mem _ hr)
      exact ⟨_, _, Step.sort h' hv hg ho'⟩
    · exact ⟨_, _, Step.sortNone hx hn⟩
  | sortNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.sortNone h' hn⟩
    · exact ⟨_, _, Step.sortNone hx hn'⟩
  | find hl hv h =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · obtain ⟨rs', o', hF⟩ := finds_keep h (hk₁.sub fun r hr => List.mem_cons_of_mem _ hr)
      exact ⟨_, _, Step.find h' hv hF⟩
    · exact ⟨_, _, Step.findNone hx hn⟩
  | findNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.findNone h' hn⟩
    · exact ⟨_, _, Step.findNone hx hn'⟩
  | any hl hv h ho => exact hesc (Or.inr (Or.inl ⟨_, _, _, Or.inl rfl, hl⟩))
  | anyNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.anyNone h' hn⟩
    · exact ⟨_, _, Step.anyNone hx hn'⟩
  | all hl hv h ho => exact hesc (Or.inr (Or.inl ⟨_, _, _, Or.inr rfl, hl⟩))
  | allNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.allNone h' hn⟩
    · exact ⟨_, _, Step.allNone hx hn'⟩
  | sum hl hv h ho =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho (hk₁.sub fun r hr => List.mem_cons_of_mem _ hr)
      exact ⟨_, _, Step.sum h' hv hg ho'⟩
    · exact ⟨_, _, Step.sumNone hx hn⟩
  | sumNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.sumNone h' hn⟩
    · exact ⟨_, _, Step.sumNone hx hn'⟩
  | product hl hv h ho =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · obtain ⟨os', o', hg, ho'⟩ := strict_keep h ho (hk₁.sub fun r hr => List.mem_cons_of_mem _ hr)
      exact ⟨_, _, Step.product h' hv hg ho'⟩
    · exact ⟨_, _, Step.productNone hx hn⟩
  | productNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.productNone h' hn⟩
    · exact ⟨_, _, Step.productNone hx hn'⟩
  | first hl hv h =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · obtain ⟨o', hf', -⟩ := forces_keep h (hk₁.sub fun r hr => List.mem_cons_of_mem _ hr)
      exact ⟨_, _, Step.first h' hv hf'⟩
    · exact ⟨_, _, Step.firstNone hx hn⟩
  | firstEmpty hl hv =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · exact ⟨_, _, Step.firstEmpty h' hv⟩
    · exact ⟨_, _, Step.firstNone hx hn⟩
  | firstNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.firstNone h' hn⟩
    · exact ⟨_, _, Step.firstNone hx hn'⟩
  | last hl hv ht h =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · obtain ⟨o', hf', -⟩ := forces_keep h (hk₁.sub fun r hr => List.mem_cons_of_mem _ hr)
      exact ⟨_, _, Step.last h' hv ht hf'⟩
    · exact ⟨_, _, Step.lastNone hx hn⟩
  | lastEmpty hl hv =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · exact ⟨_, _, Step.lastEmpty h' hv⟩
    · exact ⟨_, _, Step.lastNone hx hn⟩
  | lastNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.lastNone h' hn⟩
    · exact ⟨_, _, Step.lastNone hx hn'⟩
  | unique hl hv h ho =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · obtain ⟨rs', os', hK, he⟩ := keys_keep h (hk₁.sub fun r hr => List.mem_cons_of_mem _ hr)
      obtain ⟨o', ho', -⟩ := strict_near ho he
      exact ⟨_, _, Step.unique h' hv hK ho'⟩
    · exact ⟨_, _, Step.uniqueNone hx hn⟩
  | uniqueNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.uniqueNone h' hn⟩
    · exact ⟨_, _, Step.uniqueNone hx hn'⟩
  | index hl hv h ho =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · obtain ⟨rs', os', hK, he⟩ := keys_keep h (hk₁.sub fun r hr => List.mem_cons_of_mem _ hr)
      obtain ⟨o', ho', -⟩ := strict_near ho he
      exact ⟨_, _, Step.index h' hv hK ho'⟩
    · exact ⟨_, _, Step.indexNone hx hn⟩
  | indexNone hl hn =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Step.indexNone h' hn⟩
    · exact ⟨_, _, Step.indexNone hx hn'⟩


/-- **A memo that keeps a run of a rule that is not `Special` runs the rule.** -/
theorem Step.keep {c : Ctx} {M₁ M : Memo} {π : Place} {rs₁ : List Place} {o₁ : Outcome}
    (hk₁ : Keeps M₁ M rs₁) (hs : ¬ Special c M₁ π) (h₁ : Step c M₁ π rs₁ o₁) :
    ∃ rs o, Step c M π rs o :=
  Step.keepGen hk₁ (fun h => absurd h hs) h₁

/-- **The merge of two runs of a rule runs the rule.** -/
theorem Step.merge {c : Ctx} {M₁ M₂ : Memo} {π : Place} {rs₁ rs₂ : List Place} {o₁ o₂ : Outcome}
    {P : Place → Outcome}
    (hP : ∀ r ∈ rs₁, r ∈ rs₂ → M₁ r ≠ M₂ r → (P r).NoValue)
    (hpath : ∀ q o o' r r', PathRead c M₁ q o r → PathRead c M₂ q o' r' → (∀ x ∈ r, x ∈ rs₁) →
      (∀ x ∈ r', x ∈ rs₂) → o = o' ∧ r = r' ∧ M₁.EqOn M₂ r)
    (h₁ : Step c M₁ π rs₁ o₁) (h₂ : Step c M₂ π rs₂ o₂) :
    ∃ rs₃ o₃, Step c (mergeMemo M₁ M₂ rs₁ rs₂ P) π rs₃ o₃ := by
  have hL : ∀ r ∈ rs₁, mergeMemo M₁ M₂ rs₁ rs₂ P r = M₁ r ∨ (r ∈ rs₂ ∧ M₁ r ≠ M₂ r ∧
      ∃ x, mergeMemo M₁ M₂ rs₁ rs₂ P r = some x ∧ x.NoValue) := fun r hr => by
    rcases mm_left (P := P) (M₂ := M₂) (rs₂ := rs₂) hr with e | ⟨h2, hne, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨h2, hne, P r, e, hP r hr h2 hne⟩
  have hR : ∀ r ∈ rs₂, mergeMemo M₁ M₂ rs₁ rs₂ P r = M₂ r ∨ (r ∈ rs₁ ∧ M₁ r ≠ M₂ r ∧
      ∃ x, mergeMemo M₁ M₂ rs₁ rs₂ P r = some x ∧ x.NoValue) := fun r hr => by
    rcases mm_right (P := P) (M₁ := M₁) (rs₁ := rs₁) hr with e | ⟨h1, hne, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨h1, hne, P r, e, hP r h1 hr hne⟩
  have hb : ∀ r ∈ rs₁, M₁ r = M₂ r → mergeMemo M₁ M₂ rs₁ rs₂ P r = M₁ r :=
    fun r h1 e => mm_both h1 e
  have hk₁ : Keeps M₁ (mergeMemo M₁ M₂ rs₁ rs₂ P) rs₁ := fun r hr => by
    rcases hL r hr with e | ⟨-, -, h⟩
    · exact Or.inl e
    · exact Or.inr h
  have hk₂ : Keeps M₂ (mergeMemo M₁ M₂ rs₁ rs₂ P) rs₂ := fun r hr => by
    rcases hR r hr with e | ⟨-, -, h⟩
    · exact Or.inl e
    · exact Or.inr h
  generalize mergeMemo M₁ M₂ rs₁ rs₂ P = M at hL hR hb hk₁ hk₂ ⊢
  clear hP
  refine Step.keepGen hk₁ (fun hsp => ?_) h₁
  cases h₁ with
  | givenSupplied hbd hD hm hr h =>
    cases h₂ with
    | givenBound hb₂ _ => rw [hbd] at hb₂; cases hb₂
    | givenSupplied _ hD₂ hm₂ hr₂ h₂' =>
      rw [hD] at hD₂; cases hD₂
      rw [hm] at hm₂; cases hm₂
      rw [hr] at hr₂; cases hr₂
      obtain ⟨rr, o, hrr, -⟩ := readsSup_merge h h₂' hk₁
        (fun q o o' r r' p₁ p₂ s₁ s₂ => by
          obtain ⟨-, rfl, heq⟩ := hpath q o o' r r' p₁ p₂ s₁ s₂
          exact fun x hx => (hb x (s₁ x hx) (heq x hx)).symm)
      exact ⟨_, _, Step.givenSupplied hbd hD hm hr hrr⟩
    | givenFallback _ hr₂ _ => rw [hr] at hr₂; cases hr₂
    | givenPresent _ hr₂ => rw [hr] at hr₂; cases hr₂
  | and h ho =>
    cases h₂ with
    | and h₂' _ =>
      obtain ⟨rs, os, hJ⟩ := gj_after (pre := []) h h₂' (by simp) (by simpa using hL)
        (by simpa using hR) (by simpa using hb)
      obtain ⟨o, ho'⟩ := junction_some false os
      exact ⟨_, _, Step.and hJ ho'⟩
  | or h ho =>
    cases h₂ with
    | or h₂' _ =>
      obtain ⟨rs, os, hJ⟩ := gj_after (pre := []) h h₂' (by simp) (by simpa using hL)
        (by simpa using hR) (by simpa using hb)
      obtain ⟨o, ho'⟩ := junction_some true os
      exact ⟨_, _, Step.or hJ ho'⟩
  | any hl hv h ho =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · cases h₂ with
      | anyNone hl₂ hn₂ =>
        exact absurd (both_val hk₂ (by simp) hl₂ h') (fun e => hn₂ _ e)
      | any hl₂ hv₂ h₂' _ =>
        have e := both_val hk₂ (by simp) hl₂ h'
        cases e
        rw [hv] at hv₂; cases hv₂
        obtain ⟨rs, os, hJ⟩ := gj_after (pre := [_]) h h₂'
          (fun r hr => by simp at hr; subst hr; rw [hl, hl₂]) hL hR hb
        obtain ⟨o, ho'⟩ := junction_some true os
        exact ⟨_, _, Step.any h' hv hJ ho'⟩
    · exact ⟨_, _, Step.anyNone hx hn⟩
  | all hl hv h ho =>
    rcases keep_at hk₁ (by simp) hl with h' | ⟨x, hx, hn⟩
    · cases h₂ with
      | allNone hl₂ hn₂ =>
        exact absurd (both_val hk₂ (by simp) hl₂ h') (fun e => hn₂ _ e)
      | all hl₂ hv₂ h₂' _ =>
        have e := both_val hk₂ (by simp) hl₂ h'
        cases e
        rw [hv] at hv₂; cases hv₂
        obtain ⟨rs, os, hJ⟩ := gj_after (pre := [_]) h h₂'
          (fun r hr => by simp at hr; subst hr; rw [hl, hl₂]) hL hR hb
        obtain ⟨o, ho'⟩ := junction_some false os
        exact ⟨_, _, Step.all h' hv hJ ho'⟩
    · exact ⟨_, _, Step.allNone hx hn⟩
  | anyNone hl hn =>
    rcases hsp with ⟨es, he | he⟩ | ⟨l', cond, v, he | he, hv⟩ | ⟨l', fb, rv, he, -⟩
    all_goals cases he
    simp only [hl, Option.some.injEq] at hv
    exact (hn v hv).elim
  | allNone hl hn =>
    rcases hsp with ⟨es, he | he⟩ | ⟨l', cond, v, he | he, hv⟩ | ⟨l', fb, rv, he, -⟩
    all_goals cases he
    simp only [hl, Option.some.injEq] at hv
    exact (hn v hv).elim
  | givenBound hbd _ =>
    rcases hsp with ⟨es, he | he⟩ | ⟨l', cond, v, he | he, -⟩ | ⟨l', fb, rv, he, hn, -⟩
    all_goals cases he
    rw [hbd] at hn; cases hn
  | givenFallback _ hr _ =>
    rcases hsp with ⟨es, he | he⟩ | ⟨l', cond, v, he | he, -⟩ | ⟨l', fb, rv, he, -, hr'⟩
    all_goals cases he
    rw [hr] at hr'; cases hr'
  | givenPresent _ hr =>
    rcases hsp with ⟨es, he | he⟩ | ⟨l', cond, v, he | he, -⟩ | ⟨l', fb, rv, he, -, hr'⟩
    all_goals cases he
    rw [hr] at hr'; cases hr'
  | _ => simp [Special] at hsp

end QueryTwo

end QueryDepthW

end Lemma.Ir
