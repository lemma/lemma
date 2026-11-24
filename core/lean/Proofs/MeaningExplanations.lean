import Specification.Guarantees
import Proofs.Derivations

/-! Explanations (`CORE.md` 10.1, 12).

The sites that a site demands, and its outcome, are determined by the outcomes of the sites it
demands (`explained`). So the demanded sites are an explanation: a request for which they have the
same rules gives the same outcome (`Derives.explained`). -/

namespace Lemma.Meaning

namespace Explanations

/-! ## The sites and the outcomes that are demanded -/

open Classical in
/-- The sites of the reads that are demanded. -/
noncomputable def sites (rs : List Read) : List Site := (rs.filter (·.demanded)).map (·.site)

open Classical in
/-- The outcomes of the reads that are demanded. -/
noncomputable def outs (rs : List Read) : List Outcome :=
  (rs.filter (·.demanded)).map (·.analysis.outcome)

/-- The reads that are demanded have these outcomes. -/
def AgreesWith (β : Site → Outcome) (rs : List Read) : Prop :=
  ∀ r ∈ rs, r.demanded → r.analysis.outcome = β r.site

/-- The same outcome, and the same demanded sites. -/
def Same (a : Analysis) (rs : List Read) (a' : Analysis) (rs' : List Read) : Prop :=
  a'.outcome = a.outcome ∧ sites rs' = sites rs

@[simp] theorem sites_nil : sites [] = [] := rfl
@[simp] theorem outs_nil : outs [] = [] := rfl

theorem sites_yes {r : Read} {rs : List Read} (h : r.demanded) :
    sites (r :: rs) = r.site :: sites rs := by simp [sites, h]

theorem sites_no {r : Read} {rs : List Read} (h : ¬ r.demanded) : sites (r :: rs) = sites rs := by
  simp [sites, h]

theorem outs_yes {r : Read} {rs : List Read} (h : r.demanded) :
    outs (r :: rs) = r.analysis.outcome :: outs rs := by simp [outs, h]

theorem outs_no {r : Read} {rs : List Read} (h : ¬ r.demanded) : outs (r :: rs) = outs rs := by
  simp [outs, h]

theorem sites_append (rs rs' : List Read) : sites (rs ++ rs') = sites rs ++ sites rs' := by
  simp [sites]

theorem mem_sites {s : Site} {rs : List Read} :
    s ∈ sites rs ↔ ∃ r ∈ rs, r.demanded ∧ r.site = s := by
  simp [sites, and_assoc]

theorem sites_none {rs : List Read} (h : ∀ r ∈ rs, ¬ r.demanded) : sites rs = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
  obtain ⟨r, hr, hd, -⟩ := mem_sites.mp hs
  exact h r hr hd

theorem outs_none {rs : List Read} (h : ∀ r ∈ rs, ¬ r.demanded) : outs rs = [] := by
  simp only [outs, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  exact h

/-- Reads with the same sites, of which the same are demanded. -/
theorem sites_congr {rs : List Read} : ∀ {ks : List Read}, ks.length = rs.length →
    (∀ (n : Nat) (r k : Read), rs[n]? = some r → ks[n]? = some k →
      k.site = r.site ∧ k.demanded = r.demanded) → sites ks = sites rs := by
  induction rs with
  | nil => intro ks hl _; rw [List.length_eq_zero_iff.mp hl]
  | cons r rs ih =>
    intro ks hl h
    cases ks with
    | nil => simp at hl
    | cons k ks =>
      have t := ih (ks := ks) (by simpa using hl) (fun n r k hr hk => h (n + 1) r k (by simpa using hr)
        (by simpa using hk))
      obtain ⟨hs, hd⟩ := h 0 r k rfl rfl
      by_cases w : r.demanded
      · rw [sites_yes w, sites_yes (hd ▸ w), t, hs]
      · rw [sites_no w, sites_no (hd ▸ w), t]

theorem AgreesWith.left {β : Site → Outcome} {rs rs' : List Read} (h : AgreesWith β (rs ++ rs')) :
    AgreesWith β rs := fun r hr => h r (List.mem_append_left _ hr)

theorem AgreesWith.right {β : Site → Outcome} {rs rs' : List Read} (h : AgreesWith β (rs ++ rs')) :
    AgreesWith β rs' := fun r hr => h r (List.mem_append_right _ hr)

theorem AgreesWith.tail {β : Site → Outcome} {r : Read} {rs : List Read} (h : AgreesWith β (r :: rs)) :
    AgreesWith β rs := fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem AgreesWith.head {β : Site → Outcome} {r : Read} {rs : List Read} (h : AgreesWith β (r :: rs))
    (hd : r.demanded) : r.analysis.outcome = β r.site := h r List.mem_cons_self hd

theorem Same.rfl {a : Analysis} {rs : List Read} : Same a rs a rs := ⟨Eq.refl _, Eq.refl _⟩

theorem ok {a a' : Analysis} {rs rs' : List Read} (h : Same a rs a' rs') :
    sites rs' = sites rs ∧ a'.outcome = a.outcome := ⟨h.2, h.1⟩

/-- One read, with its outcome. -/
theorem same_one {β : Site → Outcome} {s : Site} {a a' : Analysis} (A : AgreesWith β [⟨s, a, True⟩])
    (A' : AgreesWith β [⟨s, a', True⟩]) : Same a [⟨s, a, True⟩] a' [⟨s, a', True⟩] :=
  ⟨(A'.head trivial).trans (A.head trivial).symm, by rw [sites_yes trivial, sites_yes trivial]⟩

/-! ## Walks -/

variable {stops ends : Analysis → Prop}

theorem walk_site {w : Prop} {ss : List Site} {rs : List Read} (h : Walk stops ends w ss rs) :
    ∀ (n : Nat) (r : Read), rs[n]? = some r → ss[n]? = some r.site := by
  induction h with
  | done => intro n r hr; simp at hr
  | stop _ =>
    intro n r hr
    cases n with
    | zero => simp at hr; simp [← hr]
    | succ n => simp at hr
  | go _ _ ih =>
    intro n r hr
    cases n with
    | zero => simp at hr; simp [← hr]
    | succ n => simpa using ih n r (by simpa using hr)

theorem walk_none {w : Prop} {ss : List Site} {rs : List Read} (h : Walk stops ends w ss rs)
    (hw : ¬ w) : ∀ r ∈ rs, ¬ r.demanded := by
  induction h with
  | done => simp
  | stop _ => simpa using hw
  | go _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hw
    · exact ih (fun h => hw h.1) r hr

/-- The reads of one place that are both demanded have the same outcome. -/
def Paired (rs rs' : List Read) : Prop := ∀ (n : Nat) (r r' : Read), rs[n]? = some r →
  rs'[n]? = some r' → r.demanded → r'.demanded → r'.analysis.outcome = r.analysis.outcome

theorem Paired.tail {r r' : Read} {rs rs' : List Read} (h : Paired (r :: rs) (r' :: rs')) :
    Paired rs rs' :=
  fun n x x' hx hx' => h (n + 1) x x' (by simpa using hx) (by simpa using hx')

theorem Paired.head {r r' : Read} {rs rs' : List Read} (h : Paired (r :: rs) (r' :: rs')) :
    r.demanded → r'.demanded → r'.analysis.outcome = r.analysis.outcome :=
  h 0 r r' rfl rfl

theorem paired_of_agree {β : Site → Outcome} {w w' : Prop} {ss : List Site} {rs rs' : List Read}
    (h : Walk stops ends w ss rs) (h' : Walk stops ends w' ss rs') (A : AgreesWith β rs)
    (A' : AgreesWith β rs') : Paired rs rs' := by
  intro n r r' hr hr' hd hd'
  have e := (walk_site h n r hr).symm.trans (walk_site h' n r' hr')
  rw [A r (List.mem_of_getElem? hr) hd, A' r' (List.mem_of_getElem? hr') hd', Option.some.inj e]

/-- Two walks over the same sites demand the same, when an outcome says what ends the demand. -/
theorem walk_same (out : ∀ a a' : Analysis, a'.outcome = a.outcome → ends a → ends a')
    (se : ∀ a, stops a → ends a) {w : Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ends w ss rs) : ∀ {w' : Prop} {rs' : List Read}, Walk stops ends w' ss rs' →
      w → w' → Paired rs rs' → sites rs' = sites rs ∧ outs rs' = outs rs := by
  induction h with
  | done => intro w' rs' h' _ _ _; cases h'; exact ⟨rfl, rfl⟩
  | @stop w s ss a hs =>
    intro w' rs' h' hw hw' p
    cases h' with
    | stop _ =>
      rw [sites_yes hw', sites_yes hw, outs_yes hw', outs_yes hw, p.head hw hw']
      exact ⟨rfl, rfl⟩
    | go _ t =>
      have e := out _ _ (p.head hw hw') (se a hs)
      have none := walk_none t (fun h => h.2 e)
      rw [sites_yes hw', sites_yes hw, outs_yes hw', outs_yes hw, p.head hw hw', sites_none none,
        outs_none none]
      exact ⟨rfl, rfl⟩
  | @go w s ss a rs hs t ih =>
    intro w' rs' h' hw hw' p
    cases h' with
    | stop hs' =>
      have e := out _ _ (p.head hw hw').symm (se _ hs')
      have none := walk_none t (fun h => h.2 e)
      rw [sites_yes hw', sites_yes hw, outs_yes hw', outs_yes hw, p.head hw hw', sites_none none,
        outs_none none]
      exact ⟨rfl, rfl⟩
    | @go _ _ _ a' rs' _ t' =>
      rw [sites_yes hw', sites_yes hw, outs_yes hw', outs_yes hw, p.head hw hw']
      by_cases e : ends a
      · have e' := out _ _ (p.head hw hw') e
        have none := walk_none t (fun h => h.2 e)
        have none' := walk_none t' (fun h => h.2 e')
        rw [sites_none none, sites_none none', outs_none none, outs_none none']
        exact ⟨rfl, rfl⟩
      · have e' : ¬ ends a' := fun h => e (out _ _ (p.head hw hw').symm h)
        obtain ⟨hs, ho⟩ := ih t' ⟨hw, e⟩ ⟨hw', e'⟩ p.tail
        rw [hs, ho]
        exact ⟨rfl, rfl⟩

/-- What a walk demands: up to the first that ends the demand, or all. -/
theorem walk_shape {w : Prop} {ss : List Site} {rs : List Read} (h : Walk stops ends w ss rs)
    (se : ∀ a, stops a → ends a) (hw : w) :
    (∃ before r after, rs = before ++ r :: after ∧ (∀ b ∈ before, ¬ ends b.analysis) ∧
      ends r.analysis ∧ outs rs = before.map (·.analysis.outcome) ++ [r.analysis.outcome]) ∨
    ((∀ r ∈ rs, ¬ ends r.analysis) ∧ outs rs = rs.map (·.analysis.outcome)) := by
  induction h with
  | done => exact .inr ⟨by simp, rfl⟩
  | @stop w s ss a hs => exact .inl ⟨[], ⟨s, a, w⟩, [], rfl, by simp, se a hs, by rw [outs_yes hw]; rfl⟩
  | @go w s ss a rs hs t ih =>
    by_cases e : ends a
    · exact .inl ⟨[], ⟨s, a, w⟩, rs, rfl, by simp, e, by
        rw [outs_yes hw, outs_none (walk_none t fun h => h.2 e)]; rfl⟩
    · rcases ih ⟨hw, e⟩ with ⟨before, r, after, hr, hb, he, ho⟩ | ⟨hb, ho⟩
      · refine .inl ⟨⟨s, a, w⟩ :: before, r, after, by rw [hr]; rfl, ?_, he, by
          rw [outs_yes hw, ho]; rfl⟩
        simpa [e] using hb
      · refine .inr ⟨by simpa [e] using hb, by rw [outs_yes hw, ho]; rfl⟩

/-! ## Strict operators (7.4) -/

theorem first_unique {α : Type*} {p : α → Prop} : ∀ {l l' : List α} {x x' : α} {m m' : List α},
    l ++ x :: m = l' ++ x' :: m' → (∀ y ∈ l, ¬ p y) → (∀ y ∈ l', ¬ p y) → p x → p x' → x = x'
  | [], [], _, _, _, _, h, _, _, _, _ => by simpa using (List.cons.inj h).1
  | [], y :: l', _, _, _, _, h, _, k', hx, _ => by
    obtain ⟨rfl, -⟩ := List.cons.inj h
    exact absurd hx (k' _ List.mem_cons_self)
  | y :: l, [], _, _, _, _, h, k, _, _, hx' => by
    obtain ⟨rfl, -⟩ := List.cons.inj h
    exact absurd hx' (k _ List.mem_cons_self)
  | y :: l, y' :: l', _, _, _, _, h, k, k', hx, hx' =>
    first_unique (List.cons.inj h).2 (fun z hz => k z (List.mem_cons_of_mem _ hz))
      (fun z hz => k' z (List.mem_cons_of_mem _ hz)) hx hx'

theorem map_value_inj : ∀ {vs vs' : List Value}, vs.map Outcome.value = vs'.map Outcome.value → vs = vs'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | v :: vs, v' :: vs', h => by
    rw [List.map_cons, List.map_cons] at h
    obtain ⟨hv, ht⟩ := List.cons.inj h
    rw [Outcome.value.inj hv, map_value_inj ht]

theorem strict_unique {f : List Value → Option Outcome} {os : List Outcome} {o o' : Outcome}
    (h : Strict f os o) (h' : Strict f os o') : o' = o := by
  cases h with
  | stop hl hr =>
    cases h' with
    | stop hl' _ => exact Option.some.inj (hl'.symm.trans hl)
    | missing hn _ => exact absurd hr (hn _ (List.mem_of_getLast? hl))
    | value _ =>
      have := List.mem_of_getLast? hl
      simp at this
  | missing hn he =>
    cases h' with
    | stop hl' hr' => exact absurd hr' (hn _ (List.mem_of_getLast? hl'))
    | missing _ _ => rfl
    | value _ => obtain ⟨r, hr⟩ := he; simp at hr
  | value hf =>
    rename_i vs
    generalize hos : vs.map Outcome.value = os at h'
    cases h' with
    | stop hl' _ =>
      have := List.mem_of_getLast? hl'
      rw [← hos] at this
      simp at this
    | missing _ he => obtain ⟨r, hr⟩ := he; rw [← hos] at hr; simp at hr
    | value hf' =>
      rw [map_value_inj hos] at hf
      exact Option.some.inj (hf'.symm.trans hf)

theorem hard_iff {a a' : Analysis} (h : a'.outcome = a.outcome) : a.Hard → a'.Hard := by
  unfold Analysis.Hard
  rw [h]
  exact id

theorem strict_out {f : List Value → Option Outcome} {w : Prop} {ss : List Site} {rs : List Read}
    {o : Outcome} (h : Walk Analysis.Definitive Analysis.Hard w ss rs) (hw : w)
    (k : StrictOut f (analyses rs) o) : Strict f (outs rs) o := by
  rcases walk_shape h (fun _ d => d.2) hw with ⟨before, x, after, hr, hb, he, ho⟩ | ⟨hn, ho⟩
  · have hx : x.analysis ∈ analyses rs := List.mem_map_of_mem (by rw [hr]; simp)
    generalize hq : analyses rs = q at k hx
    cases k with
    | @stop before' a after' r hb' ha hr' =>
      have e : before.map (·.analysis) ++ x.analysis :: after.map (·.analysis)
          = before' ++ a :: after' := by rw [← hq, hr]; simp [analyses]
      have := first_unique (p := Analysis.Hard) e
        (fun y hy => by obtain ⟨b, hb1, rfl⟩ := List.mem_map.mp hy; exact hb b hb1) hb' he ⟨r, ha, hr'⟩
      refine .stop ?_ hr'
      rw [ho, this, ha, List.getLast?_append]
      rfl
    | missing hn _ => exact absurd he (hn _ hx)
    | value hv _ =>
      obtain ⟨r, h1, -⟩ := he
      have := List.mem_map_of_mem (f := (·.outcome)) hx
      rw [hv, h1] at this
      simp at this
  · have hm : outs rs = (analyses rs).map (·.outcome) := by rw [ho]; simp [analyses]
    have hn' : ∀ a ∈ analyses rs, ¬ a.Hard := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact hn x hx
    rw [hm]
    generalize analyses rs = q at k hn'
    cases k with
    | stop _ ha hr' => exact absurd ⟨_, ha, hr'⟩ (hn' _ (by simp))
    | missing _ he =>
      have e : {k | ∃ a ∈ q, ∃ K, a.outcome = .veto (.missing K) ∧ k ∈ K}
          = {k | ∃ K, .veto (.missing K) ∈ q.map (·.outcome) ∧ k ∈ K} := by
        ext k
        simp only [Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨a, ha, K, h1, h2⟩; exact ⟨K, ⟨a, ha, h1⟩, h2⟩
        · rintro ⟨K, ⟨a, ha, h1⟩, h2⟩; exact ⟨a, ha, K, h1, h2⟩
      rw [e]
      refine .missing ?_ ?_
      · intro r hr hh
        obtain ⟨a, ha, h1⟩ := List.mem_map.mp hr
        exact hn' a ha ⟨r, h1, hh⟩
      · obtain ⟨a, ha, h1⟩ := he
        cases h2 : a.outcome with
        | value v => exact absurd ⟨v, h2⟩ h1
        | veto r => exact ⟨r, List.mem_map.mpr ⟨a, ha, h2⟩⟩
    | value hv hf => rw [hv]; exact .value hf

theorem mk_outcome (o : Outcome) (K A : Set Key) : (mk o K A).outcome = o := by cases o <;> rfl

/-- Strict operators over the same sites, with what is demanded paired. -/
theorem strictly_paired {ss : List Site} {f : List Value → Option Outcome} {a a' : Analysis}
    {rs rs' : List Read} (h : Strictly ss f a rs) (h' : Strictly ss f a' rs')
    (p : Paired rs rs') : Same a rs a' rs' := by
  cases h with
  | mk t k =>
    cases h' with
    | mk t' k' =>
      obtain ⟨hs, ho⟩ := walk_same (fun _ _ e => hard_iff e) (fun _ d => d.2) t t' trivial trivial p
      have q := strict_out t trivial k
      have q' := strict_out t' trivial k'
      rw [ho] at q'
      exact ⟨by rw [strictOf, strictOf, mk_outcome, mk_outcome, strict_unique q q'], hs⟩

variable {β : Site → Outcome}

theorem strictly_same {ss : List Site} {f : List Value → Option Outcome} {a a' : Analysis}
    {rs rs' : List Read} (h : Strictly ss f a rs) (h' : Strictly ss f a' rs') (A : AgreesWith β rs)
    (A' : AgreesWith β rs') : Same a rs a' rs' := by
  refine strictly_paired h h' ?_
  cases h
  cases h'
  exact paired_of_agree ‹_› ‹_› A A'

/-! ## `and` and `or` (7.5) -/

theorem junction_unique {b : Bool} {os : List Outcome} {o o' : Outcome} (h : Junction b os o)
    (h' : Junction b os o') : o' = o := by
  cases h with
  | absorbed hm =>
    cases h' with
    | absorbed _ => rfl
    | veto hn _ _ => exact absurd hm hn
    | all ha => have := ha _ hm; simp at this
  | @veto r before after hn e hb =>
    cases h' with
    | absorbed hm => exact absurd hm hn
    | @veto r' before' after' _ e' hb' =>
      exact (first_unique (p := fun o => ∃ r, o = .veto r) (e.symm.trans e')
        (fun y hy => by obtain ⟨v, rfl⟩ := hb y hy; simp)
        (fun y hy => by obtain ⟨v, rfl⟩ := hb' y hy; simp) ⟨_, rfl⟩ ⟨_, rfl⟩).symm
    | all ha => have := ha (.veto r) (by rw [e]; simp); simp at this
  | all ha =>
    cases h' with
    | absorbed hm => have := ha _ hm; simp at this
    | @veto r _ _ _ e _ => have := ha (.veto r) (by rw [e]; simp); simp at this
    | all _ => rfl

theorem junction_out {b : Bool} {w : Prop} {ss : List Site} {rs : List Read} {o : Outcome}
    (h : Walk (Analysis.Decides b) (Analysis.Absorbs b) w ss rs) (hw : w)
    (k : JunctionOut b (analyses rs) o) : Junction b (outs rs) o := by
  rcases walk_shape h (fun _ d => d.2) hw with ⟨before, x, after, hr, hb, he, ho⟩ | ⟨hn, ho⟩
  · have hx : x.analysis ∈ analyses rs := List.mem_map_of_mem (by rw [hr]; simp)
    generalize analyses rs = q at k hx
    cases k with
    | absorbed _ _ => refine .absorbed ?_; rw [ho, he]; simp
    | veto hn _ _ => exact absurd he (hn _ hx).2
    | all ha => have := (ha _ hx).symm.trans he; simp at this
  · have hm : outs rs = (analyses rs).map (·.outcome) := by rw [ho]; simp [analyses]
    have hn' : ∀ a ∈ analyses rs, ¬ a.Absorbs b := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact hn x hx
    rw [hm]
    generalize analyses rs = q at k hn'
    cases k with
    | absorbed _ h1 => exact absurd h1 (hn' _ (by simp))
    | @veto before a after r _ hb ha =>
      refine .veto (before := before.map (·.outcome)) (after := after.map (·.outcome)) ?_ ?_ ?_
      · intro hm
        obtain ⟨x, hx, h1⟩ := List.mem_map.mp hm
        exact hn' x hx h1
      · simp [ha]
      · intro o ho
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
        exact hb x hx
    | all ha =>
      refine .all fun o ho => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
      exact ha x hx

theorem junctionOf_outcome {b : Bool} {as : List Analysis} {o : Outcome} (k : JunctionOut b as o) :
    (junctionOf b as o).outcome = o := by
  unfold junctionOf
  by_cases h : ∃ a ∈ as, a.Decides b
  · rw [ite_eq_left h]
    obtain ⟨a, ha, -, hd⟩ := h
    cases k with
    | absorbed _ _ => rfl
    | veto hn _ _ => exact absurd hd (hn a ha).2
    | all hall => have := (hall a ha).symm.trans hd; simp at this
  · rw [ite_eq_right h, mk_outcome]

theorem joined_same {b : Bool} {ss : List Site} {a a' : Analysis} {rs rs' : List Read}
    (h : Joined b ss a rs) (h' : Joined b ss a' rs') (A : AgreesWith β rs) (A' : AgreesWith β rs') :
    Same a rs a' rs' := by
  cases h with
  | mk t k =>
    cases h' with
    | mk t' k' =>
      obtain ⟨hs, ho⟩ := walk_same (fun _ _ e h => e.trans h) (fun _ d => d.2) t t' trivial trivial
        (paired_of_agree t t' A A')
      have q := junction_out t trivial k
      have q' := junction_out t' trivial k'
      rw [ho] at q'
      exact ⟨by rw [junctionOf_outcome k, junctionOf_outcome k', junction_unique q q'], hs⟩

/-! ## What depends on a value -/

theorem headed_same {s : Site} {rest rest' : Value → Analysis → List Read → Prop} {a a' : Analysis}
    {rs rs' : List Read} (h : Headed s rest a rs) (h' : Headed s rest' a' rs') (A : AgreesWith β rs)
    (A' : AgreesWith β rs') (k : ∀ v b b' ts ts', rest v b ts → rest' v b' ts' → AgreesWith β ts → AgreesWith β ts' →
      Same b ts b' ts') : Same a rs a' rs' := by
  cases h with
  | @value a b v ts hv hr =>
    have e : a.outcome = β s := A.head trivial
    cases h' with
    | @value a' b' v' ts' hv' hr' =>
      have e' : a'.outcome = β s := A'.head trivial
      have hvv : v' = v := Outcome.value.inj (hv'.symm.trans (e'.trans (e.symm.trans hv)))
      subst hvv
      obtain ⟨ho, hs⟩ := k _ _ _ _ _ hr hr' A.tail A'.tail
      refine ⟨?_, by rw [sites_yes trivial, sites_yes trivial, hs]⟩
      rw [dependent, dependent, mk_outcome, mk_outcome, ho]
    | veto hv' =>
      have e' : a'.outcome = β s := A'.head trivial
      rw [e', ← e, hv] at hv'
      cases hv'
  | @veto a r hv =>
    have e : a.outcome = β s := A.head trivial
    cases h' with
    | @value a' b' v' ts' hv' hr' =>
      have e' : a'.outcome = β s := A'.head trivial
      rw [e', ← e, hv] at hv'
      cases hv'
    | veto hv' => exact same_one A A'

theorem forced_same {ℓ : Thunk} {a a' : Analysis} {rs rs' : List Read} (h : Forced ℓ a rs)
    (h' : Forced ℓ a' rs') (A : AgreesWith β rs) (A' : AgreesWith β rs') : Same a rs a' rs' := by
  cases h <;> cases h'
  · exact .rfl
  · exact same_one A A'

theorem owned_same {Φ : Frame} {ω : Option Term} {rest : Option Instance → Analysis → List Read → Prop}
    {a a' : Analysis} {rs rs' : List Read} (h : Owned Φ ω rest a rs) (h' : Owned Φ ω rest a' rs')
    (A : AgreesWith β rs) (A' : AgreesWith β rs') (k : ∀ w b b' ts ts', rest w b ts → rest w b' ts' →
      AgreesWith β ts → AgreesWith β ts' → Same b ts b' ts') : Same a rs a' rs' := by
  cases h with
  | nobody e hr =>
    cases h' with
    | nobody _ hr' => exact k _ _ _ _ _ hr hr' A A'
    | somebody e' _ => rw [e] at e'; cases e'
  | somebody e hr =>
    cases h' with
    | nobody e' _ => rw [e] at e'; cases e'
    | somebody e' hr' =>
      rw [e] at e'
      cases e'
      refine headed_same hr hr' A A' ?_
      rintro v b b' ts ts' ⟨w, rfl, hb⟩ ⟨w', e, hb'⟩ B B'
      cases e
      exact k _ _ _ _ _ hb hb' B B'

variable {P : Program} {σ : Request}

theorem sized_same {F : Nat} {us : List Nat} {f : (Nat → ℚ) → Option Outcome} {w : Option Instance}
    {a a' : Analysis} {rs rs' : List Read} (h : Sized P F us f w a rs) (h' : Sized P F us f w a' rs')
    (A : AgreesWith β rs) (A' : AgreesWith β rs') : Same a rs a' rs' := by
  cases h with
  | literals e =>
    cases h' with
    | literals e' => rw [e] at e'; cases e'; exact .rfl
  | scales k =>
    cases h' with
    | scales k' => exact strictly_same k k' A A'

/-! ## Parameters (7.8) -/

theorem gives_same {i : Instance} {x : Nat} {p : Parameter} {q q' : Nat → Reason} {a a' : Analysis}
    {rs rs' : List Read} (h : Gives' σ i x p q a rs) (h' : Gives' σ i x p q' a' rs')
    (A : AgreesWith β rs) (A' : AgreesWith β rs') : q' = q ∧ Same a rs a' rs' := by
  cases h with
  | argument e =>
    cases h' with
    | argument e' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
      exact ⟨rfl, same_one A A'⟩
    | request e' | default e' | nothing e' => cases e.symm.trans e'
  | request e k =>
    cases h' with
    | argument e' => cases e.symm.trans e'
    | request => exact ⟨rfl, same_one A A'⟩
    | default _ k' | nothing _ k' => cases k.symm.trans k'
  | default e k d =>
    cases h' with
    | argument e' => cases e.symm.trans e'
    | request _ k' => cases k.symm.trans k'
    | default _ _ d' =>
      cases d.symm.trans d'
      exact ⟨rfl, same_one A A'⟩
    | nothing _ _ d' => cases d.symm.trans d'
  | nothing e k d =>
    cases h' with
    | argument e' => cases e.symm.trans e'
    | request _ k' => cases k.symm.trans k'
    | default _ _ d' => cases d.symm.trans d'
    | nothing => exact ⟨rfl, same_one A A'⟩

theorem provides_same {i : Instance} {p : Parameter} {a a' : Analysis} {rs rs' : List Read}
    (h : Provides P σ i p a rs) (h' : Provides P σ i p a' rs') (A : AgreesWith β rs)
    (A' : AgreesWith β rs') : Same a rs a' rs' := by
  cases h with
  | plain g1 g2 g3 g4 =>
    cases h' with
    | plain k1 k2 k3 k4 =>
      rw [g1] at k1
      cases k1
      rw [g4] at k4
      cases k4
      exact .rfl
    | measures k1 k2 => rw [g2] at k2; cases k2
    | rows k1 =>
      rw [g1] at k1
      cases k1
      simp [givenOut] at g4
    | noElements k1 => rw [g1] at k1; cases k1
    | nothing k1 => rw [g1] at k1; cases k1
  | measures g1 g2 g3 g4 =>
    cases h' with
    | plain k1 k2 => rw [g2] at k2; cases k2
    | measures k1 k2 k3 k4 =>
      rw [g1] at k1
      cases k1
      rw [g2] at k2
      cases k2
      exact owned_same g4 k4 A A' fun _ _ _ _ _ m m' B B' => sized_same m m' B B'
    | rows k1 k2 k3 => rw [g2] at k3; cases k3
    | noElements k1 => rw [g1] at k1; cases k1
    | nothing k1 => rw [g1] at k1; cases k1
  | rows g1 g2 g3 =>
    cases h' with
    | plain k1 k2 k3 k4 =>
      rw [g1] at k1
      cases k1
      simp [givenOut] at k4
    | measures k1 k2 => rw [g3] at k2; cases k2
    | rows k1 k2 k3 =>
      rw [g1] at k1
      cases k1
      rw [g2] at k2
      cases k2
      exact .rfl
    | noElements k1 => rw [g1] at k1; cases k1
    | nothing k1 => rw [g1] at k1; cases k1
  | noElements g1 g2 =>
    cases h' with
    | plain k1 => rw [g1] at k1; cases k1
    | measures k1 => rw [g1] at k1; cases k1
    | rows k1 => rw [g1] at k1; cases k1
    | noElements k1 => exact .rfl
    | nothing k1 k2 => rw [g2] at k2; cases k2
  | nothing g1 g2 =>
    cases h' with
    | plain k1 => rw [g1] at k1; cases k1
    | measures k1 => rw [g1] at k1; cases k1
    | rows k1 => rw [g1] at k1; cases k1
    | noElements k1 k2 => rw [g2] at k2; cases k2
    | nothing k1 => exact .rfl

/-- The outcome of a check is that of the outcome of its condition. -/
theorem checked_outcome (q : Reason) {a a' : Analysis} (h : a'.outcome = a.outcome) :
    (checked q a').outcome = (checked q a).outcome := by
  unfold checked
  rw [h]
  split
  · rfl
  · exact h

theorem refined_same {i : Instance} {q : Nat → Reason} {cs : List Predicate} {v : Value}
    {a a' : Analysis} {rs rs' : List Read} (h : Refined i q cs v a rs) (h' : Refined i q cs v a' rs')
    (A : AgreesWith β rs) (A' : AgreesWith β rs') : Same a rs a' rs' := by
  cases h with
  | mk h =>
  cases h' with
  | mk h' =>
  obtain ⟨ks, hl, hc, hk⟩ := h
  obtain ⟨ks', hl', hc', hk'⟩ := h'
  have step : ∀ {rs ks : List Read} {a : Analysis}, ks.length = rs.length →
      (∀ (n : Nat) (c : Predicate) (r k : Read), cs[n]? = some c → rs[n]? = some r →
        ks[n]? = some k → k.site = r.site ∧ k.demanded = r.demanded ∧
        k.analysis = checked (q c.message) r.analysis) →
      Strictly (cs.map fun c => .term (.mk i [.ready v]) c.condition) (fun _ => some (.value v)) a ks →
      ∀ (n : Nat) (k : Read), ks[n]? = some k → ∃ c r, cs[n]? = some c ∧ rs[n]? = some r ∧
        k.site = .term (.mk i [.ready v]) c.condition ∧ k.site = r.site ∧ k.demanded = r.demanded ∧
        k.analysis = checked (q c.message) r.analysis := by
    intro rs ks a hl hc hk n k e
    have hs : (cs.map fun c => Site.term (.mk i [.ready v]) c.condition)[n]? = some k.site := by
      cases hk with
      | mk t _ => exact walk_site t n k e
    rw [List.getElem?_map] at hs
    cases hcn : cs[n]? with
    | none => rw [hcn] at hs; cases hs
    | some c =>
      rw [hcn] at hs
      have hlt : n < rs.length := hl ▸ (List.getElem?_eq_some_iff.mp e).1
      have hrn := List.getElem?_eq_getElem hlt
      exact ⟨c, rs[n], rfl, hrn, (Option.some.inj hs).symm, hc n c _ k hcn hrn e⟩
  have all := step hl hc hk
  have all' := step hl' hc' hk'
  have e : sites ks = sites rs := sites_congr hl fun n r k hr hk0 => by
    obtain ⟨_, r0, _, hr0, _, h1, h2, _⟩ := all n k hk0
    rw [hr] at hr0
    cases hr0
    exact ⟨h1, h2⟩
  have e' : sites ks' = sites rs' := sites_congr hl' fun n r k hr hk0 => by
    obtain ⟨_, r0, _, hr0, _, h1, h2, _⟩ := all' n k hk0
    rw [hr] at hr0
    cases hr0
    exact ⟨h1, h2⟩
  have p : Paired ks ks' := by
    intro n k k' hkn hkn' hd hd'
    obtain ⟨c, r, hcn, hr, h0, h1, h2, h3⟩ := all n k hkn
    obtain ⟨c', r', hcn', hr', h0', h1', h2', h3'⟩ := all' n k' hkn'
    rw [hcn] at hcn'
    cases hcn'
    rw [h3, h3']
    refine checked_outcome _ ?_
    rw [A r (List.mem_of_getElem? hr) (h2 ▸ hd), A' r' (List.mem_of_getElem? hr') (h2' ▸ hd'), ← h1,
      ← h1', h0, h0']
  obtain ⟨ho, hs⟩ := strictly_paired hk hk' p
  exact ⟨ho, by rw [← e, ← e', hs]⟩

/-! ## `choose` and `find` (7.6, 7.10) -/

theorem chosen_none {last : Prop → Analysis → List Read → Prop}
    (kn : ∀ w a rs, ¬ w → last w a rs → sites rs = []) {w : Prop} {cs : List (Site × Site)}
    {a : Analysis} {rs : List Read} (h : Chosen last w cs a rs) (hw : ¬ w) : sites rs = [] := by
  induction h with
  | last h => exact kn _ _ _ hw h
  | yes _ _ => rw [sites_no hw, sites_no hw]; rfl
  | no _ _ _ ih => rw [sites_no hw]; exact ih hw
  | fixed _ _ => rw [sites_no hw]; rfl
  | unsettled _ _ _ ih =>
    rw [sites_no hw, sites_no (show ¬ (_ ∧ _) from fun h => hw h.1)]
    exact ih (fun h => hw h.1)

/-- A condition, with what it selects. -/
theorem chosen_cons {last : Prop → Analysis → List Read → Prop}
    (kn : ∀ w a rs, ¬ w → last w a rs → sites rs = []) {w : Prop} {c b : Site}
    {cs : List (Site × Site)} {a : Analysis} {rs : List Read} (h : Chosen last w ((c, b) :: cs) a rs)
    (hw : w) (A : AgreesWith β rs) :
    (β c = .value (.boolean true) ∧ sites rs = [c, b] ∧ a.outcome = β b) ∨
    (β c = .value (.boolean false) ∧ ∃ w' d ts, w' ∧ Chosen last w' cs d ts ∧ AgreesWith β ts ∧
      sites rs = c :: sites ts ∧ a.outcome = d.outcome) ∨
    (∃ r, β c = .veto r ∧ sites rs = [c] ∧ a.outcome = .veto r) := by
  cases h with
  | yes _ hv =>
    have e : β c = _ := (A.head hw).symm.trans hv
    exact .inl ⟨e, by rw [sites_yes hw, sites_yes hw]; rfl, A.tail.head hw⟩
  | no _ hv t =>
    have e : β c = _ := (A.head hw).symm.trans hv
    exact .inr (.inl ⟨e, _, _, _, hw, t, A.tail, by rw [sites_yes hw], rfl⟩)
  | @fixed _ _ _ _ a r _ hv =>
    have e : β c = _ := (A.head hw).symm.trans hv
    exact .inr (.inr (⟨r, e, by rw [sites_yes hw]; rfl, rfl⟩))
  | @unsettled _ _ _ _ x e d ts _ hbool t =>
    have ex : x.outcome = β c := A.head hw
    have rest : x.outcome ≠ .value (.boolean false) → sites ts = [] :=
      fun hf => chosen_none kn t fun h => hf h.2
    cases hc : β c with
    | veto r =>
      rw [hc] at ex
      refine .inr (.inr (⟨r, rfl, ?_, ?_⟩))
      · rw [sites_yes hw, sites_no (by simp [ex]), rest (by simp [ex])]
      · rw [branchOf, mk_outcome, branchOut, ex]
    | value v =>
      rw [hc] at ex
      · obtain ⟨y, rfl⟩ := hbool v ex
        cases y with
        | true =>
          have hb : w ∧ x.outcome = .value (.boolean true) := ⟨hw, ex⟩
          refine .inl ⟨rfl, ?_, ?_⟩
          · rw [sites_yes hw, sites_yes hb, rest (by simp [ex])]
          · rw [branchOf, mk_outcome, branchOut, ex]
            exact A.tail.head hb
        | false =>
          refine .inr (.inl ⟨rfl, _, _, _, ⟨hw, ex⟩, t, A.tail.tail, ?_, ?_⟩)
          · rw [sites_yes hw, sites_no (by simp [ex])]
          · rw [branchOf, mk_outcome, branchOut, ex]

theorem chosen_same {last : Prop → Analysis → List Read → Prop}
    (kn : ∀ w a rs, ¬ w → last w a rs → sites rs = [])
    (kl : ∀ w w' a a' rs rs', w → w' → last w a rs → last w' a' rs' → AgreesWith β rs → AgreesWith β rs' →
      Same a rs a' rs') {cs : List (Site × Site)} : ∀ {w w' : Prop} {a a' : Analysis}
    {rs rs' : List Read}, Chosen last w cs a rs → Chosen last w' cs a' rs' → w → w' → AgreesWith β rs →
    AgreesWith β rs' → sites rs' = sites rs ∧
        a'.outcome = a.outcome := by
  induction cs with
  | nil =>
    intro w w' a a' rs rs' h h' hw hw' A A'
    cases h with
    | last h =>
      cases h' with
      | last h' =>
        obtain ⟨ho, hs⟩ := kl _ _ _ _ _ _ hw hw' h h' A A'
        exact ⟨hs, ho⟩
  | cons c cs ih =>
    obtain ⟨c, b⟩ := c
    intro w w' a a' rs rs' h h' hw hw' A A'
    rcases chosen_cons kn h hw A with ⟨e, hs, ho⟩ | ⟨e, u, d, ts, hu, t, B, hs, ho⟩ | ⟨r, e, hs, ho⟩ <;>
      rcases chosen_cons kn h' hw' A' with ⟨e', hs', ho'⟩ | ⟨e', u', d', ts', hu', t', B', hs', ho'⟩ |
        ⟨r', e', hs', ho'⟩ <;>
      rw [e] at e' <;> try (cases e'; done)
    · exact ⟨by rw [hs, hs'], by rw [ho, ho']⟩
    · obtain ⟨hs2, ho2⟩ := ih t t' hu hu' B B'
      exact ⟨by rw [hs, hs', hs2], by rw [ho, ho', ho2]⟩
    · cases e'
      exact ⟨by rw [hs, hs'], by rw [ho, ho']⟩
theorem each_same {Φ : Frame} {b : Term} {ls : List Thunk} {op : ListOperator} {a a' : Analysis}
    {rs rs' : List Read} (h : Each' P Φ b ls op a rs) (h' : Each' P Φ b ls op a' rs')
    (A : AgreesWith β rs) (A' : AgreesWith β rs') : sites rs' = sites rs ∧
      a'.outcome = a.outcome := by
  cases h with
  | map =>
    cases h' with
    | map => exact ⟨rfl, rfl⟩
    | collect ho _ => simp at ho
  | collect ho k =>
    cases h' with
    | map => simp at ho
    | collect _ k' => exact ok (strictly_same k k' A A')
    | find _ => simp at ho
    | quantifier _ => simp at ho
  | find k =>
    cases h' with
    | collect ho _ => simp at ho
    | find k' =>
      obtain ⟨hs, ho⟩ := chosen_same (β := β)
        (by rintro w a rs - ⟨-, rfl⟩; rfl)
        (by rintro w w' a a' rs rs' - - ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ - -; exact .rfl)
        k k' trivial trivial A A'
      exact ⟨hs, ho⟩
  | quantifier k =>
    cases h' with
    | collect ho _ => simp at ho
    | quantifier k' => exact ok (joined_same k k' A A')

end Explanations

open Explanations

variable {P : Program} {σ : Request}

/-- The demanded sites of a site are determined by the outcomes of those, and so is its outcome. -/
theorem explained_rule {β : Site → Outcome} {s : Site} {a a' : Analysis} {rs rs' : List Read}
    (h : Rule P σ s a rs) (h' : Rule P σ s a' rs') (A : AgreesWith β rs) (A' : AgreesWith β rs') :
    sites rs' = sites rs ∧ a'.outcome = a.outcome := by
  cases h with
  | parameter g1 g2 g3 g4 =>
    cases h' with
    | parameter k1 k2 k3 k4 =>
      rw [g1] at k1
      cases k1
      rw [g2] at k2
      cases k2
      exact ok (gives_same g3 k3 A A').2
    | refined k1 k2 k3 k4 k5 k6 =>
      rw [g1] at k1
      cases k1
      rw [g2] at k2
      cases k2
      have e := (gives_same g3 k3 A A'.left).2.1
      rcases g4 with g4 | g4
      · exact absurd ⟨_, e.symm.trans k4⟩ g4
      · exact absurd g4 k5
  | refined g1 g2 g3 g4 g5 g6 =>
    cases h' with
    | parameter k1 k2 k3 k4 =>
      rw [g1] at k1
      cases k1
      rw [g2] at k2
      cases k2
      have e := (gives_same g3 k3 A.left A').2.1
      rcases k4 with k4 | k4
      · exact absurd ⟨_, e.trans g4⟩ k4
      · exact absurd k4 g5
    | refined k1 k2 k3 k4 k5 k6 =>
      rw [g1] at k1
      cases k1
      rw [g2] at k2
      cases k2
      obtain ⟨rfl, e, hs⟩ := gives_same g3 k3 A.left A'.left
      rw [k4, g4] at e
      cases e
      obtain ⟨ho, hs'⟩ := refined_same g6 k6 A.right A'.right
      refine ok ⟨?_, by rw [sites_append, sites_append, hs, hs']⟩
      rw [dependent, dependent, mk_outcome, mk_outcome, ho]
  | given g1 g2 g3 =>
    cases h' with
    | given k1 k2 k3 =>
      rw [g1] at k1
      cases k1
      rw [g2] at k2
      cases k2
      exact ok (provides_same g3 k3 A A')
  | boolean => cases h'; exact ok .rfl
  | number => cases h'; exact ok .rfl
  | ratio => cases h'; exact ok .rfl
  | text => cases h'; exact ok .rfl
  | date => cases h'; exact ok .rfl
  | time => cases h'; exact ok .rfl
  | instant => cases h'; exact ok .rfl
  | self e =>
    cases h' with
    | self e' => rw [e] at e'; cases e'; exact ok .rfl
  | apply => cases h'; exact ok .rfl
  | list => cases h'; exact ok .rfl
  | user => cases h'; exact ok .rfl
  | computation => cases h'; exact ok .rfl
  | binder e k =>
    cases h' with
    | binder e' k' => rw [e] at e'; cases e'; exact ok (forced_same k k' A A')
  | read e =>
    cases h' with
    | read e' => rw [e] at e'; cases e'; exact ok (same_one A A')
  | result g1 g2 g3 =>
    cases h' with
    | result k1 k2 k3 =>
      rw [g1] at k1
      cases k1
      rw [g2] at k2
      cases k2
      rw [g3] at k3
      cases k3
      exact ok (same_one A A')
  | implicit e =>
    cases h' with
    | implicit e' => rw [e] at e'; cases e'; exact ok (same_one A A')
    | rootBinding e' => rw [e] at e'; cases e'
  | rootBinding e k =>
    cases h' with
    | implicit e' => rw [e] at e'; cases e'
    | rootBinding e' k' => rw [k] at k'; cases k'; exact ok (same_one A A')
  | project k =>
    cases h' with
    | project k' =>
      refine ok (headed_same k k' A A' ?_)
      rintro v b b' ts ts' ⟨i, s, rfl, g2, rfl⟩ ⟨i', s', e, k2, rfl⟩ B B'
      cases e
      rw [g2] at k2
      cases k2
      exact same_one B B'
  | primitive k =>
    cases h' with
    | primitive k' => exact ok (strictly_same k k' A A')
  | junction k =>
    cases h' with
    | junction k' => exact ok (joined_same k k' A A')
  | choose k =>
    cases h' with
    | choose k' =>
      obtain ⟨hs, ho⟩ := chosen_same (β := β)
        (by rintro w a rs hw ⟨⟩; rw [sites_no hw]; rfl)
        (by
          rintro w w' a a' rs rs' hw hw' ⟨⟩ ⟨⟩ B B'
          exact ⟨(B'.head hw').trans (B.head hw).symm, by rw [sites_yes hw', sites_yes hw]⟩)
        k k' trivial trivial A A'
      exact ⟨hs, ho⟩
  | @probe Φ e a =>
    cases h' with
    | probe =>
      obtain ⟨ho, hs⟩ := same_one A A'
      refine ok ⟨?_, hs⟩
      simp only [probe, ho]
  | each k =>
    cases h' with
    | each k' =>
      cases k with
      | value hv hr =>
        cases k' with
        | value hv' hr' =>
          have e := (A'.head trivial).trans (A.head trivial).symm
          obtain ⟨ls, rfl, m⟩ := hr
          obtain ⟨ls', rfl, m'⟩ := hr'
          simp only [hv, hv'] at e
          cases e
          obtain ⟨hs, ho⟩ := each_same m m' A.tail A'.tail
          refine ⟨by rw [sites_yes trivial, sites_yes trivial, hs], ?_⟩
          rw [dependent, dependent, mk_outcome, mk_outcome]
          exact ho
        | veto hv' =>
          have e := (A'.head trivial).trans (A.head trivial).symm
          simp only [hv, hv'] at e
          cases e
      | veto hv =>
        cases k' with
        | value hv' hr' =>
          have e := (A'.head trivial).trans (A.head trivial).symm
          simp only [hv, hv'] at e
          cases e
        | veto hv' => exact ok (same_one A A')
  | «end» k =>
    cases h' with
    | «end» k' =>
      refine ok (headed_same k k' A A' ?_)
      rintro v b b' ts ts' ⟨ls, rfl, m⟩ ⟨ls', e, m'⟩ B B'
      cases e
      revert m m'
      split
      · exact fun m m' => forced_same m m' B B'
      · rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        exact .rfl
  | quantity k =>
    cases h' with
    | quantity k' =>
      exact ok (owned_same k k' A A' fun _ _ _ _ _ m m' B B' => sized_same m m' B B')
  | magnitude k =>
    cases h' with
    | magnitude k' =>
      refine ok (headed_same k k' A A' ?_)
      rintro v b b' ts ts' ⟨q, F, w, rfl, m⟩ ⟨q', F', w', e, m'⟩ B B'
      cases e
      exact sized_same m m' B B'
  | keep k =>
    cases h' with
    | keep k' => exact ok (strictly_same k k' A A')
  | fresh k =>
    cases h' with
    | fresh k' =>
      exact ok (owned_same k k' A A' fun _ _ _ _ _ m m' B B' => strictly_same m m' B B')
  | total k =>
    cases h' with
    | total k' =>
      refine ok (headed_same k k' A A' ?_)
      rintro v b b' ts ts' ⟨ls, rfl, m⟩ ⟨ls', e, m'⟩ B B'
      cases e
      exact owned_same m m' B B' fun _ _ _ _ _ n n' C C' => strictly_same n n' C C'

/-! ## The statement -/

theorem explained : Explained P σ := by
  intro β s a a' rs rs' h h' A A'
  have hA' : AgreesWith β rs' := fun r hr _ => A' r hr
  exact ⟨(explained_rule h h' A hA').2, (explained_rule h h' A hA').1⟩

/-! ## Demanded sites -/

/-- Two derivations of one site demand the same sites, with the same outcomes. -/
theorem Reads.demanded_sites {s : Site} {a a' : Analysis} {rs rs' : List Read}
    (h : Reads P σ s a rs) (h' : Reads P σ s a' rs') : a' = a ∧ sites rs' = sites rs := by
  classical
  let β : Site → Outcome := fun t =>
    if e : ∃ b, Derives P σ t b then e.choose.outcome else .veto (.user 0)
  have agree : ∀ {a rs}, Reads P σ s a rs → AgreesWith β rs := by
    intro a rs h r hr _
    have e : ∃ b, Derives P σ r.site b := ⟨_, h.2 r hr⟩
    simp only [β, dite_eq_left e]
    rw [(h.2 r hr).unique e.choose_spec]
  exact ⟨(Derives.mk h'.1 h'.2).unique (.mk h.1 h.2), (explained_rule h.1 h'.1 (agree h) (agree h')).1⟩

/-- The demanded sites of a site are the site and those of the sites that any derivation of it
demands. -/
theorem Demanded.iff {s t : Site} {a : Analysis} {rs : List Read} (h : Reads P σ s a rs) :
    Demanded P σ s t ↔ t = s ∨ ∃ r ∈ rs, r.demanded ∧ Demanded P σ r.site t := by
  constructor
  · intro d
    cases d with
    | self => exact .inl rfl
    | read h' hr hd k =>
      have m : _ ∈ sites _ := mem_sites.mpr ⟨_, hr, hd, rfl⟩
      rw [(h.demanded_sites h').2] at m
      obtain ⟨r, hr, hd, e⟩ := mem_sites.mp m
      exact .inr ⟨r, hr, hd, e ▸ k⟩
  · rintro (rfl | ⟨r, hr, hd, k⟩)
    · exact .self
    · exact .read h hr hd k

theorem Demanded.trans {s t u : Site} (h : Demanded P σ s t) (h' : Demanded P σ t u) :
    Demanded P σ s u := by
  induction h with
  | self => exact h'
  | read h hr hd _ ih => exact .read h hr hd (ih h')

/-! ## The explanation determines the outcome -/

/-- Outcomes of the demanded sites that fit their rules are the outcomes. -/
theorem Derives.determined {β : Site → Outcome} {s : Site} {a : Analysis} (h : Derives P σ s a)
    (hβ : ∀ t, Demanded P σ s t → ∃ b rs, Rule P σ t b rs ∧ b.outcome = β t ∧
      ∀ r ∈ rs, r.demanded → r.analysis.outcome = β r.site) : β s = a.outcome := by
  induction h with
  | @mk s a rs k kr ih =>
    have reads : Reads P σ s a rs := ⟨k, kr⟩
    have A : AgreesWith β rs := fun r hr hd =>
      (ih r hr fun t ht => hβ t (.read reads hr hd ht)).symm
    obtain ⟨b, rs', k', e, A'⟩ := hβ s .self
    rw [← e]
    exact (explained_rule k k' A A').2

/-- A site has the same rules for both requests. -/
def SameRules (P : Program) (σ σ' : Request) (s : Site) : Prop :=
  ∀ a rs, Rule P σ s a rs ↔ Rule P σ' s a rs

/-- The demanded sites are the explanation: a request for which these have the same rules gives the
same outcome, and demands the same sites. -/
theorem Derives.explained {σ' : Request} {s : Site} {a a' : Analysis} (h : Derives P σ s a)
    (h' : Derives P σ' s a')
    (hr : ∀ t, Demanded P σ s t → SameRules P σ σ' t) :
    a'.outcome = a.outcome ∧ ∀ t, Demanded P σ' s t ↔ Demanded P σ s t := by
  classical
  induction h generalizing a' with
  | @mk s a rs k kr ih =>
    have reads : Reads P σ s a rs := ⟨k, kr⟩
    let β : Site → Outcome := fun t =>
      if e : ∃ b, Derives P σ' t b then e.choose.outcome
      else if e : ∃ b, Derives P σ t b then e.choose.outcome else .veto (.user 0)
    have A : AgreesWith β rs := by
      intro r hr' hd
      by_cases e : ∃ b, Derives P σ' r.site b
      · simp only [β, dite_eq_left e]
        exact (ih r hr' e.choose_spec
          (fun t ht => hr t (.read reads hr' hd ht))).1.symm
      · have e' : ∃ b, Derives P σ r.site b := ⟨_, kr r hr'⟩
        simp only [β, dite_eq_right e, dite_eq_left e']
        rw [(kr r hr').unique e'.choose_spec]
    cases h' with
    | @mk _ _ rs' k' kr' =>
      have reads' : Reads P σ' s a' rs' := ⟨k', kr'⟩
      have A' : AgreesWith β rs' := by
        intro r hr' hd
        have e : ∃ b, Derives P σ' r.site b := ⟨_, kr' r hr'⟩
        simp only [β, dite_eq_left e]
        rw [(kr' r hr').unique e.choose_spec]
      obtain ⟨hs, ho⟩ := explained_rule k ((hr s .self a' rs').mpr k') A A'
      refine ⟨ho, fun t => ?_⟩
      have below : ∀ r ∈ rs, r.demanded → ∀ r' ∈ rs', r'.site = r.site →
          (Demanded P σ' r.site t ↔ Demanded P σ r.site t) := fun r hr1 hd r' hr2 e =>
        (ih r hr1 (e ▸ kr' r' hr2)
          (fun t ht => hr t (.read reads hr1 hd ht))).2 t
      rw [Demanded.iff reads, Demanded.iff reads']
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨r', hr2, hd', d⟩
        have m : r'.site ∈ sites rs := hs ▸ mem_sites.mpr ⟨r', hr2, hd', rfl⟩
        obtain ⟨r, hr1, hd, e⟩ := mem_sites.mp m
        exact ⟨r, hr1, hd, (below r hr1 hd r' hr2 e.symm).mp (e ▸ d)⟩
      · rintro ⟨r, hr1, hd, d⟩
        have m : r.site ∈ sites rs' := hs ▸ mem_sites.mpr ⟨r, hr1, hd, rfl⟩
        obtain ⟨r', hr2, hd', e⟩ := mem_sites.mp m
        exact ⟨r', hr2, hd', e ▸ (below r hr1 hd r' hr2 e).mpr d⟩

/-! ## What a rule takes from the request -/

/-- The key that the rule of a site looks up in the request. -/
inductive LooksUp (P : Program) : Site → Key → Prop
  | parameter {i x D p} : P.definitionOf i = some D → D.parameters[x]? = some p →
      i.argument x = none → LooksUp P (.parameter i x) (keyOf i p)
  | given {i x D p} : P.definitionOf i = some D → D.parameters[x]? = some p →
      LooksUp P (.given i x) (keyOf i p)

namespace Explanations

theorem gives_of {σ' : Request} {i : Instance} {x : Nat} {p : Parameter} {q : Nat → Reason}
    {a : Analysis} {rs : List Read} (hk : i.argument x = none → σ' (keyOf i p) = σ (keyOf i p))
    (h : Gives' σ i x p q a rs) : Gives' σ' i x p q a rs := by
  cases h with
  | argument e => exact .argument e
  | request e k => exact .request e ((hk e).trans k)
  | default e k d => exact .default e ((hk e).trans k) d
  | nothing e k d => exact .nothing e ((hk e).trans k) d

theorem provides_of {σ' : Request} {i : Instance} {p : Parameter} {a : Analysis} {rs : List Read}
    (hi : σ'.instant = σ.instant) (hk : σ' (keyOf i p) = σ (keyOf i p)) (h : Provides P σ i p a rs) :
    Provides P σ' i p a rs := by
  cases h with
  | plain e k d o => exact .plain (hk.trans e) k d (hi ▸ o)
  | measures e k d o => exact .measures (hk.trans e) k d (hi ▸ o)
  | rows e k d => exact .rows (hk.trans e) k d
  | noElements e k => exact .noElements (hk.trans e) k
  | nothing e k => exact .nothing (hk.trans e) k

theorem rule_of {σ' : Request} {s : Site} {a : Analysis} {rs : List Read}
    (hi : σ'.instant = σ.instant) (hk : ∀ k, LooksUp P s k → σ' k = σ k) (h : Rule P σ s a rs) :
    Rule P σ' s a rs := by
  cases h with
  | boolean => exact .boolean
  | number => exact .number
  | ratio => exact .ratio
  | text => exact .text
  | date => rw [← hi]; exact .date
  | time => rw [← hi]; exact .time
  | instant => rw [← hi]; exact .instant
  | self e => exact .self e
  | apply => exact .apply
  | list => exact .list
  | user => exact .user
  | computation => exact .computation
  | binder e k => exact .binder e k
  | read e => exact .read e
  | result g1 g2 g3 => exact .result g1 g2 g3
  | implicit e => exact .implicit e
  | rootBinding e k => exact .rootBinding e k
  | parameter g1 g2 g3 g4 =>
    exact .parameter g1 g2 (gives_of (fun e => hk _ (.parameter g1 g2 e)) g3) g4
  | refined g1 g2 g3 g4 g5 g6 =>
    exact .refined g1 g2 (gives_of (fun e => hk _ (.parameter g1 g2 e)) g3) g4 g5 g6
  | given g1 g2 g3 => exact .given g1 g2 (provides_of hi (hk _ (.given g1 g2)) g3)
  | project k => exact .project k
  | primitive k => exact .primitive k
  | junction k => exact .junction k
  | choose k => exact .choose k
  | probe => exact .probe
  | each k => exact .each k
  | «end» k => exact .end k
  | quantity k => exact .quantity k
  | magnitude k => exact .magnitude k
  | keep k => exact .keep k
  | fresh k => exact .fresh k
  | total k => exact .total k

end Explanations

/-- Requests with one instant have the same rules for a site, when they give the same at the keys its
rule looks up. -/
theorem SameRules.of {σ' : Request} {s : Site} (hi : σ'.instant = σ.instant)
    (hk : ∀ k, LooksUp P s k → σ' k = σ k) : SameRules P σ σ' s :=
  fun _ _ => ⟨rule_of hi hk, rule_of hi.symm fun k h => (hk k h).symm⟩

/-- A request with the same instant, that gives the same at the keys that the demanded sites look up,
gives the same outcome. -/
theorem Derives.same_outcome {σ' : Request} {s : Site} {a a' : Analysis} (h : Derives P σ s a)
    (h' : Derives P σ' s a') (hi : σ'.instant = σ.instant)
    (hk : ∀ t k, Demanded P σ s t → LooksUp P t k → σ' k = σ k) : a'.outcome = a.outcome :=
  (h.explained h' fun t ht => .of hi fun k => hk t k ht).1

end Lemma.Meaning
