module

public import Proofs.QueryRecordJoin
public import Proofs.Query.RustRecord

/-! What `search` of `astep.rs` gathers is
exact for the rule `AStep.step` of a place that it searches, as `aComputeRep_exact` of
`QueryRecordJoin.lean` takes it: `Exact (Clo S) st`, `S ⊆ MayOut`, `StepOut ⊆ S ∪ GivenOut`,
and the reads of `AStepOwn`.

The search runs the concrete `step` over memos of witnesses, one witness per place read (`WitMemo`),
and gathers the outcomes of the complete branches (`WitOut`) and their reads
(`WitRead`). A witness need not be an outcome of its place (a final violation stands for every
final violation), so the outcomes gathered are not outcomes of the rule; each is of the class of
one (`witness_sound`), and each outcome of the rule has one of its class (`Sufficient`,
`witness_sufficient_widening`/`_accepting`). A rep exact for the closure of one set is then exact
for the closure of the other (`exact_transfer`).

- `MHold`, `instanceAt_hold`, `pathRead_hold`, `pathsReadW_hold`, `readsSup_hold`,
  `readsItems_hold`: a memo that keeps the values and the `present` violations of another, and
  covers it, reads a supplied value by the same places to an outcome of the same class (the
  converse of `readsSup_cov`, with no premise on the world).
- `witness_present_top`, `real_of_witness`: a witness has an outcome of its place of its class that
  is the witness itself when the witness is a value or has a `present` source.
- `witness_sound`: a step over a memo of witnesses has a step over a memo of outcomes of the world
  (`Valid`) that reads the same places and gives an outcome of the class of its outcome.
- `exact_transfer`: two sets each of whose outcomes has one of its class in the other have the same
  exact reps of their closures.
- `searched_exact`: the four representation premises for a searched place that is not a projection. -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide RecordJoin

variable {w : Late.World}

/-! ## A memo that keeps values and `present` violations -/

/-- `M'` keeps at each place of `rs` the values and the violations with a `present` source of `M`. -/
def MHold (M M' : Memo) (rs : List Place) : Prop :=
  ∀ ρ ∈ rs, ∀ x, M ρ = some x → ((∃ v, x = .val v) ∨ x.HasPresent) → M' ρ = some x

section Hold

variable {c : Ctx} {M M' : Memo} {rs₀ : List Place}

/-- **Instances**: over a memo that covers and holds another, an instance at a path is found by the
same reads. -/
theorem instanceAt_hold (hC : MCov .pass M M' rs₀) (hK : MHold M M' rs₀) {p : Key} {i : Instance}
    {rs : List Place} (h : InstanceAt c M p i rs) : (∀ ρ ∈ rs, ρ ∈ rs₀) → InstanceAt c M' p i rs := by
  induction h with
  | root hq => exact fun _ => InstanceAt.root hq
  | app hi he hM hp hq ih =>
    intro hs
    obtain ⟨x', hx', hc, -⟩ := hC _ (hs _ (by simp)) _ hM
    rw [wcov_inst hc] at hx'
    exact InstanceAt.app (ih (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))) he hx' hp hq
  | @row q p i r l k D m ts t rs rt hi hD hmm hM ht hF hp hq ih =>
    intro hs
    have hsi : ∀ ρ ∈ rs, ρ ∈ rs₀ := fun ρ hρ => hs ρ (by simp [hρ])
    have hρ : (⟨i.frame l, m.expr⟩ : Place) ∈ rs₀ := hs _ (by simp)
    have hM' := hK _ hρ _ hM (Or.inl ⟨_, rfl⟩)
    obtain ⟨o', hF', hc⟩ := forces_cov hC hF (fun ρ h => hs ρ (by simp [h]))
    rw [wcov_inst hc] at hF'
    exact InstanceAt.row (ih hsi) hD hmm hM' ht hF' hp hq

/-- **A path**: what a path gives is read by the same places and is the same. -/
theorem pathRead_hold (hC : MCov .pass M M' rs₀) (hK : MHold M M' rs₀) {q : Key} {o : Outcome}
    {rs : List Place} (h : PathRead c M q o rs) (hs : ∀ ρ ∈ rs, ρ ∈ rs₀) : PathRead c M' q o rs := by
  cases h with
  | inst hi hm => exact PathRead.inst (instanceAt_hold hC hK hi hs) hm
  | missing hi hm hD hmm hg hb hr hq hM =>
    rename_i p i rest l j D m rs
    have hρ : (⟨i.frame l, m.expr⟩ : Place) ∈ rs₀ := hs _ (by simp)
    exact PathRead.missing
      (instanceAt_hold hC hK hi (fun ρ h => hs ρ (List.mem_append_left _ h)))
      hm hD hmm hg hb hr hq (hK _ hρ _ hM (Or.inr (presentWitness_hasPresent c ⟨i.frame l, m.expr⟩)))

/-- **Paths**: the outcomes of the paths an amount names are read by the same places and are the
same. -/
theorem pathsReadW_hold (hC : MCov .pass M M' rs₀) (hK : MHold M M' rs₀) {wv : Outcome}
    {qs : List Key} {os : List Outcome} {rs : List Place} (h : PathsReadW c M wv qs os rs) :
    (∀ ρ ∈ rs, ρ ∈ rs₀) → PathsReadW c M' wv qs os rs := by
  induction h with
  | nil => exact fun _ => PathsReadW.nil
  | read hok h _ ih =>
    intro hs
    exact PathsReadW.read hok (pathRead_hold hC hK h (fun ρ hρ => hs ρ (List.mem_append_left _ hρ)))
      (ih (fun ρ hρ => hs ρ (List.mem_append_right _ hρ)))
  | wrong hw _ ih => exact fun hs => PathsReadW.wrong hw (ih hs)

end Hold

section HoldSup

variable {A : Annotations} {M M' : Memo} {rs₀ : List Place}

mutual

/-- **A supplied value**: over a memo that covers and holds another, a supplied value is read by the
same places and gives an outcome of the same class. -/
theorem readsSup_hold (H : TS.Hyp w A) (hC : MCov .pass M M' rs₀) (hK : MHold M M' rs₀)
    {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (hi : Φ.instance = i) (h : ReadsSup w.ctx M Φ i l Tm T rv rs o) (hs : ∀ ρ ∈ rs, ρ ∈ rs₀) :
    ∃ o', ReadsSup w.ctx M' Φ i l Tm T rv rs o' ∧ WCov o o' := by
  match h with
  | .wrong hw => exact ⟨_, ReadsSup.wrong hw, WCov.same⟩
  | .bool => exact ⟨_, ReadsSup.bool, WCov.same⟩
  | .num hq => exact ⟨_, ReadsSup.num hq, WCov.same⟩
  | .text ht => exact ⟨_, ReadsSup.text ht, WCov.same⟩
  | .amount hsh hj hg ho =>
    have hj' := pathsReadW_hold hC hK hj (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))
    obtain ⟨osS', hg', hc⟩ := gets_cov hC hg (fun ρ hρ => hs ρ (List.mem_append_right _ hρ))
    obtain ⟨o', ho', hco⟩ := strict_cov_of
      (List.rel_append (List.forall₂_same.mpr (fun _ _ => WCov.same)) hc)
      (fun v hv => Or.inl (TS.GivenP.readsSup_elem_rigid H (ReadsSup.amount hsh hj hg ho) hi v hv)) ho
    exact ⟨o', ReadsSup.amount hsh hj' hg' ho', hco⟩
  | .ratio hsh ho => exact ⟨_, ReadsSup.ratio hsh ho, WCov.same⟩
  | .range hsh ha hb ho =>
    obtain ⟨oa', ha', hca⟩ :=
      readsSup_hold H hC hK hi ha (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))
    obtain ⟨ob', hb', hcb⟩ :=
      readsSup_hold H hC hK hi hb (fun ρ hρ => hs ρ (List.mem_append_right _ hρ))
    obtain ⟨o', ho', hco⟩ := strict_cov_of (.cons hca (.cons hcb .nil))
      (fun v hv => Or.inl (TS.GivenP.readsSup_elem_rigid H (ReadsSup.range hsh ha hb ho) hi v hv)) ho
    exact ⟨o', ReadsSup.range hsh ha' hb' ho', hco⟩
  | .list hsh hI ho =>
    obtain ⟨os', hI', hc⟩ := readsItems_hold H hC hK hi hI hs
    obtain ⟨o', ho', hco⟩ := strict_cov hc
      (fun vs v hv => by
        cases hv
        exact Or.inr ⟨_, rfl⟩) ho
    exact ⟨o', ReadsSup.list hsh hI' ho', hco⟩
  | .rowsInst hS' => exact ⟨_, ReadsSup.rowsInst hS', WCov.same⟩
  | .rowsRow => exact ⟨_, ReadsSup.rowsRow, WCov.same⟩
termination_by structural h

/-- **The items of a supplied list**: read by the same places, each of the same class. -/
theorem readsItems_hold (H : TS.Hyp w A) (hC : MCov .pass M M' rs₀) (hK : MHold M M' rs₀)
    {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem} {xs : List ReqVal} {rs : List Place}
    {os : List Outcome} (hi : Φ.instance = i) (h : ReadsItems w.ctx M Φ i l Tm e xs rs os)
    (hs : ∀ ρ ∈ rs, ρ ∈ rs₀) :
    ∃ os', ReadsItems w.ctx M' Φ i l Tm e xs rs os' ∧ List.Forall₂ WCov os os' := by
  match h with
  | .nil => exact ⟨[], ReadsItems.nil, List.Forall₂.nil⟩
  | .cons hx hr =>
    obtain ⟨o', hx', hc⟩ :=
      readsSup_hold H hC hK hi hx (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))
    obtain ⟨os', hr', hcs⟩ :=
      readsItems_hold H hC hK hi hr (fun ρ hρ => hs ρ (List.mem_append_right _ hρ))
    exact ⟨o' :: os', ReadsItems.cons hx' hr', List.Forall₂.cons hc hcs⟩
termination_by structural h

end

end HoldSup

/-! ## A witness stands for an outcome of its place -/

/-- A witness with a `present` source is a witness of a `top` rep. -/
theorem witness_present_top {c : Ctx} {ρ : Place} {r : ARep} {m : Mode} {o : Outcome}
    (ho : o ∈ witnesses c ρ r m) (hp : o.HasPresent) : ∃ p, r = .top p := by
  have parts : ∀ p : AParts, o ∈ partOuts p → False := fun p h => by
    obtain ⟨v, rfl, -⟩ := partOuts_cases h
    exact val_notPresent v hp
  rcases r with p | r | ⟨f, p⟩
  · exact ⟨p, rfl⟩
  · have : o = .val r := by cases m <;> simpa [witnesses] using ho
    subst this
    exact absurd hp (val_notPresent r)
  · have hf : o ∈ partOuts p ∨ o = finalWitness c ρ := by
      cases m <;> cases f <;> simp_all [witnesses]
    rcases hf with h | rfl
    · exact (parts p h).elim
    · exact absurd hp (finalWitness_notPresent c ρ)

/-- A class read the other way, when the witness has no `present` source. -/
theorem wcov_flip {x o : Outcome} (h : WCov x o) (hp : ¬ o.HasPresent) : WCov o x := by
  cases h with
  | same => exact WCov.same
  | present _ hp' => exact absurd hp' hp
  | final hx hxp ho hop => exact WCov.final ho hop hx hxp

/-- **A witness is real up to its class**: a witness of a place with an exact record has an outcome
of the place of its class, the witness itself when it is a value or has a `present` source. -/
theorem real_of_witness {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) (c : Ctx) (m : Mode)
    {o : Outcome} (ho : o ∈ witnesses c ρ a.rep m) :
    ∃ x, Late.MayOut w ρ x ∧ WCov o x ∧ (((∃ v, o = .val v) ∨ o.HasPresent) → x = o) := by
  obtain ⟨x0, hx0, hc0, hv0⟩ := witness_real h c m ho
  by_cases hp : o.HasPresent
  · obtain ⟨p, hpt⟩ := witness_present_top ho hp
    obtain ⟨x1, hx1, hp1⟩ := h.top.mp ⟨p, hpt⟩
    refine ⟨o, Late.MayOut.free hx1 hp1 (fun v hv => absurd hv (present_noValue hp v)), WCov.same,
      fun _ => rfl⟩
  · by_cases hv : ∃ v, o = .val v
    · obtain ⟨v, rfl⟩ := hv
      rw [hv0 v rfl] at hx0
      exact ⟨_, hx0, WCov.same, fun _ => rfl⟩
    · exact ⟨x0, hx0, wcov_flip hc0 hp, fun h' => (h'.elim hv hp).elim⟩

/-- **A memo of outcomes for a memo of witnesses**: on the places of `rs`, an outcome of the place
for each witness, of its class, the witness itself when it is a value or has a `present` source. -/
theorem real_memo (c : Ctx) (R : Place → ARec) (m : Mode) {M' : Memo} {rs : List Place}
    (hW : WitMemo c R m rs M') (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) :
    ∃ M, Valid w M rs ∧ MCov m M' M rs ∧ MHold M' M rs := by
  have key : ∀ ρ, ∃ y : Option Outcome,
      (ρ ∈ rs → ∀ x, y = some x → Late.MayOut w ρ x) ∧
      (ρ ∈ rs → ∀ x', M' ρ = some x' → ∃ x, y = some x ∧ WCov x' x ∧
        (((∃ v, x' = .val v) ∨ x'.HasPresent) → x = x')) := by
    intro ρ
    by_cases h : ρ ∈ rs ∧ ∃ x', M' ρ = some x'
    · obtain ⟨hρ, x', hx'⟩ := h
      obtain ⟨x, hx, hc, he⟩ := real_of_witness (hA ρ hρ) c m (hW ρ hρ x' hx')
      refine ⟨some x, fun _ y hy => ?_, fun _ y hy => ?_⟩
      · cases hy
        exact hx
      · rw [hx'] at hy
        cases hy
        exact ⟨x, rfl, hc, he⟩
    · exact ⟨none, (fun _ x hx => by cases hx), (fun hρ x' hx' => absurd ⟨hρ, x', hx'⟩ h)⟩
  choose M hM using key
  refine ⟨M, fun ρ hρ x hx => (hM ρ).1 hρ x hx, fun ρ hρ x' hx' => ?_, fun ρ hρ x' hx' hk => ?_⟩
  · obtain ⟨x, hx, hc, he⟩ := (hM ρ).2 hρ x' hx'
    exact ⟨x, hx, hc, fun _ b hb => he (Or.inl ⟨_, hb⟩)⟩
  · obtain ⟨x, hx, -, he⟩ := (hM ρ).2 hρ x' hx'
    rw [hx, he hk]

/-- **Witnesses are sound (the converse of `witness_sufficient`)**: a searched rule over a memo
of witnesses of exact records has the same rule over a memo of outcomes of the world, which reads
the same places and gives an outcome of the class of its outcome. -/
theorem witness_sound {A : Annotations} (H : TS.Hyp w A) (R : Place → ARec)
    {M' : Memo} {π : Place} {rs : List Place} {o' : Outcome} (h : Step w.ctx M' π rs o')
    (hk : Searched π.expr) (hW : WitMemo w.ctx R (modeOf π.expr) rs M')
    (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) :
    ∃ M o, Valid w M rs ∧ Step w.ctx M π rs o ∧ WCov o' o := by
  obtain ⟨M, hV, hC, hK⟩ := real_memo w.ctx R _ hW hA
  obtain ⟨o, hs, hc⟩ := step_cov h hk (fun {Φ l fb Tm rv o} hπ _ hR => by
    subst hπ
    exact readsSup_hold H hC hK rfl hR (fun ρ hρ => hρ)) hC
  exact ⟨M, o, hV, hs, hc⟩

/-! ## Exact reps of sets of the same classes -/

/-- Two outcomes apart give two outcomes apart, or a `present` source, of their classes. -/
theorem spread_of_cov {W S : Outcome → Prop} (hc : ∀ o, W o → ∃ o', S o' ∧ WCov o o')
    (hs : Spread W) : Spread S := by
  rcases hs with ⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, hne, hr⟩
  · obtain ⟨o', ho', hc'⟩ := hc o ho
    refine Or.inl ⟨o', ho', ?_⟩
    cases hc' with
    | same => exact hp
    | present _ hp' => exact hp'
    | final _ hxp _ _ => exact absurd hp hxp
  · obtain ⟨o₁', h₁', hc₁⟩ := hc o₁ h₁
    obtain ⟨o₂', h₂', hc₂⟩ := hc o₂ h₂
    by_cases hp₁ : o₁'.HasPresent
    · exact Or.inl ⟨o₁', h₁', hp₁⟩
    by_cases hp₂ : o₂'.HasPresent
    · exact Or.inl ⟨o₂', h₂', hp₂⟩
    -- with no `present` source a class of a value is the value, of a violation a violation
    have keep : ∀ {x x' : Outcome}, WCov x x' → ¬ x'.HasPresent →
        (∀ v, x = .val v → x' = x) ∧ (x.NoValue → x'.NoValue) := by
      intro x x' hx hn
      cases hx with
      | same => exact ⟨fun _ _ => rfl, id⟩
      | present _ hp => exact absurd hp hn
      | final hx _ ho _ => exact ⟨fun v hv => absurd hv (hx v), fun _ => ho⟩
    refine Or.inr ⟨o₁', o₂', h₁', h₂', ?_, ?_⟩
    · have hr' := hr
      rcases hr' with ⟨v, rfl, -⟩ | ⟨v, rfl, -⟩
      · rw [(keep hc₁ hp₁).1 v rfl]
        intro he
        rcases o₂ with v₂ | ⟨S₂, hS₂⟩
        · rw [(keep hc₂ hp₂).1 v₂ rfl] at he
          exact hne he
        · exact (keep hc₂ hp₂).2 (fun v' hv' => by cases hv') v he.symm
      · rw [(keep hc₂ hp₂).1 v rfl]
        intro he
        rcases o₁ with v₁ | ⟨S₁, hS₁⟩
        · rw [(keep hc₁ hp₁).1 v₁ rfl] at he
          exact hne he
        · exact (keep hc₁ hp₁).2 (fun v' hv' => by cases hv') v he
    · rcases hr with ⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩
      · exact Or.inl ⟨v, (keep hc₁ hp₁).1 v rfl, hv⟩
      · exact Or.inr ⟨v, (keep hc₂ hp₂).1 v rfl, hv⟩

/-- With no outcome apart and no `present` source, a value of one set is in the other. -/
theorem val_of_cov {W S : Outcome → Prop} (hc : ∀ o, W o → ∃ o', S o' ∧ WCov o o')
    (hn : ¬ Spread S) {v : Value} (hv : W (.val v)) : S (.val v) := by
  obtain ⟨o', ho', hc'⟩ := hc _ hv
  cases hc' with
  | same => exact ho'
  | present _ hp => exact absurd (Or.inl ⟨o', ho', hp⟩) hn
  | final hx _ _ _ => exact absurd rfl (hx v)

/-- A value that is neither rigid nor a list is in one set exactly when it is in the other. -/
theorem other_of_cov {W S : Outcome → Prop} (hc : ∀ o, W o → ∃ o', S o' ∧ WCov o o')
    {v : Value} (hr : ¬ v.Rigid) (hl : ¬ v.IsListLike) (hv : W (.val v)) : S (.val v) := by
  obtain ⟨o', ho', hc'⟩ := hc _ hv
  cases hc' with
  | same => exact ho'
  | present hx _ =>
    rcases hx with hx | ⟨v', hv', hk⟩
    · exact absurd rfl (hx v)
    · cases hv'
      rcases hk with hk | hk
      · exact absurd hk hr
      · exact absurd hk hl
  | final hx _ _ _ => exact absurd rfl (hx v)

/-- A violation with no value of one set has one in the other, with no `present` source. -/
theorem noValue_of_cov {W S : Outcome → Prop} (hc : ∀ o, W o → ∃ o', S o' ∧ WCov o o')
    (hn : ¬ Spread S) {o : Outcome} (ho : W o) (hv : o.NoValue) : ∃ o', S o' ∧ o'.NoValue := by
  obtain ⟨o', ho', hc'⟩ := hc o ho
  cases hc' with
  | same => exact ⟨o, ho', hv⟩
  | present _ hp => exact absurd (Or.inl ⟨o', ho', hp⟩) hn
  | final _ _ hn' _ => exact ⟨o', ho', hn'⟩

/-- **Exact reps of sets of the same classes**: when every outcome of each set has one of its class
in the other, a rep exact for the closure of one is exact for the closure of the other. -/
theorem exact_transfer {W S : Outcome → Prop} {a : ARep} (hW : Exact (Clo W) a)
    (hws : ∀ o, W o → ∃ o', S o' ∧ WCov o o') (hsw : ∀ o, S o → ∃ o', W o' ∧ WCov o o') :
    Exact (Clo S) a := by
  have hsp : Spread S ↔ Spread W := ⟨spread_of_cov hsw, spread_of_cov hws⟩
  have htop : (∃ p, a = .top p) ↔ Spread W := (exact_top_iff hW).trans spread_clo
  have nW : ∀ {r : ARep}, a = r → (∀ p, r ≠ .top p) → ¬ Spread W := fun ha hr hs => by
    obtain ⟨p, hp⟩ := htop.mpr hs
    exact hr p (ha ▸ hp)
  have nS : ∀ {r : ARep}, a = r → (∀ p, r ≠ .top p) → ¬ Spread S := fun ha hr hs =>
    nW ha hr (hsp.mp hs)
  -- a value that is not rigid is in the closure of one exactly when in that of the other
  have other : ∀ v, ¬ v.Rigid → ¬ v.IsListLike → (Clo S (.val v) ↔ Clo W (.val v)) := by
    intro v hr hl
    rw [clo_val_iff hr, clo_val_iff hr]
    exact ⟨other_of_cov hsw hr hl, other_of_cov hws hr hl⟩
  refine
    { top := htop.trans (hsp.symm.trans clo_present.symm)
      single := ?_
      plain := ?_
      lists := ?_
      listsLike := hW.listsLike
      topLists := hW.topLists
      insts := fun j => (other _ (not_rigid_inst' j) (inst_not_listLike j)).trans (hW.insts j)
      other := fun v hr hl hi => (other v hr hl).trans (hW.other v hr hl hi)
      otherKind := hW.otherKind }
  · intro r hr
    obtain ⟨hrr, hWo⟩ := hW.single r hr
    have hnW := nW hr (fun p h => by cases h)
    have hnS := nS hr (fun p h => by cases h)
    refine ⟨hrr, fun o => ?_⟩
    rw [clo_of_not hnS]
    constructor
    · intro ho
      obtain ⟨o', ho', hc⟩ := hsw o ho
      have he := (hWo o').mp (clo_sub ho')
      subst he
      cases hc with
      | same => rfl
      | present _ hp => exact absurd hp (val_notPresent r)
      | final _ _ hn _ => exact absurd rfl (hn r)
    · rintro rfl
      exact val_of_cov hws hnS (((clo_of_not hnW) _).mp ((hWo _).mpr rfl))
  · intro f p hp
    obtain ⟨hr, hf⟩ := hW.plain f p hp
    have hnW := nW hp (fun p h => by cases h)
    have hnS := nS hp (fun p h => by cases h)
    refine ⟨fun v hv hs => hr v hv (clo_sub (val_of_cov hsw hnW (((clo_of_not hnS) _).mp hs))), ?_⟩
    rw [← hf]
    constructor
    · rintro ⟨o, ho, hn⟩
      obtain ⟨o', ho', hn'⟩ := noValue_of_cov hsw hnW (((clo_of_not hnS) _).mp ho) hn
      exact ⟨o', clo_sub ho', hn'⟩
    · rintro ⟨o, ho, hn⟩
      obtain ⟨o', ho', hn'⟩ := noValue_of_cov hws hnS (((clo_of_not hnW) _).mp ho) hn
      exact ⟨o', clo_sub ho', hn'⟩
  · intro f p hp v hl
    have hnW := nW hp (fun p h => by cases h)
    have hnS := nS hp (fun p h => by cases h)
    rw [clo_of_not hnS, ← hW.lists f p hp v hl, clo_of_not hnW]
    exact ⟨val_of_cov hsw hnW, val_of_cov hws hnS⟩

/-! ## The searched rules -/

/-- The outcomes of the complete branches of a search at `π` in the mode `m` (`search` of
`astep.rs`): a step over a memo of witnesses of the records `R` of the places it reads, at a
place that is not the unknown element of a list (`abstract_step` gives nothing
there). -/
def WitOut (w : Late.World) (R : Place → ARec) (m : Mode) (π : Place) (o : Outcome) : Prop :=
  ¬ π.IsElement ∧ ∃ M rs, WitMemo w.ctx R m rs M ∧ (∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) ∧
    Step w.ctx M π rs o

/-- The reads of those branches (`Gathered::add`). -/
def WitRead (w : Late.World) (R : Place → ARec) (m : Mode) (π ρ : Place) : Prop :=
  ¬ π.IsElement ∧ ∃ M rs o, WitMemo w.ctx R m rs M ∧ (∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) ∧
    Step w.ctx M π rs o ∧ ρ ∈ rs

/-- The outcomes of the rule `AStep.step` at a place with no list operand, over a valid memo. -/
def StepPart (w : Late.World) (π : Place) (o : Outcome) : Prop :=
  ∃ M rs, Step w.ctx M π rs o ∧ ¬ π.IsElement ∧ Valid w M rs

/-- Witness sufficiency at `π` (`witness_sufficient_widening`, `witness_sufficient_accepting`): a step over a valid
memo whose reads have exact records has a step over a memo of witnesses, in the mode of the rule,
that reads the same places and gives an outcome of its class. -/
def Sufficient (w : Late.World) (R : Place → ARec) (π : Place) : Prop :=
  ∀ {M : Memo} {rs : List Place} {o : Outcome}, Step w.ctx M π rs o → Valid w M rs → (∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) →
    ∃ M' o', WitMemo w.ctx R (modeOf π.expr) rs M' ∧ Step w.ctx M' π rs o' ∧ WCov o o'

theorem sufficient_widening {c : Ctx} {A : Annotations} {Ch : Place → Prop}
    (hS : Setup c A) (R : Place → ARec) {π : Place} (hk : Searched π.expr) :
    Sufficient (c.wideningCh Ch).whole R π :=
  fun h hV hA => witness_sufficient_widening hS R h hV hA hk

theorem sufficient_accepting (hnone : ∀ k, w.ctx.req k = none) (R : Place → ARec) {π : Place}
    (hk : Searched π.expr) : Sufficient w R π :=
  fun h hV hA => witness_sufficient_accepting hnone w.ctx R h hV hA hk

theorem searched_bodyOp {x : Expr} (hk : Searched x) : x.bodyOp? = none := by
  cases x <;> first | rfl | exact hk.elim

/-- The step part of a searched place: the branches of witnesses and the valid steps have outcomes of
each other's classes, the valid steps are outcomes of the place, and the reads of the branches are
those of the valid steps. `hA`: the records of the places that a valid step reads are exact. -/
theorem stepPart_facts {A : Annotations} (H : TS.Hyp w A) {R : Place → ARec}
    {π : Place} (hk : Searched π.expr)
    (hcut : ∀ x, π.expr.through? = some x → ¬ w.CutAt π.frame x) (hsuf : Sufficient w R π)
    (hA : ∀ M rs o, Step w.ctx M π rs o → Valid w M rs → ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) :
    (∀ o', WitOut w R (modeOf π.expr) π o' → ∃ o, StepPart w π o ∧ WCov o' o) ∧
      (∀ o, StepPart w π o → ∃ o', WitOut w R (modeOf π.expr) π o' ∧ WCov o o') ∧
      (∀ o, StepPart w π o → Late.MayOut w π o) ∧
      (∀ ρ, WitRead w R (modeOf π.expr) π ρ ↔
        ∃ M rs o, Step w.ctx M π rs o ∧ ¬ π.IsElement ∧ Valid w M rs ∧
          ρ ∈ rs) := by
  have hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩ := by
    intro l b hb
    rw [searched_bodyOp hk] at hb
    cases hb
  -- a branch of witnesses has a valid step of its class
  have sound : ∀ {M' rs o'}, WitMemo w.ctx R (modeOf π.expr) rs M' → (∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) →
      Step w.ctx M' π rs o' → ∃ M o, Valid w M rs ∧ Step w.ctx M π rs o ∧ WCov o' o := by
    intro M' rs o' hW hR hs
    obtain ⟨M, o, hV, hs', hcv⟩ := witness_sound H R hs hk hW hR
    exact ⟨M, o, hV, hs', hcv⟩
  refine ⟨?_, ?_, ?_, fun ρ => ⟨?_, ?_⟩⟩
  · rintro o' ⟨he, M', rs, hW, hR, hs⟩
    obtain ⟨M, o, hV, hs', hcv⟩ := sound hW hR hs
    exact ⟨o, ⟨M, rs, hs', he, hV⟩, hcv⟩
  · rintro o ⟨M, rs, hs, he, hV⟩
    obtain ⟨M', o', hW, hs', hcv⟩ := hsuf hs hV (hA M rs o hs hV)
    exact ⟨o', ⟨he, M', rs, hW, hA M rs o hs hV, hs'⟩, hcv⟩
  · rintro o ⟨M, rs, hs, he, hV⟩
    exact Late.MayOut.step (Late.AStep.step hs he hc fun x hx h => absurd h (hcut x hx)) hV
  · rintro ⟨he, M', rs, o', hW, hR, hs, hρ⟩
    obtain ⟨M, o, hV, hs', -⟩ := sound hW hR hs
    exact ⟨M, rs, o, hs', he, hV, hρ⟩
  · rintro ⟨M, rs, o, hs, he, hV, hρ⟩
    obtain ⟨M', o', hW, hs', -⟩ := hsuf hs hV (hA M rs o hs hV)
    exact ⟨he, M', rs, o', hW, hA M rs o hs hV, hs', hρ⟩

/-- **The representation premises for a searched place** that is not a projection (`aComputeRep_exact`,
`Record.Hyp`): what the search gathers, exact for the closure of the outcomes of its complete
branches, is exact for the closure of `StepPart`; `StepPart` is in `MayOut`; every outcome of the
abstract step is in `StepPart` or `GivenOut`; and the reads of the branches are the reads of
`AStepOwn`. `hA`: the records of the places that a valid step reads are exact. -/
theorem searched_exact {A : Annotations} (H : TS.Hyp w A) {R : Place → ARec}
    {π : Place} (hk : Searched π.expr) (hnp : ∀ e l ds ty, π.expr ≠ .project e l ds ty)
    (hsuf : Sufficient w R π)
    (hA : ∀ M rs o, Step w.ctx M π rs o → Valid w M rs → ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ))
    {st : ARep} (hst : Exact (Clo (WitOut w R (modeOf π.expr) π)) st) :
    Exact (Clo (StepPart w π)) st ∧ (∀ o, StepPart w π o → Late.MayOut w π o) ∧
      (∀ o, StepOut w π o → StepPart w π o ∨ GivenOut w π o) ∧
      (∀ ρ, WitRead w R (modeOf π.expr) π ρ ↔
        ∃ M rs o, Late.AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) := by
  have hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩ := by
    intro l b hb
    rw [searched_bodyOp hk] at hb
    cases hb
  have hcut : ∀ x, π.expr.through? = some x → ¬ w.CutAt π.frame x := by
    intro x hx
    obtain ⟨Φ, e⟩ := π
    cases e <;> first | exact hk.elim | exact absurd rfl (hnp _ _ _ _) | simp [Expr.through?] at hx
  obtain ⟨hws, hsw, hmay, hrd⟩ := stepPart_facts H hk hcut hsuf hA
  refine ⟨exact_transfer hst hws hsw, hmay, ?_, fun ρ => (hrd ρ).trans ⟨?_, ?_⟩⟩
  · rintro o ⟨M, rs, h, hV⟩
    cases h with
    | step hs he _ => exact Or.inl ⟨M, rs, hs, he, hV⟩
    | supplied hb hD hm hs ho => exact Or.inr ⟨_, _, _, _, rfl, hb, hD, hm, hs, Or.inl ho⟩
    | openReads hb hD hm hs =>
      exact Or.inr ⟨_, _, _, _, rfl, hb, hD, hm, Or.inl hs,
        Or.inr (fun v hv => by simp [Ctx.raise] at hv)⟩
    | member => exact absurd rfl (hnp _ _ _ _)
    | head => exact hk.elim
    | tail => exact hk.elim
    | found => exact hk.elim
    | keys hx =>
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hk.elim
  · rintro ⟨M, rs, o, hs, he, hV, hρ⟩
    exact ⟨M, rs, o, Late.AStepOwn.step hs he hc fun x hx h => absurd h (hcut x hx), hV, hρ⟩
  · rintro ⟨M, rs, o, h, hV, hρ⟩
    cases h with
    | step hs he _ => exact ⟨M, rs, o, hs, he, hV, hρ⟩
    | supplied => cases hρ
    | member => exact absurd rfl (hnp _ _ _ _)
    | head => exact hk.elim
    | tail => exact hk.elim
    | found => exact hk.elim
    | keys hx =>
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hk.elim

/-! ## Reps with the same members -/

/-- A rep exact for a set is exact for it with its lists in any order and with repeats: what
`Rep::join` and `Rep::add` give (`rep_join_spec`, `ARep.Same`). -/
theorem exact_same {S : Outcome → Prop} {a b : ARep} (hs : ARep.Same a b) (h : Exact S a) :
    Exact S b := by
  have nil_of : ∀ {l l' : List Value}, (∀ v, v ∈ l ↔ v ∈ l') → l = [] → l' = [] := by
    intro l l' hm he
    subst he
    exact List.eq_nil_iff_forall_not_mem.mpr (fun v hv => by simpa using (hm v).mpr hv)
  rcases a with p | r | ⟨f, p⟩ <;> rcases b with q | s | ⟨g, q⟩ <;> simp only [ARep.Same] at hs
  · obtain ⟨hl, hi, ho⟩ := hs
    exact
      { top := ⟨fun _ => h.top.mp ⟨p, rfl⟩, fun _ => ⟨q, rfl⟩⟩
        single := fun r hr => by cases hr
        plain := fun f p hp => by cases hp
        lists := fun f p hp => by cases hp
        listsLike := fun v hv => h.listsLike v ((hl v).mpr hv)
        topLists := fun q' hq => by
          cases hq
          exact nil_of hl (h.topLists p rfl)
        insts := fun j => (h.insts j).trans (hi j)
        other := fun v hr hl' hj => (h.other v hr hl' hj).trans (ho v)
        otherKind := fun v hv => h.otherKind v ((ho v).mpr hv) }
  · subst hs
    exact h
  · obtain ⟨rfl, hl, hi, ho⟩ := hs
    exact
      { top := ⟨fun ⟨_, h'⟩ => (by cases h'), fun hx => absurd (h.top.mpr hx) (by
          rintro ⟨_, h'⟩
          cases h')⟩
        single := fun r hr => by cases hr
        plain := fun f' q' hq => by
          cases hq
          exact h.plain f p rfl
        lists := fun f' q' hq v hv => by
          cases hq
          exact (h.lists f p rfl v hv).trans (hl v)
        listsLike := fun v hv => h.listsLike v ((hl v).mpr hv)
        topLists := fun q' hq => by cases hq
        insts := fun j => (h.insts j).trans (hi j)
        other := fun v hr hl' hj => (h.other v hr hl' hj).trans (ho v)
        otherKind := fun v hv => h.otherKind v ((ho v).mpr hv) }

/-! ## `AStep.member` at a projection (`abstract_member`) -/

/-- The outcomes of `AStep.member` at `π`: an outcome of the member of an instance that the operand
may be. -/
def MemberOut (w : Late.World) (π : Place) (o : Outcome) : Prop :=
  ∃ Φ e l ds ty j D m, π = ⟨Φ, .project e l ds ty⟩ ∧ Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) ∧
    w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
    Late.MayOut w ⟨j.frame l, m.expr⟩ o

/-- A rep with no outcome (`Rep::is_empty`, `rep_is_empty_spec`). -/
def _root_.Lemma.Ir.ARep.isNone : ARep → Bool
  | .plain false p => p.isEmpty
  | _ => false

/-- The join of the reps of the member places that have an outcome, in order (`abstract_member`). -/
def memberRep (eqv : Value → Value → Bool) (R : Place → ARec) : List Place → ARep → ARep
  | [], acc => acc
  | ρ :: ps, acc => memberRep eqv R ps (if (R ρ).rep.isNone then acc else ARep.join eqv acc (R ρ).rep)

/-- An exact rep has no outcome exactly when it is `isNone`. -/
theorem exact_isNone {S : Outcome → Prop} {a : ARep} (h : Exact S a) :
    a.isNone = true ↔ ∀ o, ¬ S o := by
  constructor
  · intro hn o ho
    rcases a with p | r | ⟨f, p⟩
    · simp [ARep.isNone] at hn
    · simp [ARep.isNone] at hn
    · cases f with
      | true => simp [ARep.isNone] at hn
      | false =>
        simp only [ARep.isNone, AParts.isEmpty, Bool.and_eq_true, List.isEmpty_iff] at hn
        obtain ⟨⟨hl, hi⟩, ho'⟩ := hn
        obtain ⟨hr, hf⟩ := h.plain false p rfl
        cases o with
        | violation S' hS' =>
          have := hf.mp ⟨_, ho, fun v hv => by cases hv⟩
          cases this
        | val v =>
          by_cases hvr : v.Rigid
          · exact hr v hvr ho
          by_cases hvl : v.IsListLike
          · have := (h.lists false p rfl v hvl).mp ho
            simp [hl] at this
          by_cases hvj : ∃ j, v = .inst j
          · obtain ⟨j, rfl⟩ := hvj
            have := (h.insts j).mp ho
            simp [ARep.parts, hi] at this
          · have := (h.other v hvr hvl (fun j hj => hvj ⟨j, hj⟩)).mp ho
            simp [ARep.parts, ho'] at this
  · intro hn
    rcases a with p | r | ⟨f, p⟩
    · obtain ⟨o, ho, -⟩ := h.top.mp ⟨p, rfl⟩
      exact (hn o ho).elim
    · exact (hn _ (((h.single r rfl).2 _).mpr rfl)).elim
    · have hf : f = false := by
        cases f with
        | false => rfl
        | true =>
          obtain ⟨o, ho, -⟩ := (h.plain true p rfl).2.mpr rfl
          exact (hn o ho).elim
      subst hf
      have hl : p.lists = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv =>
        hn _ ((h.lists false p rfl v (h.listsLike v hv)).mpr hv)
      have hi : p.insts = [] := List.eq_nil_iff_forall_not_mem.mpr fun j hj =>
        hn _ ((h.insts j).mpr hj)
      have ho : p.other = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
        obtain ⟨hr, hl', hj⟩ := h.otherKind v hv
        exact hn _ ((h.other v hr hl' hj).mpr hv)
      simp [ARep.isNone, AParts.isEmpty, hl, hi, ho]

theorem exact_empty : Exact (Clo (fun _ => False)) ARep.empty := by
  have hn : ¬ Spread (fun _ : Outcome => False) := by
    rintro (⟨_, h, _⟩ | ⟨_, _, h, _⟩) <;> exact h
  refine exact_congr (fun o => (clo_of_not hn o).symm) ?_
  exact
    { top := ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, h, _⟩ => h.elim⟩
      single := fun r hr => by cases hr
      plain := fun f p hp => by
        cases hp
        exact ⟨fun _ _ h => h, ⟨fun ⟨_, h, _⟩ => h.elim, fun h => (by cases h)⟩⟩
      lists := fun f p hp v _ => by
        cases hp
        simp [AParts.empty]
      listsLike := fun v hv => by simp [ARep.empty, ARep.parts, AParts.empty] at hv
      topLists := fun p hp => by cases hp
      insts := fun j => by simp [ARep.empty, ARep.parts, AParts.empty]
      other := fun v _ _ _ => by simp [ARep.empty, ARep.parts, AParts.empty]
      otherKind := fun v hv => by simp [ARep.empty, ARep.parts, AParts.empty] at hv }

/-- **The rep of `abstract_member`**: the join of the reps of the member places, in any order, is
exact for the closure of the outcomes of the places. -/
theorem memberRep_exact {eqv : Value → Value → Bool}
    (heqv : ∀ r s, r.Rigid → s.Rigid → (eqv r s = true ↔ r = s)) {R : Place → ARec} :
    ∀ (ps : List Place) (acc : ARep) (T : Outcome → Prop), (∀ ρ ∈ ps, Late.ARec.Rep w ρ (R ρ)) →
      Exact (Clo T) acc →
      Exact (Clo (fun o => T o ∨ ∃ ρ ∈ ps, Late.MayOut w ρ o)) (memberRep eqv R ps acc)
  | [], acc, T, _, h => exact_congr (clo_congr (fun o => by simp)) h
  | ρ :: ps, acc, T, hA, h => by
    have hρ := hA ρ List.mem_cons_self
    have hstep : Exact (Clo (fun o => T o ∨ Late.MayOut w ρ o))
        (if (R ρ).rep.isNone then acc else ARep.join eqv acc (R ρ).rep) := by
      split
      · rename_i hn
        have hno := (exact_isNone (rep_exact hρ)).mp hn
        exact exact_congr (clo_congr (fun o => by simp [hno o])) h
      · exact join_exact_clo heqv h (exact_clo (rep_exact hρ))
    refine exact_congr (clo_congr (fun o => ?_))
      (memberRep_exact heqv ps _ _ (fun ρ' h' => hA ρ' (List.mem_cons_of_mem _ h')) hstep)
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

/-- The reads of `AStep.member` at `π`: the operand and the member place, when the member place may
have an outcome. -/
def MemberRead (w : Late.World) (π ρ : Place) : Prop :=
  ∃ Φ e l ds ty j D m o, π = ⟨Φ, .project e l ds ty⟩ ∧ Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) ∧
    w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
    Late.MayOut w ⟨j.frame l, m.expr⟩ o ∧ (ρ = ⟨Φ, e⟩ ∨ ρ = ⟨j.frame l, m.expr⟩)

/-- The member places of the instances of a list (`abstract_member`): each instance that the
operand may be gives the place of its member. -/
theorem memberOut_iff {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    {ps : List Place}
    (hps : ∀ ρ, ρ ∈ ps ↔ ∃ j D m, Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) ∧
      w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧ ρ = ⟨j.frame l, m.expr⟩)
    (o : Outcome) :
    MemberOut w ⟨Φ, .project e l ds ty⟩ o ↔ ∃ ρ ∈ ps, Late.MayOut w ρ o := by
  constructor
  · rintro ⟨Φ', e', l', ds', ty', j, D, m, he, hj, hD, hm, ho⟩
    cases he
    exact ⟨_, (hps _).mpr ⟨j, D, m, hj, hD, hm, rfl⟩, ho⟩
  · rintro ⟨ρ, hρ, ho⟩
    obtain ⟨j, D, m, hj, hD, hm, rfl⟩ := (hps ρ).mp hρ
    exact ⟨_, _, _, _, _, j, D, m, rfl, hj, hD, hm, ho⟩

/-- **The rep of `abstract_member`** is exact for the outcomes of `AStep.member`. -/
theorem member_exact {eqv : Value → Value → Bool}
    (heqv : ∀ r s, r.Rigid → s.Rigid → (eqv r s = true ↔ r = s)) {R : Place → ARec} {Φ : Frame}
    {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {ps : List Place}
    (hps : ∀ ρ, ρ ∈ ps ↔ ∃ j D m, Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) ∧
      w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧ ρ = ⟨j.frame l, m.expr⟩)
    (hA : ∀ ρ ∈ ps, Late.ARec.Rep w ρ (R ρ)) :
    Exact (Clo (MemberOut w ⟨Φ, .project e l ds ty⟩)) (memberRep eqv R ps ARep.empty) := by
  refine exact_congr (clo_congr (fun o => ?_)) (memberRep_exact heqv ps _ _ hA exact_empty)
  rw [memberOut_iff hps]
  simp

/-- **The representation premises at a projection**: the join of the search and of `abstract_member`. -/
theorem project_exact {A : Annotations} (H : TS.Hyp w A) {R : Place → ARec}
    {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (hcut : ¬ w.CutAt Φ e) (hsuf : Sufficient w R ⟨Φ, .project e l ds ty⟩)
    (hA : ∀ M rs o, Step w.ctx M ⟨Φ, .project e l ds ty⟩ rs o → Valid w M rs →
      ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ))
    {eqv : Value → Value → Bool} (heqv : ∀ r s, r.Rigid → s.Rigid → (eqv r s = true ↔ r = s))
    {st₁ st₂ : ARep} (hst₁ : Exact (Clo (WitOut w R .pass ⟨Φ, .project e l ds ty⟩)) st₁)
    (hst₂ : Exact (Clo (MemberOut w ⟨Φ, .project e l ds ty⟩)) st₂) :
    Exact (Clo (Union (StepPart w ⟨Φ, .project e l ds ty⟩) (MemberOut w ⟨Φ, .project e l ds ty⟩)))
        (ARep.join eqv st₁ st₂) ∧
      (∀ o, Union (StepPart w ⟨Φ, .project e l ds ty⟩) (MemberOut w ⟨Φ, .project e l ds ty⟩) o →
        Late.MayOut w ⟨Φ, .project e l ds ty⟩ o) ∧
      (∀ o, StepOut w ⟨Φ, .project e l ds ty⟩ o →
        Union (StepPart w ⟨Φ, .project e l ds ty⟩) (MemberOut w ⟨Φ, .project e l ds ty⟩) o ∨
          GivenOut w ⟨Φ, .project e l ds ty⟩ o) ∧
      (∀ ρ, WitRead w R .pass ⟨Φ, .project e l ds ty⟩ ρ ∨ MemberRead w ⟨Φ, .project e l ds ty⟩ ρ ↔
        ∃ M rs o, Late.AStepOwn w M ⟨Φ, .project e l ds ty⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) := by
  have hk : Searched (Expr.project e l ds ty) := trivial
  have hc : ∀ l' b, (Expr.project e l ds ty).bodyOp? = some (l', b) →
      ¬ w.Changes ⟨Φ, l'⟩ := fun l' b hb => by cases hb
  have hl : ∀ x, (Expr.project e l ds ty).through? = some x → ¬ w.CutAt Φ x := by
    intro x hx
    cases hx
    exact hcut
  obtain ⟨hws, hsw, hmay, hrd⟩ := stepPart_facts H (π := ⟨Φ, .project e l ds ty⟩) hk hl hsuf hA
  -- the one-entry memo of a member place
  have one : ∀ (mp : Place) (o : Outcome), Late.MayOut w mp o → ∀ rs : List Place,
      Valid w (fun x => if x = mp then some o else none) rs := by
    intro mp o ho rs r _ o' hr
    by_cases hx : r = mp
    · subst hx
      simp only [ite_true] at hr
      cases hr
      exact ho
    · simp [hx] at hr
  refine ⟨join_exact_clo heqv (exact_transfer hst₁ hws hsw) hst₂, ?_, ?_, fun ρ => ⟨?_, ?_⟩⟩
  · rintro o (ho | ⟨Φ', e', l', ds', ty', j, D, m, he, hj, hD, hm, ho⟩)
    · exact hmay o ho
    · cases he
      exact Late.MayOut.step (Late.AStep.member (M := fun x => if x = ⟨j.frame l, m.expr⟩ then some o else none)
        hj hD hm (by simp) (fun h => absurd h hcut)) (one _ o ho _)
  · rintro o ⟨M, rs, h, hV⟩
    cases h with
    | step hs he _ => exact Or.inl (Or.inl ⟨M, rs, hs, he, hV⟩)
    | member hj hD hm hM =>
      exact Or.inl (Or.inr ⟨_, _, _, _, _, _, _, _, rfl, hj, hD, hm,
        hV _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hM⟩)
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · rintro (hw | ⟨Φ', e', l', ds', ty', j, D, m, o, he, hj, hD, hm, ho, hρ⟩)
    · obtain ⟨M, rs, o, hs, he, hV, hρ⟩ := (hrd ρ).mp hw
      exact ⟨M, rs, o, Late.AStepOwn.step hs he hc fun x hx h => absurd h (hl x hx), hV, hρ⟩
    · cases he
      refine ⟨fun x => if x = ⟨j.frame l, m.expr⟩ then some o else none, _, o,
        Late.AStepOwn.member hj hD hm (by simp) (fun h => absurd h hcut), one _ o ho _, ?_⟩
      rcases hρ with rfl | rfl <;> simp
  · rintro ⟨M, rs, o, h, hV, hρ⟩
    cases h with
    | step hs he _ => exact Or.inl ((hrd ρ).mpr ⟨M, rs, o, hs, he, hV, hρ⟩)
    | member hj hD hm hM =>
      refine Or.inr ⟨_, _, _, _, _, _, _, _, o, rfl, hj, hD, hm,
        hV _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hM, ?_⟩
      simpa using hρ
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

end AbsStep

end Lemma.Ir
