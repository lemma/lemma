module

public import Proofs.QueryTwoMergeBase

/-! Part OE of goal 5, run 13: **a rule reads the same places over a memo that changes outcomes it
does not read on past** (`step_shift`), the rule-by-rule part of `TypedPrefix`.

`Shift c B M M'`: every outcome of `M` is kept in `M'` or changed for one with no value, and a
changed outcome is no instance and no list (what `project`, the list operators, the walk to an
instance and `Keys` read on past), no boolean at a place of `B` (the conditions of `choose` and
`find`, the operands of `and`, `or`, `any` and `all`), and not the violation `present` that the rule
of its place raises (what `PathRead.missing` reads on past). Over such a memo every rule reads the
same places (`step_shift`): a rule reads on past an outcome only when it is a value of one of those
kinds, past a boolean only at a place of `B`, and past an outcome with no value whatever it is (a
strict operator, `Keys`, `GetJunction`); a strict operator, `sizeOut` and a junction give an outcome
for every operand. Nothing here is about a world. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeShift

open QueryDepthW.QueryTwo

/-- A `given` with no fallback whose key the request does not give: the only places at which
`Shift` may change a list (a supplied list there is no outcome of the rule). -/
def GivenNone (c : Ctx) (r : Place) : Prop :=
  ∃ l, r.expr = .given l none ∧ c.req (r.frame.instance.path ++ [.label l]) = none

/-- Every `given` is of the label of its member (what `Reports.givenLabelMismatch` rejects). -/
def Labeled (P : Program) : Prop :=
  ∀ (d : Nat) (D : Definition) (l : Nat) (m : MemberDecl) (l' : Nat) (fb : Option Expr),
    P.definitions[d]? = some D → D.member l = some m → m.expr = .given l' fb → l' = l

/-- An outcome kept, or changed for one with no value from an outcome that is no instance. -/
def ShO (o o' : Outcome) : Prop := o' = o ∨ (o'.NoValue ∧ ∀ j, o ≠ .val (.inst j))

/-- **A change of a memo that no rule reads on past**: every outcome kept, or changed for one with
no value from one that is no instance, a list only at a place of `GivenNone`, no boolean at a place
of `B`, and not the violation `present` of its place. -/
def Shift (c : Ctx) (B : Place → Prop) (M M' : Memo) : Prop :=
  ∀ r o, M r = some o → ∃ o', M' r = some o' ∧
    (o' = o ∨ (o'.NoValue ∧ (∀ j, o ≠ .val (.inst j)) ∧
      (∀ v, o = .val v → v.asList? ≠ none → GivenNone c r) ∧
      (B r → ∀ x, o ≠ .val (.bool x)) ∧ o ≠ c.raise r.frame .present))

variable {c : Ctx} {B : Place → Prop} {M M' : Memo}

theorem ShO.near {o o' : Outcome} (h : ShO o o') : Near o' o := by
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

theorem shift_sho (hS : Shift c B M M') {r : Place} {o : Outcome} (h : M r = some o) :
    ∃ o', M' r = some o' ∧ ShO o o' := by
  obtain ⟨o', h', e⟩ := hS r o h
  rcases e with e | ⟨hn, hk, -⟩
  · exact ⟨o', h', Or.inl e⟩
  · exact ⟨o', h', Or.inr ⟨hn, hk⟩⟩

theorem sho_inst {j : Instance} {o' : Outcome} (h : ShO (.val (.inst j)) o') :
    o' = .val (.inst j) := by
  rcases h with h | ⟨-, hk⟩
  · exact h
  · exact absurd rfl (hk j)

theorem sho_noValue {o o' : Outcome} (h : ShO o o') (hn : o.NoValue) : o'.NoValue := by
  rcases h with rfl | ⟨h, -⟩
  · exact hn
  · exact h

theorem shift_inst (hS : Shift c B M M') {r : Place} {j : Instance}
    (h : M r = some (.val (.inst j))) : M' r = some (.val (.inst j)) := by
  obtain ⟨o', h', e⟩ := shift_sho hS h
  rw [h', sho_inst e]

theorem shift_list (hS : Shift c B M M') {r : Place} (hG : ¬ GivenNone c r) {v : Value}
    {ts : List Thunk} (hv : v.asList? = some ts) (h : M r = some (.val v)) :
    M' r = some (.val v) := by
  obtain ⟨o', h', e⟩ := hS r _ h
  rcases e with e | ⟨-, -, hl, -⟩
  · rw [h', e]
  · exact absurd (hl v rfl (by rw [hv]; simp)) hG

theorem shift_bool (hS : Shift c B M M') {r : Place} (hB : B r) {x : Bool}
    (h : M r = some (.val (.bool x))) : M' r = some (.val (.bool x)) := by
  obtain ⟨o', h', e⟩ := hS r _ h
  rcases e with e | ⟨-, -, -, hb, -⟩
  · rw [h', e]
  · exact absurd rfl (hb hB x)

theorem shift_present (hS : Shift c B M M') {r : Place}
    (h : M r = some (c.raise r.frame .present)) : M' r = some (c.raise r.frame .present) := by
  obtain ⟨o', h', e⟩ := hS r _ h
  rcases e with e | ⟨-, -, -, -, hp⟩
  · rw [h', e]
  · exact absurd rfl hp

/-! ## The ways of reading -/

theorem forces_shift (hS : Shift c B M M') {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) : ∃ o', Forces M' t rt o' ∧ ShO o o' := by
  cases h with
  | ready => exact ⟨_, Forces.ready, Or.inl rfl⟩
  | pending hm =>
    obtain ⟨o', h', e⟩ := shift_sho hS hm
    exact ⟨o', Forces.pending h', e⟩

theorem gets_shift (hS : Shift c B M M') {ps : List Place} {os : List Outcome}
    (h : Gets M ps os) : ∃ os', Gets M' ps os' ∧ List.Forall₂ ShO os os' := by
  induction h with
  | nil => exact ⟨[], Gets.nil, List.Forall₂.nil⟩
  | cons hm _ ih =>
    obtain ⟨os', hg, hf⟩ := ih
    obtain ⟨o', h', e⟩ := shift_sho hS hm
    exact ⟨_, Gets.cons h' hg, List.Forall₂.cons e hf⟩

theorem forall₂_near {os os' : List Outcome} (h : List.Forall₂ ShO os os') :
    List.Forall₂ Near os' os := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons e _ ih => exact List.Forall₂.cons e.near ih

/-- A strict operator over shifted operands gives an outcome. -/
theorem strict_shift {os os' : List Outcome} (h : List.Forall₂ Near os' os)
    {f : List Value → Option Outcome} {o : Outcome} (ho : strict os f = some o) :
    ∃ o', strict os' f = some o' :=
  let ⟨o', h', _⟩ := strict_near ho (near_all h)
  ⟨o', h'⟩

theorem forall₂_append {α β : Type} {R : α → β → Prop} {a b : List α} {a' b' : List β}
    (h1 : List.Forall₂ R a a') (h2 : List.Forall₂ R b b') : List.Forall₂ R (a ++ b) (a' ++ b') := by
  induction h1 with
  | nil => exact h2
  | cons e _ ih => exact List.Forall₂.cons e ih

/-- The size places of shifted outcomes are those of the outcomes. -/
theorem sizePlaces_shift {os os' : List Outcome} (h : List.Forall₂ ShO os os') :
    ∀ names : List (Nat × Nat), sizePlaces names os' = sizePlaces names os := by
  induction h with
  | nil => intro names; cases names <;> rfl
  | @cons o o' os os' e _ ih =>
    intro names
    cases names with
    | nil => rfl
    | cons n names =>
      have ih' := ih names
      unfold sizePlaces at ih' ⊢
      rw [List.zip_cons_cons, List.zip_cons_cons, List.filterMap_cons, List.filterMap_cons, ih']
      rcases e with rfl | ⟨hn, hk⟩
      · rfl
      · cases o' with
        | val v => exact absurd rfl (hn v)
        | violation S hS' =>
          cases o with
          | val v =>
            cases v with
            | inst j => exact absurd rfl (hk j)
            | _ => rfl
          | violation => rfl

theorem getJunction_shift (hS : Shift c B M M') {b : Bool} {ps rs : List Place}
    {os : List Outcome} (h : GetJunction M b ps rs os) (hB : ∀ p ∈ ps, B p) :
    ∃ os', GetJunction M' b ps rs os' := by
  induction h with
  | nil => exact ⟨_, GetJunction.nil⟩
  | @hit π ps o hm hd =>
    have e := isBool_true_eq hd
    subst e
    exact ⟨_, GetJunction.hit (shift_bool hS (hB π (by simp)) hm) hd⟩
  | @next π ps rs o os hm hd _ ih =>
    obtain ⟨os', h'⟩ := ih fun p hp => hB p (by simp [hp])
    obtain ⟨o', ho', e⟩ := shift_sho hS hm
    rcases e with rfl | ⟨hn, -⟩
    · exact ⟨_, GetJunction.next ho' hd h'⟩
    · exact ⟨_, GetJunction.next ho' (noValue_isBool _ hn) h'⟩

theorem chooses_shift (hS : Shift c B M M') {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o)
    (hB : ∀ cb ∈ bs, B ⟨Φ, cb.1⟩) : ∃ o', Chooses M' Φ bs d rs o' := by
  induction h with
  | default hm =>
    obtain ⟨o', h', -⟩ := shift_sho hS hm
    exact ⟨_, Chooses.default h'⟩
  | isTrue hc hb =>
    obtain ⟨o', h', -⟩ := shift_sho hS hb
    exact ⟨_, Chooses.isTrue (shift_bool hS (hB (_, _) List.mem_cons_self) hc) h'⟩
  | isFalse hc _ ih =>
    obtain ⟨o', h'⟩ := ih fun cb hcb => hB cb (by simp [hcb])
    exact ⟨_, Chooses.isFalse (shift_bool hS (hB (_, _) List.mem_cons_self) hc) h'⟩
  | other hc hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hc
    exact ⟨_, Chooses.other h' (sho_noValue e hn)⟩

theorem finds_shift (hS : Shift c B M M') {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o)
    (hB : ∀ t j, B ⟨Φ.extend op t j, cond⟩) : ∃ o', Finds c M' op Φ cond k ts rs o' := by
  induction h with
  | nil => exact ⟨_, Finds.nil⟩
  | isTrue hc hf =>
    obtain ⟨o', hf', -⟩ := forces_shift hS hf
    exact ⟨_, Finds.isTrue (shift_bool hS (hB _ _) hc) hf'⟩
  | isFalse hc _ ih =>
    obtain ⟨o', h'⟩ := ih
    exact ⟨_, Finds.isFalse (shift_bool hS (hB _ _) hc) h'⟩
  | other hc hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hc
    exact ⟨_, Finds.other h' (sho_noValue e hn)⟩

theorem keys_shift (hS : Shift c B M M') {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) : ∃ os', Keys c M' ts rs os' ∧ List.Forall₂ ShO os os' := by
  induction h with
  | nil => exact ⟨_, Keys.nil, List.Forall₂.nil⟩
  | cons hf hp hg _ ih =>
    obtain ⟨os', hK, he⟩ := ih
    obtain ⟨o', hf', e⟩ := forces_shift hS hf
    have e' := sho_inst e
    subst e'
    obtain ⟨oks', hg', hn'⟩ := gets_shift hS hg
    exact ⟨_, Keys.cons hf' hp hg' hK, List.Forall₂.cons (Or.inl rfl) (forall₂_append hn' he)⟩
  | none hf hn _ ih =>
    obtain ⟨os', hK, he⟩ := ih
    obtain ⟨o', hf', e⟩ := forces_shift hS hf
    exact ⟨_, Keys.none hf' (sho_noValue e hn) hK, List.Forall₂.cons e he⟩

theorem instanceAt_path {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : i.path = q := by
  cases h with
  | root hq => subst hq; rfl
  | app _ _ _ hp _ => exact hp
  | row _ _ _ _ _ _ hp _ => exact hp

theorem pathMade_prefix {q p s : Key} (h : c.PathMade q) (hq : q = p ++ s) : c.PathMade p := by
  intro q' l j rest hp
  exact h q' l j (rest ++ s) (by rw [hq, hp]; simp)

/-- The walk to an instance at a path the request makes reads the same places: every list it reads
on past is of a member whose key the request gives rows of, so no place of `GivenNone`. -/
theorem instanceAt_shift (hS : Shift c B M M') (hlab : Labeled c.prog) {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) (hm : c.PathMade q) : InstanceAt c M' q i rs := by
  induction h with
  | root hq => exact InstanceAt.root hq
  | app _ he hm' hp hq ih =>
    exact InstanceAt.app (ih (pathMade_prefix hm hq)) he (shift_inst hS hm') hp hq
  | @row q p i r l k D m ts t rs rt hi hD hmm hm' ht hf hp hq ih =>
    obtain ⟨o', hf', e⟩ := forces_shift hS hf
    rw [sho_inst e] at hf'
    have hG : ¬ GivenNone c ⟨i.frame l, m.expr⟩ := by
      rintro ⟨l', hmx, hr⟩
      have e := hlab _ _ _ _ _ _ hD hmm hmx
      subst e
      obtain ⟨n, hn, -⟩ := hm p l' (k + 1) [] (by rw [hq]; simp)
      have hip := instanceAt_path hi
      simp only [Instance.frame, Frame.instance] at hr
      rw [hip, hn] at hr
      cases hr
    exact InstanceAt.row (ih (pathMade_prefix hm hq)) hD hmm (shift_list hS hG rfl hm') ht hf' hp hq

theorem pathRead_shift (hS : Shift c B M M') (hlab : Labeled c.prog) {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) : PathRead c M' q o rs := by
  cases h with
  | inst hi hm => exact PathRead.inst (instanceAt_shift hS hlab hi hm) hm
  | missing hi hm hD hmm hg hb hr hq h =>
    exact PathRead.missing (instanceAt_shift hS hlab hi hm) hm hD hmm hg hb hr hq (shift_present hS h)

theorem pathsReadW_shift (hS : Shift c B M M') (hlab : Labeled c.prog) {w : Outcome} {qs : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsReadW c M w qs os rs) : PathsReadW c M' w qs os rs := by
  induction h with
  | nil => exact PathsReadW.nil
  | read hok h _ ih => exact PathsReadW.read hok (pathRead_shift hS hlab h) ih
  | wrong hw _ ih => exact PathsReadW.wrong hw ih

theorem forall₂_refl_near (os : List Outcome) : List.Forall₂ Near os os := by
  induction os with
  | nil => exact List.Forall₂.nil
  | cons o os ih => exact List.Forall₂.cons (Or.inl rfl) ih

mutual

theorem readsSup_shift (hS : Shift c B M M') (hlab : Labeled c.prog) {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o) :
    ∃ o', ReadsSup c M' Φ i l Tm T rv rs o' ∧ Near o' o := by
  cases h with
  | wrong hn => exact ⟨_, ReadsSup.wrong hn, Or.inl rfl⟩
  | bool => exact ⟨_, ReadsSup.bool, Or.inl rfl⟩
  | num hf => exact ⟨_, ReadsSup.num hf, Or.inl rfl⟩
  | text hs => exact ⟨_, ReadsSup.text hs, Or.inl rfl⟩
  | amount hs hj hg ho =>
    obtain ⟨osS', hg', hn⟩ := gets_shift hS hg
    obtain ⟨o', ho', e⟩ := strict_near ho
      (near_all (forall₂_append (forall₂_refl_near _) (forall₂_near hn)))
    exact ⟨o', ReadsSup.amount hs (pathsReadW_shift hS hlab hj) hg' ho', e⟩
  | ratio hs ho => exact ⟨_, ReadsSup.ratio hs ho, Or.inl rfl⟩
  | range hs ha hb ho =>
    obtain ⟨oa', ha', ea⟩ := readsSup_shift hS hlab ha
    obtain ⟨ob', hb', eb⟩ := readsSup_shift hS hlab hb
    obtain ⟨o', ho', e⟩ := strict_near ho
      (near_all (List.Forall₂.cons ea (List.Forall₂.cons eb List.Forall₂.nil)))
    exact ⟨o', ReadsSup.range hs ha' hb' ho', e⟩
  | list hs hi ho =>
    obtain ⟨os', hi', hn⟩ := readsItems_shift hS hlab hi
    obtain ⟨o', ho', e⟩ := strict_near ho (near_all hn)
    exact ⟨o', ReadsSup.list hs hi' ho', e⟩
  | rowsInst hS' => exact ⟨_, ReadsSup.rowsInst hS', Or.inl rfl⟩
  | rowsRow => exact ⟨_, ReadsSup.rowsRow, Or.inl rfl⟩

theorem readsItems_shift (hS : Shift c B M M') (hlab : Labeled c.prog) {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) :
    ∃ os', ReadsItems c M' Φ i l Tm e xs rs os' ∧ List.Forall₂ Near os' os := by
  cases h with
  | nil => exact ⟨_, ReadsItems.nil, List.Forall₂.nil⟩
  | cons hx hr =>
    obtain ⟨o', hx', e1⟩ := readsSup_shift hS hlab hx
    obtain ⟨os', hr', e2⟩ := readsItems_shift hS hlab hr
    exact ⟨_, ReadsItems.cons hx' hr', List.Forall₂.cons e1 e2⟩

end

/-! ## The rule of a place -/

/-- The places a rule reads as a boolean that decides what it reads next: the conditions of
`choose` and `find`, the operands of `and` and `or`, and the conditions of `any` and `all`. -/
inductive CondPlace : Place → Place → Prop where
  | choose {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty} {cb : Expr × Expr}
      (h : cb ∈ bs) : CondPlace ⟨Φ, .choose d bs ty⟩ ⟨Φ, cb.1⟩
  | and {Φ : Frame} {es : List Expr} {e : Expr} (h : e ∈ es) : CondPlace ⟨Φ, .and es⟩ ⟨Φ, e⟩
  | or {Φ : Frame} {es : List Expr} {e : Expr} (h : e ∈ es) : CondPlace ⟨Φ, .or es⟩ ⟨Φ, e⟩
  | find {Φ : Frame} {l cond : Expr} {t : Thunk} {j : Nat} :
      CondPlace ⟨Φ, .find l cond⟩ ⟨Φ.extend (.find l cond) t j, cond⟩
  | any {Φ : Frame} {l cond : Expr} {t : Thunk} {j : Nat} :
      CondPlace ⟨Φ, .any l cond⟩ ⟨Φ.extend (.any l cond) t j, cond⟩
  | all {Φ : Frame} {l cond : Expr} {t : Thunk} {j : Nat} :
      CondPlace ⟨Φ, .all l cond⟩ ⟨Φ.extend (.all l cond) t j, cond⟩

theorem mem_elementPlaces {op : Expr} {Φ : Frame} {ts : List Thunk} {e : Expr} {p : Place}
    (h : p ∈ elementPlaces op Φ ts e) : ∃ t j, p = ⟨Φ.extend op t j, e⟩ := by
  unfold elementPlaces at h
  obtain ⟨j, hj, hp⟩ := List.mem_mapIdx.mp h
  exact ⟨_, _, hp.symm⟩

/-- A part of an expression that is no `given` is no place of `GivenNone`. -/
theorem notGivenNone {Φ : Frame} {x : Expr} (h : ¬ x.IsGiven) : ¬ GivenNone c ⟨Φ, x⟩ := by
  rintro ⟨l, he, -⟩
  simp only at he
  subst he
  exact h trivial

/-- **Over a memo that changes no outcome the rule reads on past, the rule reads the same places**
(`Shift` with the conditions of the place among `B`, in a program whose `given`s are of the labels
of their members, at a place whose parts are no `given`). -/
theorem step_shift (hS : Shift c B M M') (hlab : Labeled c.prog) {π : Place} {rs : List Place}
    {o : Outcome} (hB : ∀ r, CondPlace π r → B r) (hng : ∀ x ∈ π.expr.parts, ¬ x.IsGiven)
    (h : Step c M π rs o) : ∃ o', Step c M' π rs o' := by
  cases h with
  | boolean => exact ⟨_, Step.boolean⟩
  | number => exact ⟨_, Step.number⟩
  | text => exact ⟨_, Step.text⟩
  | self => exact ⟨_, Step.self⟩
  | «name» hD hm h =>
    obtain ⟨o', h', -⟩ := shift_sho hS h
    exact ⟨_, Step.name hD hm h'⟩
  | binder ht h =>
    obtain ⟨o', h', -⟩ := forces_shift hS h
    exact ⟨_, Step.binder ht h'⟩
  | project he hD hm h =>
    obtain ⟨o', h', -⟩ := shift_sho hS h
    exact ⟨_, Step.project (shift_inst hS he) hD hm h'⟩
  | projectNone he hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS he
    exact ⟨_, Step.projectNone h' (sho_noValue e hn)⟩
  | apply => exact ⟨_, Step.apply⟩
  | givenBound hb h =>
    obtain ⟨o', h', -⟩ := forces_shift hS h
    exact ⟨_, Step.givenBound hb h'⟩
  | givenSupplied hb hD hm hr h =>
    obtain ⟨o', h', -⟩ := readsSup_shift hS hlab h
    exact ⟨_, Step.givenSupplied hb hD hm hr h'⟩
  | givenFallback hb hr h =>
    obtain ⟨o', h', -⟩ := shift_sho hS h
    exact ⟨_, Step.givenFallback hb hr h'⟩
  | givenPresent hb hr => exact ⟨_, Step.givenPresent hb hr⟩
  | unit h hs ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    have hsz := sizePlaces_shift hn
    rw [← hsz] at hs ⊢
    obtain ⟨osS', hs', hnS⟩ := gets_shift hS hs
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_append (forall₂_near hn) (forall₂_near hnS)) ho
    exact ⟨_, Step.unit h' hs' ho'⟩
  | sizeOf hΦ hD he h ho =>
    obtain ⟨oe', h', e⟩ := shift_sho hS h
    rcases e with rfl | ⟨hn, -⟩
    · exact ⟨_, Step.sizeOf hΦ hD he h' ho⟩
    · cases oe' with
      | val v => exact absurd rfl (hn v)
      | violation S hS' => exact ⟨_, Step.sizeOf hΦ hD he h' rfl⟩
  | prim h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.prim h' ho'⟩
  | range h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.range h' ho'⟩
  | lower h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.lower h' ho'⟩
  | upper h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.upper h' ho'⟩
  | member h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.member h' ho'⟩
  | «and» h ho =>
    obtain ⟨os', h'⟩ := getJunction_shift hS h fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      exact hB _ (CondPlace.and he)
    obtain ⟨o', ho'⟩ := junction_some false os'
    exact ⟨_, Step.and h' ho'⟩
  | «or» h ho =>
    obtain ⟨os', h'⟩ := getJunction_shift hS h fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      exact hB _ (CondPlace.or he)
    obtain ⟨o', ho'⟩ := junction_some true os'
    exact ⟨_, Step.or h' ho'⟩
  | choose h =>
    obtain ⟨o', h'⟩ := chooses_shift hS h fun cb hcb => hB _ (CondPlace.choose (List.mem_reverse.mp hcb))
    exact ⟨_, Step.choose h'⟩
  | violate h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.violate h' ho'⟩
  | list => exact ⟨_, Step.list⟩
  | append h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.append h' ho'⟩
  | map hl hv => exact ⟨_, Step.map (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv⟩
  | mapNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.mapNone h' (sho_noValue e hn)⟩
  | filter hl hv h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.filter (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv h' ho'⟩
  | filterNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.filterNone h' (sho_noValue e hn)⟩
  | sort hl hv h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.sort (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv h' ho'⟩
  | sortNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.sortNone h' (sho_noValue e hn)⟩
  | find hl hv h =>
    obtain ⟨o', h'⟩ := finds_shift hS h fun t j => hB _ CondPlace.find
    exact ⟨_, Step.find (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv h'⟩
  | findNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.findNone h' (sho_noValue e hn)⟩
  | any hl hv h ho =>
    obtain ⟨os', h'⟩ := getJunction_shift hS h fun p hp => by
      obtain ⟨t, j, rfl⟩ := mem_elementPlaces hp
      exact hB _ CondPlace.any
    obtain ⟨o', ho'⟩ := junction_some true os'
    exact ⟨_, Step.any (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv h' ho'⟩
  | anyNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.anyNone h' (sho_noValue e hn)⟩
  | all hl hv h ho =>
    obtain ⟨os', h'⟩ := getJunction_shift hS h fun p hp => by
      obtain ⟨t, j, rfl⟩ := mem_elementPlaces hp
      exact hB _ CondPlace.all
    obtain ⟨o', ho'⟩ := junction_some false os'
    exact ⟨_, Step.all (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv h' ho'⟩
  | allNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.allNone h' (sho_noValue e hn)⟩
  | sum hl hv h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.sum (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv h' ho'⟩
  | sumNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.sumNone h' (sho_noValue e hn)⟩
  | product hl hv h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.product (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv h' ho'⟩
  | productNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.productNone h' (sho_noValue e hn)⟩
  | top h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.top h' ho'⟩
  | first hl hv h =>
    obtain ⟨o', h', -⟩ := forces_shift hS h
    exact ⟨_, Step.first (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv h'⟩
  | firstEmpty hl hv => exact ⟨_, Step.firstEmpty (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv⟩
  | firstNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.firstNone h' (sho_noValue e hn)⟩
  | last hl hv ht h =>
    obtain ⟨o', h', -⟩ := forces_shift hS h
    exact ⟨_, Step.last (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv ht h'⟩
  | lastEmpty hl hv => exact ⟨_, Step.lastEmpty (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv⟩
  | lastNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.lastNone h' (sho_noValue e hn)⟩
  | unique hl hv h ho =>
    obtain ⟨os', h', hn⟩ := keys_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.unique (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv h' ho'⟩
  | uniqueNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.uniqueNone h' (sho_noValue e hn)⟩
  | index hl hv h ho =>
    obtain ⟨os', h', hn⟩ := keys_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.index (shift_list hS (notGivenNone (hng _ (by simp [Expr.parts]))) hv hl) hv h' ho'⟩
  | indexNone hl hn =>
    obtain ⟨o', h', e⟩ := shift_sho hS hl
    exact ⟨_, Step.indexNone h' (sho_noValue e hn)⟩
  | lookup h ho =>
    obtain ⟨os', h', hn⟩ := gets_shift hS h
    obtain ⟨o', ho'⟩ := strict_shift (forall₂_near hn) ho
    exact ⟨_, Step.lookup h' ho'⟩

end OutcomeShift

end Lemma.Ir
