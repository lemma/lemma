module

public import Proofs.QueryAbsStepKeys
public import Proofs.QueryFamilyReady

/-! The join of
records, and the outcomes of the record that `compute` of `world.rs` builds.

- `Clo S`: the closure of a set of outcomes under `MayOut.free` and `MayOut.split`, in closed form:
  `S`, and every violation and rigid value when `S` has a `present` source or two outcomes apart.
- `Exact S a`: the rep `a` is exact for the set `S`: the fields of `ARec.Rep` that are about the
  outcomes of the place (`top`, `single`, `plain`, `lists`, `listsLike`, `topLists`, `insts`,
  `other`, `otherKind`), with `S` for `MayOut w π`. `rep_exact`, `rep_ofExact`: that is what
  `ARec.Rep` says of the rep.
- `join_exact`, `join_exact_clo`: `ARep.join` of exact reps is exact for the closure of the
  union (`Rep::join`).
- `ofOutcome`, `ofOutcome_exact`: the rep of one outcome (`Rep::of_outcome`).
- `aComputeRep`, `aComputeRep_exact`: the rep that `compute` builds from the rep of the abstract
  step and the records of the places it reads, and its exactness for `MayOut w π`. -/

@[expose] public section

namespace Lemma.Ir

namespace RecordJoin

open Classical
open QueryDepthW Family

variable {w : Late.World}

/-! ## Closed sets of outcomes -/

/-- An outcome that `MayOut.free` and `MayOut.split` may give: a violation or a rigid value. -/
def RV (o : Outcome) : Prop := ∀ v, o = .val v → v.Rigid

/-- A set of outcomes that `MayOut.free` or `MayOut.split` applies to: it has an outcome with a
`present` source, or two outcomes apart. -/
def Spread (S : Outcome → Prop) : Prop :=
  (∃ o, S o ∧ o.HasPresent) ∨ ∃ o₁ o₂, S o₁ ∧ S o₂ ∧ o₁.Apart o₂

/-- The closure of a set of outcomes under `MayOut.free` and `MayOut.split`: the set, and every
violation and rigid value when it spreads. -/
def Clo (S : Outcome → Prop) (o : Outcome) : Prop := S o ∨ (Spread S ∧ RV o)

/-- The union of two sets of outcomes. -/
def Union (A B : Outcome → Prop) (o : Outcome) : Prop := A o ∨ B o

/-- A violation with a `present` source. -/
def presentOut : Outcome := .violation [⟨⟨[], none, []⟩, .present⟩] (by simp)

theorem presentOut_has : presentOut.HasPresent := ⟨_, List.mem_singleton_self _, rfl⟩

theorem presentOut_rv : RV presentOut := by
  intro v h
  cases h

theorem val_not_present (v : Value) : ¬ (Outcome.val v).HasPresent := by
  rintro ⟨s, hs, -⟩
  simp [Outcome.sources] at hs

theorem val_rv {v : Value} (h : RV (.val v)) : v.Rigid := h v rfl

theorem not_rigid_inst' (j : Instance) : ¬ (Value.inst j).Rigid := by
  intro h
  exact h.ne_inst j rfl

theorem rigid_not_listLike {v : Value} (h : v.Rigid) : ¬ v.IsListLike := by
  rintro ⟨ts, hts⟩
  rw [h.asList_none] at hts
  cases hts

theorem inst_not_listLike (j : Instance) : ¬ (Value.inst j).IsListLike := by
  rintro ⟨ts, hts⟩
  cases hts

theorem spread_mono {S S' : Outcome → Prop} (h : ∀ o, S o → S' o) (hs : Spread S) : Spread S' := by
  rcases hs with ⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, ha⟩
  · exact Or.inl ⟨o, h o ho, hp⟩
  · exact Or.inr ⟨o₁, o₂, h o₁ h₁, h o₂ h₂, ha⟩

theorem clo_sub {S : Outcome → Prop} {o : Outcome} (h : S o) : Clo S o := Or.inl h

/-- An outcome of the closure with a `present` source spreads the set. -/
theorem spread_of_clo_present {S : Outcome → Prop} {o : Outcome} (h : Clo S o)
    (hp : o.HasPresent) : Spread S := by
  rcases h with h | ⟨hs, -⟩
  · exact Or.inl ⟨o, h, hp⟩
  · exact hs

/-- Two outcomes of the closure apart spread the set. -/
theorem spread_of_clo_apart {S : Outcome → Prop} {o₁ o₂ : Outcome} (h₁ : Clo S o₁) (h₂ : Clo S o₂)
    (ha : o₁.Apart o₂) : Spread S := by
  rcases h₁ with h₁ | ⟨hs, -⟩
  · rcases h₂ with h₂ | ⟨hs, -⟩
    · exact Or.inr ⟨o₁, o₂, h₁, h₂, ha⟩
    · exact hs
  · exact hs

/-- The closure is closed under `free`. -/
theorem clo_free {S : Outcome → Prop} {o o₁ : Outcome} (h₁ : Clo S o₁) (hp : o₁.HasPresent)
    (hv : RV o) : Clo S o :=
  Or.inr ⟨spread_of_clo_present h₁ hp, hv⟩

/-- The closure is closed under `split`. -/
theorem clo_split {S : Outcome → Prop} {o o₁ o₂ : Outcome} (h₁ : Clo S o₁) (h₂ : Clo S o₂)
    (ha : o₁.Apart o₂) (hv : RV o) : Clo S o :=
  Or.inr ⟨spread_of_clo_apart h₁ h₂ ha, hv⟩

theorem spread_clo {S : Outcome → Prop} : Spread (Clo S) ↔ Spread S := by
  constructor
  · rintro (⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, ha⟩)
    · exact spread_of_clo_present ho hp
    · exact spread_of_clo_apart h₁ h₂ ha
  · exact spread_mono (fun _ => clo_sub)

theorem clo_clo {S : Outcome → Prop} (o : Outcome) : Clo (Clo S) o ↔ Clo S o := by
  constructor
  · rintro (h | ⟨hs, hv⟩)
    · exact h
    · exact Or.inr ⟨spread_clo.mp hs, hv⟩
  · exact clo_sub

theorem clo_mono {S S' : Outcome → Prop} (h : ∀ o, S o → S' o) {o : Outcome} (ho : Clo S o) :
    Clo S' o := by
  rcases ho with ho | ⟨hs, hv⟩
  · exact Or.inl (h o ho)
  · exact Or.inr ⟨spread_mono h hs, hv⟩

theorem clo_congr {S S' : Outcome → Prop} (h : ∀ o, S o ↔ S' o) (o : Outcome) :
    Clo S o ↔ Clo S' o :=
  ⟨clo_mono (fun o => (h o).mp), clo_mono (fun o => (h o).mpr)⟩

/-- The closure of the union of two closures is the closure of the union. -/
theorem clo_union (A B : Outcome → Prop) (o : Outcome) :
    Clo (Union (Clo A) (Clo B)) o ↔ Clo (Union A B) o := by
  have hs : Spread (Union (Clo A) (Clo B)) ↔ Spread (Union A B) := by
    constructor
    · rintro (⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, ha⟩)
      · rcases ho with ho | ho
        · rcases ho with ho | ⟨hs, -⟩
          · exact Or.inl ⟨o, Or.inl ho, hp⟩
          · exact spread_mono (fun _ h => Or.inl h) hs
        · rcases ho with ho | ⟨hs, -⟩
          · exact Or.inl ⟨o, Or.inr ho, hp⟩
          · exact spread_mono (fun _ h => Or.inr h) hs
      · have hU : ∀ x, Union (Clo A) (Clo B) x → Union A B x ∨ Spread (Union A B) := by
          rintro x (hx | hx)
          · rcases hx with hx | ⟨hs, -⟩
            · exact Or.inl (Or.inl hx)
            · exact Or.inr (spread_mono (fun _ h => Or.inl h) hs)
          · rcases hx with hx | ⟨hs, -⟩
            · exact Or.inl (Or.inr hx)
            · exact Or.inr (spread_mono (fun _ h => Or.inr h) hs)
        rcases hU o₁ h₁ with h₁ | hs
        · rcases hU o₂ h₂ with h₂ | hs
          · exact Or.inr ⟨o₁, o₂, h₁, h₂, ha⟩
          · exact hs
        · exact hs
    · exact spread_mono (fun x hx => hx.elim (fun h => Or.inl (clo_sub h))
        (fun h => Or.inr (clo_sub h)))
  constructor
  · rintro (h | ⟨hsp, hv⟩)
    · rcases h with h | h
      · exact clo_mono (fun _ h => Or.inl h) h
      · exact clo_mono (fun _ h => Or.inr h) h
    · exact Or.inr ⟨hs.mp hsp, hv⟩
  · rintro (h | ⟨hsp, hv⟩)
    · rcases h with h | h
      · exact Or.inl (Or.inl (clo_sub h))
      · exact Or.inl (Or.inr (clo_sub h))
    · exact Or.inr ⟨hs.mpr hsp, hv⟩

/-- A value that is not rigid is in the closure only when it is in the set. -/
theorem clo_val_iff {S : Outcome → Prop} {v : Value} (hv : ¬ v.Rigid) :
    Clo S (.val v) ↔ S (.val v) := by
  constructor
  · rintro (h | ⟨-, hr⟩)
    · exact h
    · exact absurd (val_rv hr) hv
  · exact clo_sub

/-- A set that does not spread is its own closure. -/
theorem clo_of_not {S : Outcome → Prop} (hn : ¬ Spread S) (o : Outcome) : Clo S o ↔ S o := by
  constructor
  · rintro (h | ⟨hs, -⟩)
    · exact h
    · exact absurd hs hn
  · exact clo_sub

/-- The closure has a `present` source exactly when the set spreads. -/
theorem clo_present {S : Outcome → Prop} : (∃ o, Clo S o ∧ o.HasPresent) ↔ Spread S := by
  constructor
  · rintro ⟨o, ho, hp⟩
    exact spread_of_clo_present ho hp
  · intro hs
    exact ⟨presentOut, Or.inr ⟨hs, presentOut_rv⟩, presentOut_has⟩

/-! ## Exact reps -/

/-- The rep `a` is exact for the set of outcomes `S`: what `ARec.Rep` says of the rep of a record,
with `S` for the outcomes of the place. -/
structure Exact (S : Outcome → Prop) (a : ARep) : Prop where
  top : (∃ p, a = .top p) ↔ ∃ o, S o ∧ o.HasPresent
  single : ∀ r, a = .single r → r.Rigid ∧ ∀ o, S o ↔ o = .val r
  plain : ∀ f p, a = .plain f p →
    (∀ v, v.Rigid → ¬ S (.val v)) ∧ ((∃ o, S o ∧ o.NoValue) ↔ f = true)
  lists : ∀ f p, a = .plain f p → ∀ v, v.IsListLike → (S (.val v) ↔ v ∈ p.lists)
  listsLike : ∀ v ∈ a.parts.lists, v.IsListLike
  topLists : ∀ p, a = .top p → p.lists = []
  insts : ∀ j, S (.val (.inst j)) ↔ j ∈ a.parts.insts
  other : ∀ v, ¬ v.Rigid → ¬ v.IsListLike → (∀ j, v ≠ .inst j) →
    (S (.val v) ↔ v ∈ a.parts.other)
  otherKind : ∀ v ∈ a.parts.other, ¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j

theorem exact_congr {S S' : Outcome → Prop} {a : ARep} (h : ∀ o, S o ↔ S' o) (ha : Exact S a) :
    Exact S' a := by
  obtain rfl : S = S' := funext fun o => propext (h o)
  exact ha

/-- An exact rep is `top` exactly when its set spreads. -/
theorem exact_top_iff {S : Outcome → Prop} {a : ARep} (h : Exact S a) :
    (∃ p, a = .top p) ↔ Spread S := by
  constructor
  · intro ht
    exact Or.inl (h.top.mp ht)
  · rintro (hp | ⟨o₁, o₂, h₁, h₂, hne, hr⟩)
    · exact h.top.mpr hp
    · rcases a with p | r | ⟨f, p⟩
      · exact ⟨p, rfl⟩
      · have e₁ := ((h.single r rfl).2 o₁).mp h₁
        have e₂ := ((h.single r rfl).2 o₂).mp h₂
        exact absurd (e₁.trans e₂.symm) hne
      · have hn := (h.plain f p rfl).1
        rcases hr with ⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩
        · exact absurd h₁ (hn v hv)
        · exact absurd h₂ (hn v hv)

/-- `top`: a set that spreads, with the instances and other values of the parts and no list. -/
theorem mkTop {S : Outcome → Prop} {p : AParts} (hs : Spread S) (hl : p.lists = [])
    (hi : ∀ j, S (.val (.inst j)) ↔ j ∈ p.insts)
    (ho : ∀ v, ¬ v.Rigid → ¬ v.IsListLike → (∀ j, v ≠ .inst j) → (S (.val v) ↔ v ∈ p.other))
    (hk : ∀ v ∈ p.other, ¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) :
    Exact (Clo S) (.top p) where
  top := ⟨fun _ => clo_present.mpr hs, fun _ => ⟨p, rfl⟩⟩
  single := by intro r h; cases h
  plain := by intro f q h; cases h
  lists := by intro f q h; cases h
  listsLike := by intro v hv; simp [ARep.parts, hl] at hv
  topLists := by intro q h; cases h; exact hl
  insts := by intro j; rw [clo_val_iff (not_rigid_inst' j)]; exact hi j
  other := by intro v hr hl' hj; rw [clo_val_iff hr]; exact ho v hr hl' hj
  otherKind := hk

/-- `single r`: exactly the rigid value `r`. -/
theorem mkSingle {S : Outcome → Prop} {r : Value} (hr : r.Rigid) (h : ∀ o, S o ↔ o = .val r) :
    Exact (Clo S) (.single r) := by
  have hn : ¬ Spread S := by
    rintro (⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, hne, -⟩)
    · rw [(h o).mp ho] at hp
      exact val_not_present r hp
    · exact hne (((h o₁).mp h₁).trans ((h o₂).mp h₂).symm)
  refine exact_congr (fun o => (clo_of_not hn o).symm) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨p, hp⟩
      cases hp
    · rintro ⟨o, ho, hp⟩
      rw [(h o).mp ho] at hp
      exact absurd hp (val_not_present r)
  · intro s hs
    cases hs
    exact ⟨hr, h⟩
  · intro f p hp
    cases hp
  · intro f p hp
    cases hp
  · intro v hv
    simp [ARep.parts, AParts.empty] at hv
  · intro p hp
    cases hp
  · intro j
    simp only [ARep.parts, AParts.empty, List.not_mem_nil, iff_false]
    intro hj
    have := (h _).mp hj
    cases this
    exact not_rigid_inst' j hr
  · intro v hv _ _
    simp only [ARep.parts, AParts.empty, List.not_mem_nil, iff_false]
    intro hj
    have := (h _).mp hj
    cases this
    exact hv hr
  · intro v hv
    simp [ARep.parts, AParts.empty] at hv

/-- `plain f p`: a set that does not spread and has no rigid value. -/
theorem mkPlain {S : Outcome → Prop} {f : Bool} {p : AParts} (hn : ¬ Spread S)
    (hr : ∀ v, v.Rigid → ¬ S (.val v)) (hf : (∃ o, S o ∧ o.NoValue) ↔ f = true)
    (hl : ∀ v, v.IsListLike → (S (.val v) ↔ v ∈ p.lists))
    (hlk : ∀ v ∈ p.lists, v.IsListLike)
    (hi : ∀ j, S (.val (.inst j)) ↔ j ∈ p.insts)
    (ho : ∀ v, ¬ v.Rigid → ¬ v.IsListLike → (∀ j, v ≠ .inst j) → (S (.val v) ↔ v ∈ p.other))
    (hk : ∀ v ∈ p.other, ¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) :
    Exact (Clo S) (.plain f p) := by
  refine exact_congr (fun o => (clo_of_not hn o).symm) ?_
  refine ⟨?_, ?_, ?_, ?_, hlk, ?_, hi, ho, hk⟩
  · constructor
    · rintro ⟨q, hq⟩
      cases hq
    · intro hp
      exact absurd (Or.inl hp) hn
  · intro r h
    cases h
  · intro g q h
    cases h
    exact ⟨hr, hf⟩
  · intro g q h
    cases h
    exact hl
  · intro q h
    cases h

/-- An exact rep is exact for the closure of its set. -/
theorem exact_clo {S : Outcome → Prop} {a : ARep} (h : Exact S a) : Exact (Clo S) a := by
  rcases a with p | r | ⟨f, p⟩
  · exact mkTop ((exact_top_iff h).mp ⟨p, rfl⟩) (h.topLists p rfl) h.insts h.other h.otherKind
  · exact mkSingle (h.single r rfl).1 (h.single r rfl).2
  · have hn : ¬ Spread S := fun hs => by
      obtain ⟨q, hq⟩ := (exact_top_iff h).mpr hs
      cases hq
    exact mkPlain hn (h.plain f p rfl).1 (h.plain f p rfl).2 (h.lists f p rfl) h.listsLike
      h.insts h.other h.otherKind

/-- The set of an exact `plain` rep has no rigid value and does not spread. -/
theorem exact_plain_not {S : Outcome → Prop} {f : Bool} {p : AParts} (h : Exact S (.plain f p)) :
    ¬ Spread S := fun hs => by
  obtain ⟨q, hq⟩ := (exact_top_iff h).mpr hs
  cases hq

/-- The set of an exact `plain false` rep with empty parts is empty. -/
theorem exact_plain_empty {S : Outcome → Prop} {p : AParts} (h : Exact S (.plain false p))
    (he : p.isEmpty = true) (o : Outcome) : ¬ S o := by
  simp only [AParts.isEmpty, Bool.and_eq_true, List.isEmpty_iff] at he
  obtain ⟨⟨hl, hi⟩, ho⟩ := he
  intro hs
  rcases o with v | ⟨ss, hss⟩
  · by_cases hr : v.Rigid
    · exact (h.plain false p rfl).1 v hr hs
    by_cases hl' : v.IsListLike
    · have := ((h.lists false p rfl) v hl').mp hs
      rw [hl] at this
      cases this
    by_cases hj : ∃ j, v = .inst j
    · obtain ⟨j, rfl⟩ := hj
      have := (h.insts j).mp hs
      simp [ARep.parts, hi] at this
    · have := (h.other v hr hl' (fun j hv => hj ⟨j, hv⟩)).mp hs
      simp [ARep.parts, ho] at this
  · have := ((h.plain false p rfl).2).mp ⟨_, hs, fun v hv => by cases hv⟩
    cases this

/-- The set of an exact `plain` rep that is not `plain false` with empty parts has an outcome. -/
theorem exact_plain_some {S : Outcome → Prop} {f : Bool} {p : AParts} (h : Exact S (.plain f p))
    (he : ¬ (!f && p.isEmpty) = true) : ∃ o, S o := by
  cases f with
  | true =>
    obtain ⟨o, ho, -⟩ := ((h.plain true p rfl).2).mpr rfl
    exact ⟨o, ho⟩
  | false =>
    simp only [Bool.not_false, Bool.true_and, AParts.isEmpty, Bool.and_eq_true,
      List.isEmpty_iff, not_and_or] at he
    rcases he with (he | he) | he
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ he
      exact ⟨_, ((h.lists false p rfl) v (h.listsLike v hv)).mpr hv⟩
    · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ he
      exact ⟨_, (h.insts j).mpr hj⟩
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ he
      obtain ⟨h1, h2, h3⟩ := h.otherKind v hv
      exact ⟨_, (h.other v h1 h2 h3).mpr hv⟩

/-! ## The join -/

theorem union_spread_left {A B : Outcome → Prop} (h : Spread A) : Spread (Union A B) :=
  spread_mono (fun _ h => Or.inl h) h

theorem union_spread_right {A B : Outcome → Prop} (h : Spread B) : Spread (Union A B) :=
  spread_mono (fun _ h => Or.inr h) h

/-- The instances of a union. -/
theorem union_insts {A B : Outcome → Prop} {pa pb : List Instance}
    (ha : ∀ j, A (.val (.inst j)) ↔ j ∈ pa) (hb : ∀ j, B (.val (.inst j)) ↔ j ∈ pb) (j : Instance) :
    Union A B (.val (.inst j)) ↔ j ∈ pa ++ pb := by
  simp only [Union, ha, hb, List.mem_append]

/-- The other values of a union. -/
theorem union_other {A B : Outcome → Prop} {pa pb : List Value}
    (ha : ∀ v, ¬ v.Rigid → ¬ v.IsListLike → (∀ j, v ≠ .inst j) → (A (.val v) ↔ v ∈ pa))
    (hb : ∀ v, ¬ v.Rigid → ¬ v.IsListLike → (∀ j, v ≠ .inst j) → (B (.val v) ↔ v ∈ pb))
    (v : Value) (h1 : ¬ v.Rigid) (h2 : ¬ v.IsListLike) (h3 : ∀ j, v ≠ .inst j) :
    Union A B (.val v) ↔ v ∈ pa ++ pb := by
  simp only [Union, ha v h1 h2 h3, hb v h1 h2 h3, List.mem_append]

theorem union_otherKind {pa pb : List Value}
    (ha : ∀ v ∈ pa, ¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j)
    (hb : ∀ v ∈ pb, ¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) :
    ∀ v ∈ pa ++ pb, ¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact ha v hv
  · exact hb v hv

/-- A set exactly `{val r}` has no instance. -/
theorem single_insts {S : Outcome → Prop} {r : Value} (hr : r.Rigid)
    (h : ∀ o, S o ↔ o = .val r) (j : Instance) : S (.val (.inst j)) ↔ j ∈ ([] : List Instance) := by
  simp only [List.not_mem_nil, iff_false]
  intro hj
  cases (h _).mp hj
  exact not_rigid_inst' j hr

/-- A set exactly `{val r}` has no other value. -/
theorem single_other {S : Outcome → Prop} {r : Value} (h : ∀ o, S o ↔ o = .val r)
    (hr : r.Rigid) (v : Value) (h1 : ¬ v.Rigid) (_ : ¬ v.IsListLike) (_ : ∀ j, v ≠ .inst j) :
    S (.val v) ↔ v ∈ ([] : List Value) := by
  simp only [List.not_mem_nil, iff_false]
  intro hv
  cases (h _).mp hv
  exact h1 hr

/-- `top` joined with anything (`free`): `top` with the instances and other values of both. -/
theorem join_top {A B : Outcome → Prop} {p : AParts} {b : ARep} (hs : Spread (Union A B))
    (ha : Exact A (.top p)) (hb : Exact B b) :
    Exact (Clo (Union A B)) (.top (AParts.join p b.parts).atTop) := by
  refine mkTop hs rfl ?_ ?_ ?_
  · exact union_insts ha.insts hb.insts
  · exact union_other ha.other hb.other
  · exact union_otherKind ha.otherKind hb.otherKind

/-- **`join_rep`.** The join of two reps exact for the sets `A` and `B` is exact for the
closure of their union under `MayOut.free` and `MayOut.split` (`Rep::join`), when `eqv` decides the
equality of rigid values. -/
theorem join_exact {eqv : Value → Value → Bool}
    (heqv : ∀ r s, r.Rigid → s.Rigid → (eqv r s = true ↔ r = s)) {A B : Outcome → Prop}
    {a b : ARep} (ha : Exact A a) (hb : Exact B b) :
    Exact (Clo (Union A B)) (ARep.join eqv a b) := by
  rcases a with p | r | ⟨f, p⟩ <;> rcases b with q | s | ⟨g, q⟩
  · exact join_top (union_spread_left ((exact_top_iff ha).mp ⟨p, rfl⟩)) ha hb
  · have h := join_top (union_spread_left ((exact_top_iff ha).mp ⟨p, rfl⟩)) ha hb
    simpa [ARep.join, ARep.parts, AParts.join, AParts.atTop, AParts.empty] using h
  · exact join_top (union_spread_left ((exact_top_iff ha).mp ⟨p, rfl⟩)) ha hb
  · -- single, top
    have hs : Spread (Union A B) := union_spread_right ((exact_top_iff hb).mp ⟨q, rfl⟩)
    have h := join_top (A := B) (B := A) (spread_mono (fun _ h => h.symm) hs) hb ha
    have h' : Exact (Clo (Union A B)) _ := exact_congr (fun o => clo_congr (fun x => Or.comm) o) h
    have e : (AParts.join q (ARep.single r).parts).atTop = q.atTop := by
      simp [AParts.join, AParts.atTop, ARep.parts, AParts.empty]
    rw [e] at h'
    exact h'
  · -- single, single
    obtain ⟨hr, hA⟩ := ha.single r rfl
    obtain ⟨hs', hB⟩ := hb.single s rfl
    by_cases he : eqv r s = true
    · have hrs := (heqv r s hr hs').mp he
      subst hrs
      simp only [ARep.join, he, ↓reduceIte]
      exact mkSingle hr (fun o => by simp only [Union, hA, hB, or_self])
    · have hrs : r ≠ s := fun h => he ((heqv r s hr hs').mpr h)
      simp only [ARep.join, he]
      refine mkTop (Or.inr ⟨.val r, .val s, Or.inl ((hA _).mpr rfl), Or.inr ((hB _).mpr rfl),
        ⟨fun h => hrs (by cases h; rfl), Or.inl ⟨r, rfl, hr⟩⟩⟩) rfl ?_ ?_ ?_
      · intro j
        simp only [Union, (single_insts hr hA j), (single_insts hs' hB j), or_self]
        simp [AParts.empty]
      · intro v h1 h2 h3
        simp only [Union, single_other hA hr v h1 h2 h3, single_other hB hs' v h1 h2 h3, or_self]
        simp [AParts.empty]
      · intro v hv
        simp [AParts.empty] at hv
  · -- single, plain
    obtain ⟨hr, hA⟩ := ha.single r rfl
    by_cases he : (!g && q.isEmpty) = true
    · simp only [ARep.join, he, ↓reduceIte]
      have hg : g = false := by simpa using (Bool.and_eq_true _ _).mp he |>.1
      subst hg
      have hq : q.isEmpty = true := by simpa using he
      refine mkSingle hr (fun o => ?_)
      simp only [Union, hA, or_iff_left_iff_imp]
      intro hb'
      exact absurd hb' (exact_plain_empty hb hq o)
    · simp only [ARep.join, he]
      obtain ⟨o, ho⟩ := exact_plain_some hb he
      have hne : Outcome.val r ≠ o := by
        rintro rfl
        exact (hb.plain g q rfl).1 r hr ho
      have hs : Spread (Union A B) :=
        Or.inr ⟨.val r, o, Or.inl ((hA _).mpr rfl), Or.inr ho, ⟨hne, Or.inl ⟨r, rfl, hr⟩⟩⟩
      refine mkTop hs rfl ?_ ?_ ?_
      · intro j
        have := union_insts (single_insts hr hA) hb.insts j
        simpa [ARep.parts, AParts.atTop] using this
      · intro v h1 h2 h3
        have := union_other (single_other hA hr) hb.other v h1 h2 h3
        simpa [ARep.parts, AParts.atTop] using this
      · exact hb.otherKind
  · -- plain, top
    have hs : Spread (Union A B) := union_spread_right ((exact_top_iff hb).mp ⟨q, rfl⟩)
    refine mkTop hs rfl ?_ ?_ ?_
    · intro j
      have := union_insts ha.insts hb.insts j
      simpa [ARep.parts, AParts.atTop, AParts.join] using this
    · intro v h1 h2 h3
      have := union_other ha.other hb.other v h1 h2 h3
      simpa [ARep.parts, AParts.atTop, AParts.join] using this
    · exact union_otherKind ha.otherKind hb.otherKind
  · -- plain, single
    obtain ⟨hs', hB⟩ := hb.single s rfl
    by_cases he : (!f && p.isEmpty) = true
    · simp only [ARep.join, he, ↓reduceIte]
      have hf : f = false := by simpa using (Bool.and_eq_true _ _).mp he |>.1
      subst hf
      have hp : p.isEmpty = true := by simpa using he
      refine mkSingle hs' (fun o => ?_)
      simp only [Union, hB, or_iff_right_iff_imp]
      intro ha'
      exact absurd ha' (exact_plain_empty ha hp o)
    · simp only [ARep.join, he]
      obtain ⟨o, ho⟩ := exact_plain_some ha he
      have hne : o ≠ Outcome.val s := by
        rintro rfl
        exact (ha.plain f p rfl).1 s hs' ho
      have hs : Spread (Union A B) :=
        Or.inr ⟨o, .val s, Or.inl ho, Or.inr ((hB _).mpr rfl), ⟨hne, Or.inr ⟨s, rfl, hs'⟩⟩⟩
      refine mkTop hs rfl ?_ ?_ ?_
      · intro j
        have := union_insts ha.insts (single_insts hs' hB) j
        simpa [ARep.parts, AParts.atTop] using this
      · intro v h1 h2 h3
        have := union_other ha.other (single_other hB hs') v h1 h2 h3
        simpa [ARep.parts, AParts.atTop] using this
      · exact ha.otherKind
  · -- plain, plain
    have hna := exact_plain_not ha
    have hnb := exact_plain_not hb
    have hra := (ha.plain f p rfl).1
    have hrb := (hb.plain g q rfl).1
    have hrig : ∀ v, v.Rigid → ¬ Union A B (.val v) := by
      rintro v hv (h | h)
      · exact hra v hv h
      · exact hrb v hv h
    have hn : ¬ Spread (Union A B) := by
      rintro (⟨o, ho, hp⟩ | ⟨o₁, o₂, h₁, h₂, -, hr⟩)
      · rcases ho with ho | ho
        · exact hna (Or.inl ⟨o, ho, hp⟩)
        · exact hnb (Or.inl ⟨o, ho, hp⟩)
      · rcases hr with ⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩
        · exact hrig v hv h₁
        · exact hrig v hv h₂
    simp only [ARep.join]
    refine mkPlain hn hrig ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Bool.or_eq_true, ← (ha.plain f p rfl).2, ← (hb.plain g q rfl).2]
      constructor
      · rintro ⟨o, ho | ho, hv⟩
        · exact Or.inl ⟨o, ho, hv⟩
        · exact Or.inr ⟨o, ho, hv⟩
      · rintro (⟨o, ho, hv⟩ | ⟨o, ho, hv⟩)
        · exact ⟨o, Or.inl ho, hv⟩
        · exact ⟨o, Or.inr ho, hv⟩
    · intro v hv
      simp only [Union, ha.lists f p rfl v hv, hb.lists g q rfl v hv, AParts.join, List.mem_append]
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact ha.listsLike v hv
      · exact hb.listsLike v hv
    · exact union_insts ha.insts hb.insts
    · exact union_other ha.other hb.other
    · exact union_otherKind ha.otherKind hb.otherKind

/-- **Join** over closed sets: the join of reps exact for the closures of `A` and `B` is exact for the
closure of their union. -/
theorem join_exact_clo {eqv : Value → Value → Bool}
    (heqv : ∀ r s, r.Rigid → s.Rigid → (eqv r s = true ↔ r = s)) {A B : Outcome → Prop}
    {a b : ARep} (ha : Exact (Clo A) a) (hb : Exact (Clo B) b) :
    Exact (Clo (Union A B)) (ARep.join eqv a b) :=
  exact_congr (clo_union A B) (join_exact heqv ha hb)

/-! ## The rep of one outcome -/

/-- The equality of values, decided: the ids of the heap are equal exactly when the values are
(hash-consing). -/
noncomputable def eqvV (r s : Value) : Bool := decide (r = s)

theorem eqvV_iff (r s : Value) (_ : r.Rigid) (_ : s.Rigid) : eqvV r s = true ↔ r = s := by
  simp [eqvV]

/-- The parts of one value that is not rigid: a list or a table, an instance, or another value. -/
noncomputable def partsOf (v : Value) : AParts :=
  if v.IsListLike then ⟨[v], [], []⟩
  else match v with
    | .inst j => ⟨[], [j], []⟩
    | v => ⟨[], [], [v]⟩

/-- The closed set of one outcome: `Rep::of_outcome`. -/
noncomputable def ofOutcome : Outcome → ARep
  | .val v => if v.Rigid then .single v else .plain false (partsOf v)
  | o => if o.HasPresent then .top AParts.empty else .plain true AParts.empty

theorem partsOf_cases (v : Value) (hr : ¬ v.Rigid) :
    (v.IsListLike ∧ partsOf v = ⟨[v], [], []⟩) ∨
    (∃ j, v = .inst j ∧ partsOf v = ⟨[], [j], []⟩) ∨
    (¬ v.IsListLike ∧ (∀ j, v ≠ .inst j) ∧ partsOf v = ⟨[], [], [v]⟩) := by
  by_cases hl : v.IsListLike
  · exact Or.inl ⟨hl, by simp [partsOf, hl]⟩
  · rcases v with b | q | ⟨x, d⟩ | ⟨q, m⟩ | s | ⟨lo, hi⟩ | ts | j | rows
    · exact absurd (Value.Rigid.scalar (by simp [view])) hr
    · exact absurd (Value.Rigid.scalar (by simp [view])) hr
    · exact absurd (Value.Rigid.scalar (by simp [view])) hr
    · exact absurd (Value.Rigid.scalar (by cases m <;> simp [view])) hr
    · exact absurd (Value.Rigid.scalar (by simp [view])) hr
    · exact Or.inr (Or.inr ⟨hl, (fun j h => by cases h), by simp [partsOf, hl]⟩)
    · exact absurd ⟨ts, rfl⟩ hl
    · exact Or.inr (Or.inl ⟨j, rfl, by simp [partsOf, hl]⟩)
    · exact absurd ⟨_, rfl⟩ hl

/-- **`of_outcome`** is exact for the one outcome. -/
theorem ofOutcome_exact (o : Outcome) : Exact (· = o) (ofOutcome o) := by
  rcases o with v | ⟨ss, hss⟩
  · by_cases hr : v.Rigid
    · simp only [ofOutcome, hr, ↓reduceIte]
      exact exact_congr (fun x => (clo_of_not (by
          rintro (⟨x, rfl, hp⟩ | ⟨o₁, o₂, rfl, rfl, hne, -⟩)
          · exact val_not_present v hp
          · exact hne rfl) x)) (mkSingle hr (fun _ => Iff.rfl))
    · simp only [ofOutcome, hr, ↓reduceIte]
      have hn : ¬ Spread (· = Outcome.val v) := by
        rintro (⟨x, rfl, hp⟩ | ⟨o₁, o₂, rfl, rfl, hne, -⟩)
        · exact val_not_present v hp
        · exact hne rfl
      have hrig : ∀ u, u.Rigid → ¬ (Outcome.val u = Outcome.val v) := by
        intro u hu h
        cases h
        exact hr hu
      have hf : (∃ x, x = Outcome.val v ∧ x.NoValue) ↔ false = true := by
        simp only [Bool.false_eq_true, iff_false]
        rintro ⟨x, rfl, hx⟩
        exact hx v rfl
      refine exact_congr (fun x => clo_of_not hn x) ?_
      rcases partsOf_cases v hr with ⟨hl, he⟩ | ⟨j, rfl, he⟩ | ⟨hl, hj, he⟩ <;> rw [he] <;>
        refine mkPlain hn hrig hf ?_ ?_ ?_ ?_ ?_
      · intro u _
        simp
      · intro u hu
        simp at hu
        subst hu
        exact hl
      · intro j
        simp only [Outcome.val.injEq, List.not_mem_nil, iff_false]
        rintro rfl
        exact inst_not_listLike j hl
      · intro u _ hu _
        simp only [Outcome.val.injEq, List.not_mem_nil, iff_false]
        rintro rfl
        exact hu hl
      · intro u hu
        simp at hu
      · intro u hu
        simp only [Outcome.val.injEq, List.not_mem_nil, iff_false]
        rintro rfl
        exact inst_not_listLike j hu
      · intro u hu
        simp at hu
      · intro i
        simp
      · intro u _ _ hu
        simp only [Outcome.val.injEq, List.not_mem_nil, iff_false]
        rintro rfl
        exact hu j rfl
      · intro u hu
        simp at hu
      · intro u hu
        simp only [Outcome.val.injEq, List.not_mem_nil, iff_false]
        rintro rfl
        exact hl hu
      · intro u hu
        simp at hu
      · intro i
        simp only [Outcome.val.injEq, List.not_mem_nil, iff_false]
        rintro rfl
        exact hj i rfl
      · intro u _ _ _
        simp
      · intro u hu
        simp at hu
        subst hu
        exact ⟨hr, hl, hj⟩
  · by_cases hp : (Outcome.violation ss hss).HasPresent
    · simp only [ofOutcome, hp, ↓reduceIte]
      have h := mkTop (S := (· = Outcome.violation ss hss)) (p := AParts.empty)
        (Or.inl ⟨_, rfl, hp⟩) rfl (fun j => by simp [AParts.empty])
        (fun v _ _ _ => by simp [AParts.empty]) (fun v hv => by simp [AParts.empty] at hv)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨fun _ => ⟨_, rfl, hp⟩, fun _ => ⟨_, rfl⟩⟩
      · intro r h
        cases h
      · intro f p h
        cases h
      · intro f p h
        cases h
      · exact h.listsLike
      · exact h.topLists
      · intro j
        simp [AParts.empty, ARep.parts]
      · intro v _ _ _
        simp [AParts.empty, ARep.parts]
      · exact h.otherKind
    · simp only [ofOutcome, hp, ↓reduceIte]
      have hn : ¬ Spread (· = Outcome.violation ss hss) := by
        rintro (⟨x, rfl, hx⟩ | ⟨o₁, o₂, rfl, rfl, hne, -⟩)
        · exact hp hx
        · exact hne rfl
      refine exact_congr (fun x => clo_of_not hn x) (mkPlain hn ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · intro v _ h
        cases h
      · simp only [iff_true]
        exact ⟨_, rfl, fun v h => by cases h⟩
      · intro v _
        simp [AParts.empty]
      · intro v hv
        simp [AParts.empty] at hv
      · intro j
        simp [AParts.empty]
      · intro v _ _ _
        simp [AParts.empty]
      · intro v hv
        simp [AParts.empty] at hv

/-! ## Records -/

/-- What `ARec.Rep` says of the rep of a record: it is exact for the outcomes of the place. -/
theorem rep_exact {π : Place} {a : ARec} (h : Late.ARec.Rep w π a) : Exact (Late.MayOut w π) a.rep where
  top := h.top
  single := h.single
  plain := h.plain
  lists := by
    intro f p hp v hv
    have := h.lists v hv
    rw [hp] at this
    exact this
  listsLike := h.listsLike
  topLists := h.topLists
  insts := h.insts
  other := h.other
  otherKind := h.otherKind

/-- The lists of `ARec.Rep` from an exact rep. -/
theorem lists_of_exact {π : Place} {a : ARep} (h : Exact (Late.MayOut w π) a) (v : Value)
    (hv : v.IsListLike) : Late.MayOut w π (.val v) ↔ Late.ARep.Lists w π a v := by
  rcases a with p | r | ⟨f, p⟩
  · simp only [Late.ARep.Lists]
    exact ⟨fun h' => ⟨hv, h'⟩, fun h' => h'.2⟩
  · simp only [Late.ARep.Lists, iff_false]
    intro h'
    have := ((h.single r rfl).2 _).mp h'
    cases this
    exact rigid_not_listLike (h.single v rfl).1 hv
  · exact h.lists f p rfl v hv

/-- A record is exact for a place when its rep is exact for the outcomes of the place, its
elements, families, reads and global reads are those of the place, its elements cover its ready
elements, and its families are reached by reads other than `AStep.openReads`. -/
theorem rep_ofExact {π : Place} {a : ARec} (h : Exact (Late.MayOut w π) a.rep)
    (helems : ∀ t, Late.ElemFrom w π t ↔ t ∈ a.elems ∨ (¬ w.cut ∧ ∃ σ ∈ a.families, Late.ReadyOf w σ t))
    (hfam : ¬ w.cut → ∀ σ ∈ a.families, Late.MayBePresent w σ)
    (hreads : ∀ ρ, Late.MayRead' w π ρ ↔ ρ ∈ a.reads ∨ (¬ w.cut ∧ a.global = true ∧ Late.OpenRead w π ρ))
    (hglobal : a.global = true ↔ Late.OpenGiven w π)
    (hown : ∀ ρ ∈ a.reads, Late.MayReadOwn w π ρ)
    (hcov : ¬ w.cut → ∀ x, Late.ElemFrom w π (.ready x) →
      x.Rigid ∨ ∃ t ∈ a.elems, Late.ForceOut w t (.val x))
    (hfr : ¬ w.cut → ∀ σ ∈ a.families, Relation.ReflTransGen (Late.MayReadOwn w) π σ) :
    Late.ARec.Rep w π a where
  top := h.top
  single := h.single
  plain := h.plain
  lists := lists_of_exact h
  listsLike := h.listsLike
  topLists := h.topLists
  insts := h.insts
  other := h.other
  otherKind := h.otherKind
  elems := helems
  families := hfam
  reads := hreads
  global := hglobal
  readsOwn := hown
  readyCovered := hcov
  familiesRead := hfr

/-! ## The rules of a place, as sets of outcomes -/

/-- The outcomes of the abstract step at a place: `AStep` over a valid memo (`MayOut.step`). -/
def StepOut (w : Late.World) (π : Place) (o : Outcome) : Prop :=
  ∃ M rs, Late.AStep w M π rs o ∧ Valid w M rs

/-- A `given` that no argument binds and whose value may still change (`MayOut.opened`). -/
def OpenedAt (w : Late.World) (π : Place) : Prop :=
  ∃ l fb D m, π.expr = .given l fb ∧ π.frame.instance.argument l = none ∧
    w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧ D.member l = some m ∧
    w.Unsettled π.frame l m.ty

/-- The outcomes of such a `given` besides those of its rule: every violation and rigid value
(`MayOut.opened`), the outcomes `Supplied` (`AStep.supplied`), and so the outcome of
`AStep.openReads`, a violation. `compute` takes them by `given_rules`, not from the abstract step. -/
def GivenOut (w : Late.World) (π : Place) (o : Outcome) : Prop :=
  ∃ l fb D m, π.expr = .given l fb ∧ π.frame.instance.argument l = none ∧
    w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧ D.member l = some m ∧
    w.Unsettled π.frame l m.ty ∧ (Supplied w π.frame l m.ty o ∨ RV o)

/-- `MayOut.unknown`. -/
def UnknownOut (π : Place) (o : Outcome) : Prop := π.IsElement ∧ RV o

/-- The list of the binder of an unknown element: the place of the pending list that the binder
of `π` is bound to at the position `0` (`element_rules`, `pending_place`). -/
def elemList? (π : Place) : Option Place :=
  match π.expr with
  | .binder k =>
    match π.frame.bound[k]? with
    | some ((.pending l Ψ, 0), _) => some ⟨Ψ, l⟩
    | _ => none
  | _ => none

/-- `MayOut.element`. -/
def ElementOut (w : Late.World) (π : Place) (o : Outcome) : Prop :=
  ∃ lp t, elemList? π = some lp ∧ Late.ElemFrom w lp t ∧ Late.PickOut w t o

/-- `MayOut.pick`, `MayOut.pickFree`. -/
def PickOut (w : Late.World) (π : Place) (o : Outcome) : Prop :=
  ∃ l, π.expr.picksFrom? = some l ∧ Late.MayBePresent w ⟨π.frame, l⟩ ∧
    (RV o ∨ ∃ t, Late.ElemFrom w ⟨π.frame, l⟩ t ∧ Late.PickOut w t o)

/-- The place of the body of a list operator at the unknown element of its list. -/
def bodyPlace (π : Place) (l b : Expr) : Place := ⟨π.frame.extend π.expr (.pending l π.frame) 0, b⟩

/-- `MayOut.changing`, `MayOut.product`. -/
def BodyOut (w : Late.World) (π : Place) (o : Outcome) : Prop :=
  ∃ l b, π.expr.bodyOp? = some (l, b) ∧
    ((w.Changes ⟨π.frame, l⟩ ∧ RV o) ∨
      (π.expr = .product l b ∧ Late.MayBePresent w ⟨π.frame, l⟩ ∧ Late.MayOut w (bodyPlace π l b) o))

/-- `MayOut.lateMember`: the outcomes that the round before found of a member that is read late. -/
def LateMemberOut (w : Late.World) (π : Place) (o : Outcome) : Prop :=
  ∃ e l ds ty j D m, π.expr = .project e l ds ty ∧ w.CutAt π.frame e ∧
    Late.MayOut w ⟨π.frame, e⟩ (.val (.inst j)) ∧ j.path = rowPath ∧
    w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
    w.out ⟨j.frame l, m.expr⟩ o

/-- The outcomes of every rule of `MayOut` at `π` but `free` and `split`, with the set `S` of the
abstract step, in the order `compute` joins them. -/
def RuleOut (w : Late.World) (S : Outcome → Prop) (π : Place) : Outcome → Prop :=
  Union (Union (Union (Union S (GivenOut w π)) (Union (UnknownOut π) (ElementOut w π)))
    (PickOut w π)) (BodyOut w π)

theorem elemList?_spec {π lp : Place} (h : elemList? π = some lp) :
    ∃ k l Ψ op, π.expr = .binder k ∧ π.frame.bound[k]? = some ((.pending l Ψ, 0), op) ∧
      lp = ⟨Ψ, l⟩ := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | binder k =>
    simp only [elemList?] at h
    split at h
    · rename_i l Ψ op heq
      cases h
      exact ⟨k, l, Ψ, op, rfl, heq, rfl⟩
    · cases h
  | _ => simp [elemList?] at h

theorem elemList?_isElement {π lp : Place} (h : elemList? π = some lp) : π.IsElement := by
  obtain ⟨k, l, Ψ, op, he, hk, -⟩ := elemList?_spec h
  exact ⟨k, he, by simp [Frame.positions, List.getElem?_map, hk]⟩

/-- Every outcome of a place is in the closure of the outcomes of its rules, when the outcomes of
its abstract step are in `S` or those of `given_rules`, and those of the members read late are in
`S`. -/
theorem mayOut_rule {π : Place} {S : Outcome → Prop}
    (hS2 : ∀ o, StepOut w π o → S o ∨ GivenOut w π o ∨ PickOut w π o)
    (hS3 : ∀ o, LateMemberOut w π o → S o) :
    ∀ {o}, Late.MayOut w π o → Clo (RuleOut w S π) o := by
  intro o h
  match h with
  | .step hA hr =>
    rcases hS2 _ ⟨_, _, hA, hr⟩ with h | h | h
    · exact clo_sub (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact clo_sub (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact clo_sub (Or.inl (Or.inr h))
  | .free h₁ hp hv => exact clo_free (mayOut_rule hS2 hS3 h₁) hp hv
  | .split h₁ h₂ ha hv => exact clo_split (mayOut_rule hS2 hS3 h₁) (mayOut_rule hS2 hS3 h₂) ha hv
  | .opened hb hD hm hs hv =>
    exact clo_sub (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, _, _, rfl, hb, hD, hm, hs, Or.inr hv⟩))))
  | .unknown he hv => exact clo_sub (Or.inl (Or.inl (Or.inr (Or.inl ⟨he, hv⟩))))
  | .element hk ht ho =>
    exact clo_sub (Or.inl (Or.inl (Or.inr (Or.inr ⟨_, _, by simp [elemList?, hk], ht, ho⟩))))
  | .pick hx h₁ hp ht ho =>
    exact clo_sub (Or.inl (Or.inr ⟨_, hx, ⟨_, h₁, hp⟩, Or.inr ⟨_, ht, ho⟩⟩))
  | .pickFree hx h₁ hp hv => exact clo_sub (Or.inl (Or.inr ⟨_, hx, ⟨_, h₁, hp⟩, Or.inl hv⟩))
  | .product h₁ hp ho => exact clo_sub (Or.inr ⟨_, _, rfl, Or.inr ⟨rfl, ⟨_, h₁, hp⟩, ho⟩⟩)
  | .changing hb hc hv => exact clo_sub (Or.inr ⟨_, _, hb, Or.inl ⟨hc, hv⟩⟩)
  | .lateMember hl hj hp hD hm h =>
    exact clo_sub (Or.inl (Or.inl (Or.inl (Or.inl
      (hS3 _ ⟨_, _, _, _, _, _, _, rfl, hl, hj, hp, hD, hm, h⟩)))))

/-- The outcomes of the rules of a place are outcomes of the place. -/
theorem rule_mayOut {π : Place} {S : Outcome → Prop} (hS1 : ∀ o, S o → Late.MayOut w π o) {o : Outcome}
    (h : RuleOut w S π o) : Late.MayOut w π o := by
  obtain ⟨Φ, e⟩ := π
  rcases h with (((h | h) | (h | h)) | h) | h
  · exact hS1 o h
  · obtain ⟨l, fb, D, m, he, hb, hD, hm, hs, ho | hv⟩ := h
    · simp only at he
      subst he
      exact Late.MayOut.step (Late.AStep.supplied (M := fun _ => none) hb hD hm hs ho) (fun r hr => by cases hr)
    · simp only at he
      subst he
      exact Late.MayOut.opened hb hD hm hs hv
  · exact Late.MayOut.unknown h.1 h.2
  · obtain ⟨lp, t, hl, ht, ho⟩ := h
    obtain ⟨k, l, Ψ, op, he, hk, rfl⟩ := elemList?_spec hl
    simp only at he hk
    subst he
    exact Late.MayOut.element hk ht ho
  · obtain ⟨l, hx, ⟨o₁, h₁, hp⟩, hv | ⟨t, ht, ho⟩⟩ := h
    · exact Late.MayOut.pickFree hx h₁ hp hv
    · exact Late.MayOut.pick hx h₁ hp ht ho
  · obtain ⟨l, b, hb, ⟨hc, hv⟩ | ⟨hpr, ⟨o₁, h₁, hp⟩, ho⟩⟩ := h
    · exact Late.MayOut.changing hb hc hv
    · simp only at hpr
      subst hpr
      exact Late.MayOut.product h₁ hp ho

/-- **The outcomes of a place** are the closure of the outcomes of its rules. -/
theorem mayOut_iff {π : Place} {S : Outcome → Prop} (hS1 : ∀ o, S o → Late.MayOut w π o)
    (hS2 : ∀ o, StepOut w π o → S o ∨ GivenOut w π o ∨ PickOut w π o)
    (hS3 : ∀ o, LateMemberOut w π o → S o) (o : Outcome) :
    Late.MayOut w π o ↔ Clo (RuleOut w S π) o := by
  refine ⟨mayOut_rule hS2 hS3, ?_⟩
  rintro (h | ⟨hs, hv⟩)
  · exact rule_mayOut hS1 h
  · rcases hs with ⟨o₁, h₁, hp⟩ | ⟨o₁, o₂, h₁, h₂, ha⟩
    · exact Late.MayOut.free (rule_mayOut hS1 h₁) hp hv
    · exact Late.MayOut.split (rule_mayOut hS1 h₁) (rule_mayOut hS1 h₂) ha hv

/-! ## The rep that `compute` builds -/

/-- Every violation and every rigid value: `Rep::Top(Parts::empty())`. -/
def topR : ARep := .top AParts.empty

/-- What forcing a thunk may give (`force_rep`): a ready value is itself, an expression what the
record `E` of its place holds: that of the round, or in a world with late reads that of the round
before (`late`). -/
noncomputable def forceRep (E : Place → ARec) : Thunk → ARep
  | .ready v => ofOutcome (.val v)
  | .pending e Ψ => (E ⟨Ψ, e⟩).rep

/-- The rep joined with what forcing each thunk may give, in order (`by_elements`). -/
noncomputable def joinForced (E : Place → ARec) (ts : List Thunk) (acc : ARep) : ARep :=
  ts.foldl (fun a t => ARep.join eqvV a (forceRep E t)) acc

/-- `given_rules`: `Top` at a `given` that no argument binds and whose value may still change.
(The Rust joins the outcomes `Supplied` first; `Top` holds them: a violation, or a list, which a
`Top` set holds as the family of its place.) -/
noncomputable def givenRep (w : Late.World) (π : Place) (acc : ARep) : ARep :=
  if OpenedAt w π then ARep.join eqvV acc topR else acc

/-- `element_rules`: `Top` at an unknown element, and what its elements may force to. -/
noncomputable def elementRep (R E : Place → ARec) (π : Place) (acc : ARep) : ARep :=
  match elemList? π with
  | some lp => joinForced E (R lp).elems (if π.IsElement then ARep.join eqvV acc topR else acc)
  | none => if π.IsElement then ARep.join eqvV acc topR else acc

/-- `pick_rules`: a pick from a `Top` list is `Top`, and what its elements may force to. -/
noncomputable def pickRep (R E : Place → ARec) (π : Place) (acc : ARep) : ARep :=
  match π.expr.picksFrom? with
  | some l =>
    if (R ⟨π.frame, l⟩).rep.isTop then
      joinForced E (R ⟨π.frame, l⟩).elems (ARep.join eqvV acc topR)
    else acc
  | none => acc

/-- `body_rules`: a list operator of a `Top` list is `Top`, and `product` what its body at the
unknown element may be. -/
noncomputable def bodyRep (R : Place → ARec) (π : Place) (acc : ARep) : ARep :=
  match π.expr.bodyOp? with
  | some (l, b) =>
    if (R ⟨π.frame, l⟩).rep.isTop then
      ARep.join eqvV
        (if π.expr = .product l b then ARep.join eqvV acc (R (bodyPlace π l b)).rep else acc) topR
    else acc
  | none => acc

/-- **The rep of the record of `π`** (`compute` of `world.rs`): the rep `st` of the abstract step,
then `given_rules`, `element_rules`, `pick_rules` and `body_rules`, each joined in order. -/
noncomputable def aComputeRep (w : Late.World) (st : ARep) (R E : Place → ARec) (π : Place) : ARep :=
  bodyRep R π (pickRep R E π (elementRep R E π (givenRep w π st)))

/-! ## Its exactness -/

/-- The record `a` that the round before has of the place `p` (an empty one when it has none): its rep
is exact for the late outcomes, and its elements are the late elements, which only a place with an
outcome has. -/
def LateRep (w : Late.World) (p : Place) (a : ARec) : Prop :=
  Exact (w.out p) a.rep ∧ (∀ t, w.elem p t ↔ (∃ o, w.out p o) ∧ t ∈ a.elems) ∧
    ∀ t ∈ a.elems, ∃ o, w.out p o

/-- The empty record is that of a place that the round before did not find an outcome of. -/
theorem lateRep_empty {p : Place} (h : ∀ o, ¬ w.out p o) (he : ∀ t, w.elem p t → ∃ o, w.out p o) :
    LateRep w p ⟨ARep.empty, [], [], [], false⟩ := by
  have hn : ¬ Spread (w.out p) := by
    rintro (⟨_, h', _⟩ | ⟨_, _, h', _⟩) <;> exact h _ h'
  refine ⟨exact_congr (clo_of_not hn) (mkPlain hn (fun v _ => h _) ?_ ?_ ?_ ?_ ?_ ?_), fun t =>
    ⟨fun ht => absurd (he t ht).choose_spec (h _), fun ⟨⟨o, ho⟩, _⟩ => absurd ho (h o)⟩,
    fun t ht => by cases ht⟩
  · simp [h]
  · simp [h, AParts.empty]
  · simp [AParts.empty]
  · simp [h, AParts.empty]
  · simp [h, AParts.empty]
  · simp [AParts.empty]

/-- The record `a` of the place `p` of a pending element (or of a member read late) is exact: for the
place, or in a world with late reads for what the round before found. -/
def PRep (w : Late.World) (p : Place) (a : ARec) : Prop :=
  (¬ w.cut → Late.ARec.Rep w p a) ∧ (w.cut → LateRep w p a)

/-- The ready elements of a list place are rigid or what an element of the record forces to: the
ready elements of the families of the record add nothing but rigid values (`by_elements`). -/
def ElemsCover (w : Late.World) (ρ : Place) (a : ARec) : Prop :=
  ¬ w.cut → ∀ x, Late.ElemFrom w ρ (.ready x) → x.Rigid ∨ ∃ t ∈ a.elems, Late.ForceOut w t (.val x)

/-- The record of a list place whose elements `compute` forces is exact, covers its ready elements,
and the records of the places of its pending elements are exact. -/
structure ListExact (w : Late.World) (R E : Place → ARec) (ρ : Place) : Prop where
  rep : Late.ARec.Rep w ρ (R ρ)
  cover : ElemsCover w ρ (R ρ)
  forced : ∀ e Ψ, Thunk.pending e Ψ ∈ (R ρ).elems → PRep w ⟨Ψ, e⟩ (E ⟨Ψ, e⟩)

/-- The records that `compute` reads at `π` are exact, and a list read changes exactly when it is
`Top` (`World.IsFix`, `fix_good`). -/
structure ReadsExact (w : Late.World) (R E : Place → ARec) (π : Place) : Prop where
  elem : ∀ lp, elemList? π = some lp → ListExact w R E lp
  pick : ∀ l, π.expr.picksFrom? = some l → Late.ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩)
  pickElems : ∀ l, π.expr.picksFrom? = some l → Late.MayBePresent w ⟨π.frame, l⟩ →
    ListExact w R E ⟨π.frame, l⟩
  bodyList : ∀ l b, π.expr.bodyOp? = some (l, b) → Late.ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩)
  body : ∀ l b, π.expr = .product l b → Late.MayBePresent w ⟨π.frame, l⟩ →
    Late.ARec.Rep w (bodyPlace π l b) (R (bodyPlace π l b))
  changes : ∀ l b, π.expr.bodyOp? = some (l, b) →
    (w.Changes ⟨π.frame, l⟩ ↔ Late.MayBePresent w ⟨π.frame, l⟩)

/-- In a world of the query, a record whose elements hold the explicit elements of its place covers
its ready elements (`fam_ready_kind`, `fam_insts`). -/
theorem elemsCover_of {A : Annotations} (F : FamWorld w A) {ρ : Place}
    (hg : Late.GoodP w A ρ) {a : ARec} (hE : ∀ t, ElemFromE w ρ t → t ∈ a.elems) :
    ElemsCover w ρ a := by
  intro hcut x hx
  rcases fam_ready_kind F hg hx with hr | ⟨r, rfl⟩
  · exact Or.inl hr
  · obtain ⟨t, ht, hf⟩ := fam_insts F hcut ρ hg r hx
    exact Or.inr ⟨t, hE t ht, hf⟩

theorem topR_exact : Exact (Clo RV) topR :=
  mkTop (Or.inl ⟨presentOut, presentOut_rv, presentOut_has⟩) rfl
    (fun j => by
      simp only [AParts.empty, List.not_mem_nil, iff_false]
      exact fun h => not_rigid_inst' j (val_rv h))
    (fun v hv _ _ => by
      simp only [AParts.empty, List.not_mem_nil, iff_false]
      exact fun h => hv (val_rv h))
    (fun v hv => by simp [AParts.empty] at hv)

theorem join_rule {T X : Outcome → Prop} {acc x : ARep} (hacc : Exact (Clo T) acc)
    (hx : Exact (Clo X) x) : Exact (Clo (Union T X)) (ARep.join eqvV acc x) :=
  join_exact_clo eqvV_iff hacc hx

/-- A rule that gives nothing leaves the rep exact. -/
theorem union_none {T X : Outcome → Prop} {acc : ARep} (hacc : Exact (Clo T) acc)
    (hx : ∀ o, ¬ X o) : Exact (Clo (Union T X)) acc :=
  exact_congr (clo_congr (fun o => by simp [Union, hx o])) hacc

theorem forceRep_exact (E : Place → ARec) (t : Thunk)
    (h : ∀ e Ψ, t = .pending e Ψ → PRep w ⟨Ψ, e⟩ (E ⟨Ψ, e⟩)) :
    Exact (Clo (Late.PickOut w t)) (forceRep E t) := by
  cases t with
  | ready v =>
    refine exact_congr (clo_congr (fun o => ?_)) (exact_clo (ofOutcome_exact (.val v)))
    constructor
    · rintro rfl
      exact Late.PickOut.ready
    · intro h
      cases h
      rfl
  | pending e Ψ =>
    obtain ⟨hn, hl⟩ := h e Ψ rfl
    by_cases hc : w.cut
    · refine exact_congr (clo_congr (fun o => ?_)) (exact_clo (hl hc).1)
      constructor
      · exact Late.PickOut.late hc
      · intro h
        cases h with
        | pending hn _ => exact absurd hc hn
        | late _ h => exact h
    · refine exact_congr (clo_congr (fun o => ?_)) (exact_clo (rep_exact (hn hc)))
      constructor
      · exact Late.PickOut.pending hc
      · intro h
        cases h with
        | pending _ h => exact h
        | late h _ => exact absurd h hc

theorem joinForced_exact (E : Place → ARec) :
    ∀ (ts : List Thunk) {T : Outcome → Prop} {acc : ARep}, Exact (Clo T) acc →
      (∀ e Ψ, Thunk.pending e Ψ ∈ ts → PRep w ⟨Ψ, e⟩ (E ⟨Ψ, e⟩)) →
      Exact (Clo (Union T (fun o => ∃ t ∈ ts, Late.PickOut w t o))) (joinForced E ts acc)
  | [], T, acc, hacc, _ => union_none hacc (fun o ⟨t, ht, _⟩ => by cases ht)
  | t :: ts, T, acc, hacc, hp => by
    have h1 := join_rule hacc (forceRep_exact E t (fun e Ψ he => hp e Ψ (by simp [he])))
    have h2 := joinForced_exact E ts h1 (fun e Ψ he => hp e Ψ (List.mem_cons_of_mem _ he))
    refine exact_congr (clo_congr (fun o => ?_)) h2
    simp only [Union, List.mem_cons, exists_eq_or_imp]
    tauto

theorem pickOut_of_force (hc : ¬ w.cut) {t : Thunk} {o : Outcome} (h : Late.ForceOut w t o) :
    Late.PickOut w t o := by
  cases h with
  | ready => exact .ready
  | pending h => exact .pending hc h

/-- The ready elements of the families of a record force to rigid values or to what its elements
force to. -/
theorem forced_cover {ρ : Place} {a : ARec} (hr : Late.ARec.Rep w ρ a) (hc : ElemsCover w ρ a)
    {t : Thunk} {o : Outcome} (ht : Late.ElemFrom w ρ t) (ho : Late.PickOut w t o) :
    RV o ∨ ∃ t' ∈ a.elems, Late.PickOut w t' o := by
  rcases (hr.elems t).mp ht with h | ⟨hcut, σ, -, x, ts, v, -, -, rfl, -⟩
  · exact Or.inr ⟨t, h, ho⟩
  · cases ho
    rcases hc hcut v ht with h | ⟨t', h, hf⟩
    · exact Or.inl (fun u hu => by cases hu; exact h)
    · exact Or.inr ⟨t', h, pickOut_of_force hcut hf⟩

theorem givenRep_exact {π : Place} {T : Outcome → Prop} {acc : ARep} (hacc : Exact (Clo T) acc) :
    Exact (Clo (Union T (GivenOut w π))) (givenRep w π acc) := by
  unfold givenRep
  by_cases hO : OpenedAt w π
  · simp only [hO, ↓reduceIte]
    obtain ⟨l, fb, D, m, he, hb, hD, hm, hs⟩ := hO
    have hg : Exact (Clo (GivenOut w π)) topR := by
      refine mkTop (Or.inl ⟨presentOut, ⟨l, fb, D, m, he, hb, hD, hm, hs, Or.inr presentOut_rv⟩,
        presentOut_has⟩) rfl ?_ ?_ ?_
      · intro j
        simp only [AParts.empty, List.not_mem_nil, iff_false]
        rintro ⟨l', fb', D', m', he', hb', hD', hm', hs', h | h⟩
        · cases h
        · exact not_rigid_inst' j (val_rv h)
      · intro v hv hl _
        simp only [AParts.empty, List.not_mem_nil, iff_false]
        rintro ⟨l', fb', D', m', he', hb', hD', hm', hs', h | h⟩
        · cases h
          exact hl ⟨_, rfl⟩
        · exact hv (val_rv h)
      · intro v hv
        simp [AParts.empty] at hv
    exact join_rule hacc hg
  · simp only [hO, ↓reduceIte]
    exact union_none hacc (fun o ⟨l, fb, D, m, he, hb, hD, hm, hs, _⟩ =>
      hO ⟨l, fb, D, m, he, hb, hD, hm, hs⟩)

theorem unknown_exact {π : Place} {T : Outcome → Prop} {acc : ARep} (hacc : Exact (Clo T) acc) :
    Exact (Clo (Union T (UnknownOut π)))
      (if π.IsElement then ARep.join eqvV acc topR else acc) := by
  by_cases he : π.IsElement
  · simp only [he, ↓reduceIte]
    exact exact_congr (clo_congr (fun o => by simp [Union, UnknownOut, he])) (join_rule hacc topR_exact)
  · simp only [he, ↓reduceIte]
    exact union_none hacc (fun o h => he h.1)

theorem elementRep_exact {π : Place} {R E : Place → ARec} (hR : ReadsExact w R E π)
    {T : Outcome → Prop} {acc : ARep} (hacc : Exact (Clo T) acc) :
    Exact (Clo (Union T (Union (UnknownOut π) (ElementOut w π)))) (elementRep R E π acc) := by
  have h1 := unknown_exact (π := π) hacc
  unfold elementRep
  rcases hl : elemList? π with _ | lp
  · simp only
    refine exact_congr (clo_congr (fun o => ?_)) h1
    simp only [Union, ElementOut, hl, reduceCtorEq, false_and, exists_false, or_false]
  · simp only
    have hE := hR.elem lp hl
    have he := elemList?_isElement hl
    have h2 := joinForced_exact E (R lp).elems h1 hE.forced
    refine exact_congr (clo_congr (fun o => ?_)) h2
    simp only [Union]
    constructor
    · rintro ((h | h) | ⟨t, ht, ho⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨lp, t, hl, (hE.rep.elems t).mpr (Or.inl ht), ho⟩)
    · rintro (h | h | ⟨lp', t, hl', ht, ho⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · rw [hl] at hl'
        cases hl'
        rcases forced_cover hE.rep hE.cover ht ho with h | h
        · exact Or.inl (Or.inr ⟨he, h⟩)
        · exact Or.inr h

theorem pickRep_exact {π : Place} {R E : Place → ARec} (hR : ReadsExact w R E π)
    {T : Outcome → Prop} {acc : ARep} (hacc : Exact (Clo T) acc) :
    Exact (Clo (Union T (PickOut w π))) (pickRep R E π acc) := by
  unfold pickRep
  rcases hx : π.expr.picksFrom? with _ | l
  · simp only
    exact union_none hacc (fun o ⟨l, h, _⟩ => by rw [hx] at h; cases h)
  · simp only
    have hr := hR.pick l hx
    by_cases ht : (R ⟨π.frame, l⟩).rep.isTop = true
    · simp only [ht, ↓reduceIte]
      have hm := (AbsStep.rep_isTop hr).mp ht
      have hE := hR.pickElems l hx hm
      have h2 := joinForced_exact E (R ⟨π.frame, l⟩).elems (join_rule hacc topR_exact) hE.forced
      refine exact_congr (clo_congr (fun o => ?_)) h2
      simp only [Union, PickOut, hx, Option.some.injEq, exists_eq_left', hm, true_and]
      constructor
      · rintro ((h | h) | ⟨t, ht, ho⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨t, (hE.rep.elems t).mpr (Or.inl ht), ho⟩)
      · rintro (h | h | ⟨t, ht, ho⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · rcases forced_cover hE.rep hE.cover ht ho with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hm : ¬ Late.MayBePresent w ⟨π.frame, l⟩ := fun h => ht ((AbsStep.rep_isTop hr).mpr h)
      refine union_none hacc (fun o ⟨l', h, hm', _⟩ => ?_)
      rw [hx] at h
      cases h
      exact hm hm'

theorem bodyRep_exact {π : Place} {R E : Place → ARec} (hR : ReadsExact w R E π)
    {T : Outcome → Prop} {acc : ARep} (hacc : Exact (Clo T) acc) :
    Exact (Clo (Union T (BodyOut w π))) (bodyRep R π acc) := by
  unfold bodyRep
  rcases hb : π.expr.bodyOp? with _ | ⟨l, b⟩
  · simp only
    exact union_none hacc (fun o ⟨l, b, h, _⟩ => by rw [hb] at h; cases h)
  · simp only
    have hr := hR.bodyList l b hb
    have hch := hR.changes l b hb
    have hB : ∀ o, BodyOut w π o ↔ (w.Changes ⟨π.frame, l⟩ ∧ RV o) ∨
        (π.expr = .product l b ∧ Late.MayBePresent w ⟨π.frame, l⟩ ∧ Late.MayOut w (bodyPlace π l b) o) := by
      intro o
      constructor
      · rintro ⟨l', b', h, hh⟩
        rw [hb] at h
        cases h
        exact hh
      · intro hh
        exact ⟨l, b, hb, hh⟩
    by_cases ht : (R ⟨π.frame, l⟩).rep.isTop = true
    · simp only [ht, ↓reduceIte]
      have hm := (AbsStep.rep_isTop hr).mp ht
      have hc := hch.mpr hm
      by_cases hp : π.expr = .product l b
      · simp only [hp, ↓reduceIte]
        have hbody := exact_clo (rep_exact (hR.body l b hp hm))
        have h2 := join_rule (join_rule hacc hbody) topR_exact
        refine exact_congr (clo_congr (fun o => ?_)) h2
        rw [Union, Union, Union, hB o]
        simp only [hc, true_and, hm]
        rw [← hp]
        tauto
      · simp only [hp, ↓reduceIte]
        refine exact_congr (clo_congr (fun o => ?_)) (join_rule hacc topR_exact)
        rw [Union, Union, hB o]
        simp only [hc, true_and, hp, false_and, or_false]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hm : ¬ Late.MayBePresent w ⟨π.frame, l⟩ := fun h => ht ((AbsStep.rep_isTop hr).mpr h)
      refine union_none hacc (fun o h => ?_)
      rcases (hB o).mp h with ⟨hc, -⟩ | ⟨-, hm', -⟩
      · exact hm (hch.mp hc)
      · exact hm hm'

/-- **The outcomes of the record of `π`**: the rep that `compute` builds is exact for the
outcomes of `π`, when the rep `st` of the abstract step is exact for the closure of a set `S` of
outcomes of `π` that holds every outcome of `AStep` but those that `given_rules` gives, and the
records it reads are exact. -/
theorem aComputeRep_exact {π : Place} {S : Outcome → Prop} {st : ARep} {R E : Place → ARec}
    (hst : Exact (Clo S) st) (hS1 : ∀ o, S o → Late.MayOut w π o)
    (hS2 : ∀ o, StepOut w π o → S o ∨ GivenOut w π o ∨ PickOut w π o)
    (hS3 : ∀ o, LateMemberOut w π o → S o) (hR : ReadsExact w R E π) :
    Exact (Late.MayOut w π) (aComputeRep w st R E π) :=
  exact_congr (fun o => (mayOut_iff hS1 hS2 hS3 o).symm)
    (bodyRep_exact hR (pickRep_exact hR (elementRep_exact hR (givenRep_exact hst))))

/-- The fields `top`, `single`, `plain` (and with them the lists, instances and other values) of
`ARec.Rep` for the rep that `compute` builds. -/
theorem aComputeRep_top {π : Place} {S : Outcome → Prop} {st : ARep} {R E : Place → ARec}
    (hst : Exact (Clo S) st) (hS1 : ∀ o, S o → Late.MayOut w π o)
    (hS2 : ∀ o, StepOut w π o → S o ∨ GivenOut w π o ∨ PickOut w π o)
    (hS3 : ∀ o, LateMemberOut w π o → S o) (hR : ReadsExact w R E π) :
    ((∃ p, aComputeRep w st R E π = .top p) ↔ Late.MayBePresent w π) ∧
    (∀ r, aComputeRep w st R E π = .single r → r.Rigid ∧ ∀ o, Late.MayOut w π o ↔ o = .val r) ∧
    (∀ f p, aComputeRep w st R E π = .plain f p →
      (∀ v, v.Rigid → ¬ Late.MayOut w π (.val v)) ∧ ((∃ o, Late.MayOut w π o ∧ o.NoValue) ↔ f = true)) :=
  have h := aComputeRep_exact hst hS1 hS2 hS3 hR
  ⟨h.top, h.single, h.plain⟩

end RecordJoin

end Lemma.Ir
