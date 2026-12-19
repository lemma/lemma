module
public import Specification.Ir.Query
public import Proofs.Stability
public import Proofs.Explains
public import Proofs.QueryStepFacts

/-! Facts of the query: the requests that widen a request, the world of what
a place may yet be growing with the keys it may supply, keys with unknown positions, and the
answer of a request being a derivation in its own world. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Widening -/

theorem Ctx.evidence_eq {c c' : Ctx} (hprog : c'.prog = c.prog) (hann : c'.ann = c.ann) :
    c'.evidence = c.evidence := by
  unfold Ctx.evidence
  rw [hprog, hann]

/-- An accepted request widens itself. -/
theorem Widens.refl {c : Ctx} {A : Annotations} (hS : Setup c A) : Widens c c :=
  ⟨⟨rfl, rfl, rfl, fun _ _ h => h, fun _ h h' => absurd h h'⟩, hS.intake.legal⟩

/-- An accepted extension widens the request it extends. -/
theorem Widens.of_extends {c c' : Ctx} {A : Annotations} (hS' : Setup c' A)
    (hE : Extends c c') : Widens c c' :=
  ⟨hE, hS'.intake.legal⟩

/-- Widening is transitive. -/
theorem Widens.trans {c c' c'' : Ctx} (h : Widens c c') (h' : Widens c' c'') : Widens c c'' := by
  obtain ⟨⟨hp, hδ, ha, hreq, hnew⟩, -⟩ := h
  obtain ⟨⟨hp', hδ', ha', hreq', hnew'⟩, hk''⟩ := h'
  refine ⟨⟨hp'.trans hp, hδ'.trans hδ, ha'.trans ha, fun k v hv => hreq' k v (hreq k v hv), ?_⟩, hk''⟩
  intro k hk hk''
  by_cases hk' : c'.req k = none
  · have := hnew' k hk' hk''
    rw [Ctx.evidence_eq hp ha, hp] at this
    exact this
  · exact hnew k hk hk'

/-! ## Keys with unknown positions -/

theorem Segment.matches_self {s : Segment} (h : s ≠ .position 0) : Segment.Matches s s := by
  cases s with
  | position j =>
    cases j with
    | zero => exact absurd rfl h
    | succ j => simp [Segment.Matches]
  | label l => simp [Segment.Matches]
  | application n => simp [Segment.Matches]

/-- A key without the position `0` matches itself. -/
theorem Key.matches_self {κ : Key} (h : Segment.position 0 ∉ κ) : Key.Matches κ κ := by
  induction κ with
  | nil => exact List.Forall₂.nil
  | cons s κ ih =>
    refine List.Forall₂.cons (Segment.matches_self fun he => h (he ▸ List.mem_cons_self)) ?_
    exact ih fun h' => h (List.mem_cons_of_mem _ h')

theorem Frame.keyOf_no_zero {Φ : Frame} {l : Nat} (h : Segment.position 0 ∉ Φ.instance.path) :
    Segment.position 0 ∉ Φ.keyOf l := by
  unfold Frame.keyOf
  simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
  exact h

/-! ## Monotonicity in the keys that the world may supply -/

section Mono

variable {c : Ctx} {Ch : Place → Prop} {O O' : Frame → Nat → Prop} {R : Prop} {n : Nat}

theorem World.Supplies.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {Φ : Frame} {l : Nat}
    (h : World.Supplies ⟨c, O, R, Ch, n⟩ Φ l) : World.Supplies ⟨c, O', R, Ch, n⟩ Φ l :=
  hO Φ l h

theorem World.Unsettled.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {Φ : Frame} {l : Nat} {T : Ty}
    (h : World.Unsettled ⟨c, O, R, Ch, n⟩ Φ l T) : World.Unsettled ⟨c, O', R, Ch, n⟩ Φ l T := by
  rcases h with h | h
  · exact Or.inl (h.mono hO)
  · exact Or.inr h

mutual

theorem AStep.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {M : Memo} {π : Place} {rs : List Place} {o : Outcome} :
    AStep ⟨c, O, R, Ch, n⟩ M π rs o → AStep ⟨c, O', R, Ch, n⟩ M π rs o
  | .step h he hc => .step h he hc
  | .supplied hb hD hm hs ho =>
    .supplied hb hD hm (hs.mono hO) (match ho with
      | .shape => .shape
      | .rows hT => .rows hT)
  | .openReads hb hD hm hs hsh hf hu => .openReads hb hD hm (hs.mono hO) hsh hf (UnitReads.mono hO hu)
  | .member hj hD hm h => .member (MayOut.mono hO hj) hD hm h
  | .head hl hv h => .head (MayOut.mono hO hl) hv h
  | .tail hl hv ht h => .tail (MayOut.mono hO hl) hv ht h
  | .found hl hv ht hf hc h hch =>
    .found (MayOut.mono hO hl) hv ht (fun k' t' hk ht' => MayOut.mono hO (hf k' t' hk ht'))
      (MayOut.mono hO hc) h hch
  | .keys hx hl hv h ho => .keys hx (MayOut.mono hO hl) hv (KeysW.mono hO h) ho

theorem KeysW.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {ts : List Thunk} {rs : List Place}
    {os : List Outcome} : KeysW ⟨c, O, R, Ch, n⟩ ts rs os → KeysW ⟨c, O', R, Ch, n⟩ ts rs os
  | .nil => .nil
  | .cons h hp hl hk hr =>
    .cons (ForceOut.mono hO h) hp hl (fun n p x h1 h2 => MayOut.mono hO (hk n p x h1 h2))
      (KeysW.mono hO hr)
  | .none h hn hr => .none (ForceOut.mono hO h) hn (KeysW.mono hO hr)

theorem AInstanceAt.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {q : Key} {i : Instance} {rs : List Place} :
    AInstanceAt ⟨c, O, R, Ch, n⟩ q i rs → AInstanceAt ⟨c, O', R, Ch, n⟩ q i rs
  | .root => .root
  | .app hi he h hp => .app (AInstanceAt.mono hO hi) he (MayOut.mono hO h) hp
  | .row hi hD hmm hr ht h hp =>
    .row (AInstanceAt.mono hO hi) hD hmm hr (ElemFrom.mono hO ht) (ForceOut.mono hO h) hp

theorem UnitReads.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {f : Key × Nat × Nat × Int} {rs : List Place} :
    UnitReads ⟨c, O, R, Ch, n⟩ f rs → UnitReads ⟨c, O', R, Ch, n⟩ f rs
  | .size hκ hi => .size hκ (AInstanceAt.mono hO hi)
  | .list hq hκ hi hD hm hr => .list hq hκ (AInstanceAt.mono hO hi) hD hm hr

theorem MayOut.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {π : Place} {o : Outcome} :
    MayOut ⟨c, O, R, Ch, n⟩ π o → MayOut ⟨c, O', R, Ch, n⟩ π o
  | .step h hr => .step (AStep.mono hO h) fun r hr' o' hm => MayOut.mono hO (hr r hr' o' hm)
  | .free h₁ hp hv => .free (MayOut.mono hO h₁) hp hv
  | .split h₁ h₂ hne hv => .split (MayOut.mono hO h₁) (MayOut.mono hO h₂) hne hv
  | .opened hb hD hm hs hv => .opened hb hD hm (hs.mono hO) hv
  | .unknown he hv => .unknown he hv
  | .element hk ht ho => .element hk (ElemFrom.mono hO ht) (ForceOut.mono hO ho)
  | .pick hx h₁ hp ht ho =>
    .pick hx (MayOut.mono hO h₁) hp (ElemFrom.mono hO ht) (ForceOut.mono hO ho)
  | .pickFree hx h₁ hp hv => .pickFree hx (MayOut.mono hO h₁) hp hv
  | .product h₁ hp ho => .product (MayOut.mono hO h₁) hp (MayOut.mono hO ho)
  | .changing hb hc hv => .changing hb hc hv

theorem ForceOut.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {t : Thunk} {o : Outcome} :
    ForceOut ⟨c, O, R, Ch, n⟩ t o → ForceOut ⟨c, O', R, Ch, n⟩ t o
  | .ready => .ready
  | .pending h => .pending (MayOut.mono hO h)

theorem ElemFrom.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {π : Place} {t : Thunk} :
    ElemFrom ⟨c, O, R, Ch, n⟩ π t → ElemFrom ⟨c, O', R, Ch, n⟩ π t
  | .list h hv ht => .list (MayOut.mono hO h) hv ht
  | .map h₁ hp => .map (MayOut.mono hO h₁) hp
  | .pass hr hf ht => .pass (MayRead'.mono hO hr) hf (ElemFrom.mono hO ht)
  | .member hj hD hm hr ht =>
    .member (MayOut.mono hO hj) hD hm (MayRead'.mono hO hr) (ElemFrom.mono hO ht)
  | .picked hx h₁ hp hl ht =>
    .picked hx (MayOut.mono hO h₁) hp (ElemFrom.mono hO hl) (ElemFrom.mono hO ht)
  | .head hl hv ho ht => .head (MayOut.mono hO hl) hv (MayOut.mono hO ho) (ElemFrom.mono hO ht)
  | .tail hl hv hlt ho ht =>
    .tail (MayOut.mono hO hl) hv hlt (MayOut.mono hO ho) (ElemFrom.mono hO ht)
  | .found hl hv hk hf hc hch ho ht =>
    .found (MayOut.mono hO hl) hv hk (fun k' t' hk' ht' => MayOut.mono hO (hf k' t' hk' ht'))
      (MayOut.mono hO hc) hch (MayOut.mono hO ho) (ElemFrom.mono hO ht)
  | .fallback hb hr ho ht => .fallback hb hr (MayOut.mono hO ho) (ElemFrom.mono hO ht)

theorem MayRead'.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {π ρ : Place} :
    MayRead' ⟨c, O, R, Ch, n⟩ π ρ → MayRead' ⟨c, O', R, Ch, n⟩ π ρ
  | .step h hr hρ =>
    .step (AStep.mono hO h) (fun r hr' o' hm => MayOut.mono hO (hr r hr' o' hm)) hρ
  | .listOf hb hc => .listOf hb hc
  | .body hb h₁ hp => .body hb (MayOut.mono hO h₁) hp
  | .element hk ht => .element hk (ElemFrom.mono hO ht)
  | .pick hx h₁ hp ht => .pick hx (MayOut.mono hO h₁) hp (ElemFrom.mono hO ht)
  | .keyElem hx h₁ hp ht => .keyElem hx (MayOut.mono hO h₁) hp (ElemFrom.mono hO ht)
  | .keyPlace hx h₁ hp ht hj hk hρ =>
    .keyPlace hx (MayOut.mono hO h₁) hp (ElemFrom.mono hO ht) (ForceOut.mono hO hj) hk hρ
  | .supplied hb hD hm hr hsh hf hu hρ => .supplied hb hD hm hr hsh hf (UnitReads.mono hO hu) hρ

end

theorem MayBePresent.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {π : Place}
    (h : MayBePresent ⟨c, O, R, Ch, n⟩ π) : MayBePresent ⟨c, O', R, Ch, n⟩ π :=
  let ⟨o, ho, hp⟩ := h
  ⟨o, ho.mono hO, hp⟩

theorem Reaches.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {π ρ : Place}
    (h : Reaches ⟨c, O, R, Ch, n⟩ π ρ) : Reaches ⟨c, O', R, Ch, n⟩ π ρ := by
  induction h with
  | here => exact .here
  | read _ hr ih => exact .read ih (hr.mono hO)

theorem Pending.mono (hO : ∀ Φ l, O Φ l → O' Φ l) {π ρ : Place}
    (h : Pending ⟨c, O, R, Ch, n⟩ π ρ) : Pending ⟨c, O', R, Ch, n⟩ π ρ := by
  induction h with
  | here h => exact .here (h.mono hO)
  | read _ hr hp ih => exact .read ih (hr.mono hO) (hp.mono hO)

end Mono

/-! ## Instances at paths -/

/-- The instance that `AInstanceAt` reaches is at its key. -/
theorem AInstanceAt.path_eq {w : World} {p : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w p i rs) : i.path = p := by
  cases h with
  | root => rfl
  | app _ _ _ hp => exact hp
  | row _ _ _ _ _ _ hp => exact hp

/-! ## Pending -/

/-- The place a pending chain starts from may have a `present` source. -/
theorem Pending.head {w : World} {π ρ : Place} (h : Pending w π ρ) : MayBePresent w π := by
  induction h with
  | here h => exact h
  | read _ _ _ ih => exact ih

/-- The place a pending chain ends at may have a `present` source. -/
theorem Pending.last {w : World} {π ρ : Place} (h : Pending w π ρ) : MayBePresent w ρ := by
  cases h with
  | here h => exact h
  | read _ _ hp => exact hp

/-- A pending chain from a place that the rule of `π` may read is one from `π`, when `π` may have a
`present` source. -/
theorem Pending.cons {w : World} {π ρ τ : Place} (hπ : MayBePresent w π)
    (hr : MayRead' w π ρ) (h : Pending w ρ τ) : Pending w π τ := by
  induction h with
  | here h => exact .read (.here hπ) hr h
  | read _ hr' hp ih => exact .read ih hr' hp

/-- A pending chain is a chain of reads. -/
theorem Pending.reaches {w : World} {π ρ : Place} (h : Pending w π ρ) : Reaches w π ρ := by
  induction h with
  | here => exact .here
  | read _ hr _ ih => exact .read ih hr

/-! ## `present` and final sources -/

theorem Outcome.hasPresent_iff_not_allFinal (o : Outcome) : o.HasPresent ↔ ¬ o.AllFinal := by
  unfold Outcome.HasPresent Outcome.AllFinal
  constructor
  · rintro ⟨s, hs, hp⟩ hA
    have := hA s hs
    simp [Source.IsFinal, hp] at this
  · intro h
    push Not at h
    obtain ⟨s, hs, hf⟩ := h
    refine ⟨s, hs, ?_⟩
    by_contra hne
    exact hf (Source.isFinal_of_ne hne)

theorem Outcome.allFinal_of_not_hasPresent {o : Outcome} (h : ¬ o.HasPresent) : o.AllFinal := by
  by_contra hA
  exact h ((Outcome.hasPresent_iff_not_allFinal o).mpr hA)

/-! ## The answer is a derivation in its world (L1) -/

/-- The world in which the answer of `c` is a derivation: the requests that widen `c`, with no place
that may change. -/
noncomputable def Ctx.answerWorld (c : Ctx) : World :=
  c.wideningCh (fun _ => False)

/-- In an answer of `c` in which no place is the unknown element, every entry's outcome is one that
its place may have in a world of `c` in which no place changes, and every place it reads is one
that its rule may read. -/
theorem answer_mayOut {c : Ctx} {w : World} {es : List Entry} (hA : IsAnswer c es)
    (hc : w.ctx = c) (hch : ∀ ρ, ¬ w.Changes ρ)
    (hel : ∀ e ∈ es, ¬ e.place.IsElement) : ∀ (i : Nat) (e : Entry), es[i]? = some e →
      MayOut w e.place e.outcome ∧ ∀ ρ ∈ e.reads, MayRead' w e.place ρ := by
  subst hc
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he
    have hmem := List.mem_of_getElem? he
    have hs : AStep w (Memo.ofEntries (es.take i)) e.place e.reads e.outcome :=
      .step (hA.2 i e he) (hel e hmem) (fun _ _ _ => hch _)
    have hr : ∀ r ∈ e.reads, ∀ o', Memo.ofEntries (es.take i) r = some o' →
        MayOut w r o' := by
      intro r _ o' hm
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hm
      have := (ih k hk a hka).1
      rw [hap, hao] at this
      exact this
    exact ⟨.step hs hr, fun ρ hρ => .step hs hr hρ⟩

end Lemma.Ir
