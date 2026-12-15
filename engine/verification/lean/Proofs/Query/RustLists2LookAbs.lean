module

public import Proofs.Query.RustLists1BodyAbs
public import Proofs.Query.RustLists2Small

/-! Part C8 of goal 5 (proof plan 2.5), run 2: the abstract side of `lookup` of `astep/lists.rs`.

A run of `lookup` reads the table and every key (`opRule_lookup`), and applies `lookupOut`
strictly. Over places none of which may have a `present` source, a witness is its outcome up to the
class of a final violation, so the search in the mode `Pass` (`search` of `astep.rs`) has, for each
outcome it gathers, an outcome of the abstract step of its class and back (`lookup_wit_exact`), and
reads what the abstract step reads (`lookup_wit_reads`).

- `strict_cov_np`: a strict operation keeps the class of its operands when the operands on the right
  have no `present` source (`strict_cov` with no premise on the operation).
- `lookup_run_outs`, `lookup_reads_all`: a run reads the table and the keys, each with an outcome;
  with every place read with an outcome and one that may have a `present` source, the reads of the
  runs are the table and the keys.
- `lookup_none`: when a place read has no outcome, the abstract step has no run.
- `lookup_present_exact`: with a place read that may have a `present` source and every place with
  an outcome, `topR` is exact for the outcomes with a `present` source. -/

@[expose] public section

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Decide
open Classical

variable {w : World}

/-- **A strict operation keeps the class** of its operands when the operands on the right have no
`present` source. -/
theorem strict_cov_np {os os' : List Outcome} (hc : List.Forall₂ WCov os os')
    (hnp : ∀ x ∈ os', ¬ x.HasPresent) {f : List Value → Option Outcome} {o : Outcome}
    (ho : strict os f = some o) : ∃ o', strict os' f = some o' ∧ WCov o o' := by
  by_cases h' : os'.all Outcome.IsVal = true
  · rw [f2_isVal hc h'] at ho
    exact ⟨o, ho, WCov.same⟩
  · obtain ⟨o', ho', -, -⟩ := combined_some h'
    have hs' : strict os' f = some o' := by
      unfold strict
      rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
      exact ho'
    refine ⟨o', hs', ?_⟩
    have h : ¬ os.all Outcome.IsVal = true := by
      intro h
      obtain ⟨x', hx', hxn'⟩ := not_all_val h'
      exact hnp x' hx' (all_val_present hc h hx' hxn')
    unfold strict at ho
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at ho
    exact combined_cov hc ho ho'

section Lookup

variable {Φ : Frame} {tb : Expr} {ks : List Expr}

/-- The places a run of `lookup` reads: the table, then every key. -/
abbrev lookupPs (Φ : Frame) (tb : Expr) (ks : List Expr) : List Place :=
  (⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩

theorem lookup_notElement : ¬ (⟨Φ, .lookup tb ks⟩ : Place).IsElement :=
  not_element_of (fun k h => by cases h)

/-- A run of `lookup`: the table and the keys read, `lookupOut` applied strictly. -/
theorem lookup_astep_iff (M : Memo) (rs : List Place) (o : Outcome) :
    AStep w M ⟨Φ, .lookup tb ks⟩ rs o ↔ rs = lookupPs Φ tb ks ∧
      (∃ os, Gets M (lookupPs Φ tb ks) os ∧ strict os (lookupOut w.ctx Φ) = some o) ∧
      o.DepthLE w.depthLimit :=
  opRule_lookup (w := w) Φ tb ks M rs o

/-- The step of `lookup` over a memo. -/
theorem lookup_step_iff {c : Ctx} (M : Memo) (rs : List Place) (o : Outcome) :
    Step c M ⟨Φ, .lookup tb ks⟩ rs o ↔ rs = lookupPs Φ tb ks ∧
      ∃ os, Gets M (lookupPs Φ tb ks) os ∧ strict os (lookupOut c Φ) = some o := by
  constructor
  · intro h
    cases h with
    | lookup hg ho => exact ⟨rfl, _, hg, ho⟩
  · rintro ⟨rfl, os, hg, ho⟩
    exact Step.lookup hg ho

theorem lookup_astep_of_step {M : Memo} {o : Outcome} {os : List Outcome}
    (hg : Gets M (lookupPs Φ tb ks) os) (ho : strict os (lookupOut w.ctx Φ) = some o)
    (hd : o.DepthLE w.depthLimit) : AStep w M ⟨Φ, .lookup tb ks⟩ (lookupPs Φ tb ks) o :=
  AStep.step (Step.lookup hg ho) lookup_notElement (no_bodyOp rfl) hd

/-- With no `present` source at a place read, the outcomes of a valid memo have none. -/
theorem gets_notPresent {M : Memo} {ps : List Place} {os : List Outcome} (hg : Gets M ps os)
    (hV : Valid w M ps) (hnt : ∀ ρ ∈ ps, ¬ MayBePresent w ρ) : ∀ x ∈ os, ¬ x.HasPresent := by
  intro x hx hp
  obtain ⟨ρ, hρ, hM⟩ := gets_mem_right hg hx
  exact hnt ρ hρ ⟨x, hV ρ hρ x hM, hp⟩

/-- Witnesses of places whose records are exact and that may have no `present` source have none. -/
theorem wit_notPresent {R : Place → ARec} {m : Mode} {M' : Memo} {ps : List Place}
    {os : List Outcome} (hg : Gets M' ps os) (hW : WitMemo w.ctx R m ps M')
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hnt : ∀ ρ ∈ ps, ¬ MayBePresent w ρ) :
    ∀ x ∈ os, ¬ x.HasPresent := by
  intro x hx hp
  obtain ⟨ρ, hρ, hM⟩ := gets_mem_right hg hx
  obtain ⟨p, hpt⟩ := witness_present_top (hW ρ hρ x hM) hp
  exact hnt ρ hρ ((hA ρ hρ).top.mp ⟨p, hpt⟩)

variable {R : Place → ARec}

/-- **A branch of witnesses of `lookup`** over places that may have no `present` source has a run
of the abstract step that reads the same places and gives an outcome of its class. -/
theorem lookup_wit_real (hA : ∀ ρ ∈ lookupPs Φ tb ks, ARec.Rep w ρ (R ρ))
    (hnt : ∀ ρ ∈ lookupPs Φ tb ks, ¬ MayBePresent w ρ)
    {M' : Memo} {rs : List Place} {o' : Outcome} (hW : WitMemo w.ctx R .pass rs M')
    (hs : Step w.ctx M' ⟨Φ, .lookup tb ks⟩ rs o') (hd : o'.DepthLE w.depthLimit) :
    rs = lookupPs Φ tb ks ∧ ∃ M o, AStep w M ⟨Φ, .lookup tb ks⟩ rs o ∧ Valid w M rs ∧
      WCov o' o := by
  obtain ⟨rfl, os', hg', ho'⟩ := (lookup_step_iff M' rs o').mp hs
  obtain ⟨M, hV, hC, -⟩ := real_memo w.ctx R .pass hW hA
  obtain ⟨os, hg, hc⟩ := gets_cov hC hg' (fun ρ hρ => hρ)
  obtain ⟨o, ho, hco⟩ := strict_cov_np hc (gets_notPresent hg hV hnt) ho'
  exact ⟨rfl, M, o, lookup_astep_of_step hg ho (wcov_depth hco _ hd), hV, hco⟩

/-- **A run of the abstract step of `lookup`** over places that may have no `present` source is a
branch of witnesses that reads the same places and gives an outcome of its class. -/
theorem lookup_real_wit (hA : ∀ ρ ∈ lookupPs Φ tb ks, ARec.Rep w ρ (R ρ))
    (hnt : ∀ ρ ∈ lookupPs Φ tb ks, ¬ MayBePresent w ρ)
    {M : Memo} {rs : List Place} {o : Outcome} (h : AStep w M ⟨Φ, .lookup tb ks⟩ rs o)
    (hV : Valid w M rs) :
    rs = lookupPs Φ tb ks ∧ ∃ o', WitOut w R .pass ⟨Φ, .lookup tb ks⟩ o' ∧ WCov o o' ∧
      ∀ ρ ∈ rs, WitRead w R .pass ⟨Φ, .lookup tb ks⟩ ρ := by
  obtain ⟨rfl, ⟨os, hg, ho⟩, hd⟩ := (lookup_astep_iff M rs o).mp h
  obtain ⟨M', hC, hW⟩ := witness_memo w.ctx R .pass (by simp) hV hA
  obtain ⟨os', hg', hc⟩ := gets_cov hC hg (fun ρ hρ => hρ)
  obtain ⟨o', ho', hco⟩ := strict_cov_np hc (wit_notPresent hg' hW hA hnt) ho
  have hs' : Step w.ctx M' ⟨Φ, .lookup tb ks⟩ (lookupPs Φ tb ks) o' := Step.lookup hg' ho'
  have hd' := wcov_depth hco _ hd
  exact ⟨rfl, o', ⟨lookup_notElement, M', _, hW, hA, hs', hd'⟩, hco,
    fun ρ hρ => ⟨lookup_notElement, M', _, o', hW, hA, hs', hd', hρ⟩⟩

/-- **`lookup` over places that may have no `present` source**: a rep exact for the closure of `T`
joined with what the search in the mode `Pass` gathers is exact for the closure of `T` joined with
the outcomes of the abstract step. -/
theorem lookup_wit_exact (hA : ∀ ρ ∈ lookupPs Φ tb ks, ARec.Rep w ρ (R ρ))
    (hnt : ∀ ρ ∈ lookupPs Φ tb ks, ¬ MayBePresent w ρ) {T : Outcome → Prop} {a : ARep}
    (ha : Exact (Clo (Union T (WitOut w R .pass ⟨Φ, .lookup tb ks⟩))) a) :
    Exact (Clo (Union T (StepOut w ⟨Φ, .lookup tb ks⟩))) a := by
  refine exact_transfer ha ?_ ?_
  · rintro o (hT | ⟨-, M', rs, hW, -, hs, hd⟩)
    · exact ⟨o, Or.inl hT, WCov.same⟩
    · obtain ⟨-, M, o', h1, h2, hc⟩ := lookup_wit_real hA hnt hW hs hd
      exact ⟨o', Or.inr ⟨M, _, h1, h2⟩, hc⟩
  · rintro o (hT | ⟨M, rs, h1, hV⟩)
    · exact ⟨o, Or.inl hT, WCov.same⟩
    · obtain ⟨-, o', h, hc, -⟩ := lookup_real_wit (R := R) hA hnt h1 hV
      exact ⟨o', Or.inr h, hc⟩

/-- **The reads of the search of `lookup`** over places that may have no `present` source are those
of the abstract step. -/
theorem lookup_wit_reads (hA : ∀ ρ ∈ lookupPs Φ tb ks, ARec.Rep w ρ (R ρ))
    (hnt : ∀ ρ ∈ lookupPs Φ tb ks, ¬ MayBePresent w ρ) (ρ : Place) :
    WitRead w R .pass ⟨Φ, .lookup tb ks⟩ ρ ↔
      ∃ M rs o, AStep w M ⟨Φ, .lookup tb ks⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
  constructor
  · rintro ⟨-, M', rs, o, hW, -, hs, hd, hρ⟩
    obtain ⟨-, M, o', h1, h2, -⟩ := lookup_wit_real hA hnt hW hs hd
    exact ⟨M, rs, o', h1, h2, hρ⟩
  · rintro ⟨M, rs, o, h1, hV, hρ⟩
    exact (lookup_real_wit (R := R) hA hnt h1 hV).2.choose_spec.2.2 ρ hρ

/-! ## The `Top` cases -/

/-- A run of `lookup` reads the table and the keys, each of which then may have an outcome. -/
theorem lookup_run_outs {M : Memo} {rs : List Place} {o : Outcome}
    (h : AStep w M ⟨Φ, .lookup tb ks⟩ rs o) (hV : Valid w M rs) :
    rs = lookupPs Φ tb ks ∧ ∀ ρ ∈ lookupPs Φ tb ks, ∃ x, MayOut w ρ x := by
  obtain ⟨rfl, ⟨os, hg, -⟩, -⟩ := (lookup_astep_iff M rs o).mp h
  refine ⟨rfl, fun ρ hρ => ?_⟩
  obtain ⟨x, hx⟩ := gets_mem_left hg hρ
  exact ⟨x, hV ρ hρ x hx⟩

/-- **A place read with no outcome**: the abstract step of `lookup` has no run. -/
theorem lookup_none (he : ∃ ρ ∈ lookupPs Φ tb ks, ∀ x, ¬ MayOut w ρ x) :
    ∀ M rs o, AStep w M ⟨Φ, .lookup tb ks⟩ rs o → ¬ Valid w M rs := by
  intro M rs o h hV
  obtain ⟨ρ, hρ, hn⟩ := he
  obtain ⟨-, hall⟩ := lookup_run_outs h hV
  obtain ⟨x, hx⟩ := hall ρ hρ
  exact hn x hx

/-- A place read may have a `present` source and every place read an outcome: a run passes the
source on. -/
theorem lookup_present_run (hall : ∀ ρ ∈ lookupPs Φ tb ks, ∃ x, MayOut w ρ x)
    (hm : ∃ ρ ∈ lookupPs Φ tb ks, MayBePresent w ρ) :
    ∃ M o, AStep w M ⟨Φ, .lookup tb ks⟩ (lookupPs Φ tb ks) o ∧ Valid w M (lookupPs Φ tb ks) ∧
      o.HasPresent := by
  obtain ⟨ρ₀, hρ₀, p, hp, hpp⟩ := hm
  let ch : Place → Outcome := fun r =>
    if r = ρ₀ then p else if h : ∃ x, MayOut w r x then h.choose else p
  have hch : ∀ r ∈ lookupPs Φ tb ks, MayOut w r (ch r) := by
    intro r hr
    by_cases h1 : r = ρ₀
    · subst h1
      simp only [ch, ↓reduceIte]
      exact hp
    · simp only [ch, h1, ↓reduceIte]
      rw [dite_eq_left_of_eq_true (eq_true (hall r hr))]
      exact (hall r hr).choose_spec
  have hnv : ¬ ((lookupPs Φ tb ks).map ch).all Outcome.IsVal = true := by
    intro hv
    have := List.all_eq_true.mp hv (ch ρ₀) (List.mem_map_of_mem hρ₀)
    simp only [ch, ↓reduceIte] at this
    cases p with
    | val v => exact present_noValue hpp v rfl
    | violation => simp [Outcome.IsVal] at this
  obtain ⟨o, ho, -, hop⟩ := combined_some hnv
  have hs : strict ((lookupPs Φ tb ks).map ch) (lookupOut w.ctx Φ) = some o := by
    unfold strict
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnv)]
    exact ho
  refine ⟨fun r => some (ch r), o, lookup_astep_of_step (gets_fun ch _) hs
    (depth_noValue (combined_noValue ho).1 _), valid_fun hch, ?_⟩
  exact hop.mpr ⟨p, List.mem_map.mpr ⟨ρ₀, hρ₀, by simp [ch]⟩, hpp⟩

/-- **The reads of `lookup`** when every place read may have an outcome and one may have a
`present` source: the table and the keys. -/
theorem lookup_reads_all (hall : ∀ ρ ∈ lookupPs Φ tb ks, ∃ x, MayOut w ρ x)
    (hm : ∃ ρ ∈ lookupPs Φ tb ks, MayBePresent w ρ) (ρ : Place) :
    (∃ M rs o, AStep w M ⟨Φ, .lookup tb ks⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      ρ ∈ lookupPs Φ tb ks := by
  constructor
  · rintro ⟨M, rs, o, h, hV, hρ⟩
    obtain ⟨rfl, -⟩ := lookup_run_outs h hV
    exact hρ
  · intro hρ
    obtain ⟨M, o, h, hV, -⟩ := lookup_present_run hall hm
    exact ⟨M, _, o, h, hV, hρ⟩

/-- **The reads of `lookup`** when a place read has no outcome: none. -/
theorem lookup_reads_none (he : ∃ ρ ∈ lookupPs Φ tb ks, ∀ x, ¬ MayOut w ρ x) (ρ : Place) :
    ¬ ∃ M rs o, AStep w M ⟨Φ, .lookup tb ks⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
  rintro ⟨M, rs, o, h, hV, -⟩
  exact lookup_none he M rs o h hV

/-- `Clo` of a set of violations with one that has a `present` source: every violation and every
rigid value. -/
theorem clo_present_rv {S : Outcome → Prop} (hS : ∀ o, S o → o.HasPresent)
    (hp : ∃ o, S o) (o : Outcome) : Clo S o ↔ Clo RV o := by
  obtain ⟨o₀, h₀⟩ := hp
  have hsp : Spread S := Or.inl ⟨o₀, h₀, hS o₀ h₀⟩
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact Or.inl (fun v hv => absurd (hv ▸ hS o h) (RecordJoin.val_not_present v))
    · exact Or.inl h
  · rintro (h | ⟨-, h⟩) <;> exact Or.inr ⟨hsp, h⟩

/-- **`lookup` with a place read that may have a `present` source**, every place read with an
outcome: `topR` is exact for the closure of the outcomes of the abstract step with a `present`
source. -/
theorem lookup_present_exact (hall : ∀ ρ ∈ lookupPs Φ tb ks, ∃ x, MayOut w ρ x)
    (hm : ∃ ρ ∈ lookupPs Φ tb ks, MayBePresent w ρ) :
    Exact (Clo (fun o => StepOut w ⟨Φ, .lookup tb ks⟩ o ∧ o.HasPresent)) topR := by
  obtain ⟨M, o, h, hV, hp⟩ := lookup_present_run hall hm
  exact exact_congr (fun o' => (clo_present_rv (fun _ h => h.2) ⟨o, ⟨M, _, h, hV⟩, hp⟩ o').symm)
    topR_exact

/-- **`lookup` with a place read with no outcome**: the empty rep is exact for the closure of every
set of its outcomes. -/
theorem lookup_none_exact (he : ∃ ρ ∈ lookupPs Φ tb ks, ∀ x, ¬ MayOut w ρ x)
    (P : Outcome → Prop) :
    Exact (Clo (fun o => StepOut w ⟨Φ, .lookup tb ks⟩ o ∧ P o)) ARep.empty :=
  exact_congr (clo_congr fun o => ⟨False.elim, fun ⟨⟨M, rs, h, hV⟩, _⟩ => lookup_none he M rs o h hV⟩)
    exact_empty

end Lookup

end Lemma.Link.QueryLists
