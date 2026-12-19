module

public import Proofs.Query.RustLists2KeyedAbs

/-! The abstract side of `lookup` of `astep/lists.rs`.

A run of `lookup` reads the table and every key (`opRule_lookup`), and applies `lookupOut`
strictly. Over places none of which may have a `present` source, a witness is its outcome up to the
class of a final violation, so the search in the mode `Pass` (`search` of `astep.rs`) has, for each
outcome it gathers, an outcome of the abstract step of its class and back (`lookup_wit_exact`), and
reads what the abstract step reads (`lookup_wit_reads`).

- `lookup_run_outs`, `lookup_reads_all`: a run reads the table and the keys, each with an outcome;
  with every place read with an outcome and one that may have a `present` source, the reads of the
  runs are the table and the keys.
- `lookup_none`: when a place read has no outcome, the abstract step has no run.
- `lookup_present_exact`: with a place read that may have a `present` source and every place with
  an outcome, `topR` is exact for the outcomes with a `present` source. -/

@[expose] public section

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Decide
open Classical

variable {w : Late.World}

section Lookup

variable {Φ : Ir.Frame} {tb : Expr} {ks : List Expr}

/-- The places a run of `lookup` reads: the table, then every key. -/
abbrev lookupPs (Φ : Ir.Frame) (tb : Expr) (ks : List Expr) : List Place :=
  (⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩

theorem lookup_notElement : ¬ (⟨Φ, .lookup tb ks⟩ : Place).IsElement :=
  not_element_of (fun k h => by cases h)

/-- A run of `lookup`: the table and the keys read, `lookupOut` applied strictly. -/
theorem lookup_astep_iff (M : Memo) (rs : List Place) (o : Outcome) :
    Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o ↔ rs = lookupPs Φ tb ks ∧
      (∃ os, Gets M (lookupPs Φ tb ks) os ∧ strict os (lookupOut w.ctx Φ) = some o) ∧
        (w.CutAt Φ tb → ∀ v, o = .val v → v.Rigid) := by
  constructor
  · intro hA
    cases hA with
    | step h _ _ hl =>
      cases h with
      | lookup hg ho =>
        refine ⟨rfl, ⟨_, hg, ho⟩, fun hc v hv => ?_⟩
        rcases (hl tb rfl hc).2 v hv with h | ⟨_, h⟩
        · exact h
        · cases h
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · rintro ⟨rfl, ⟨os, hg, ho⟩, hc⟩
    exact Late.AStep.step (Step.lookup hg ho) lookup_notElement (no_bodyOp rfl) fun x hx h => by
      cases hx
      exact ⟨Or.inr ⟨_, _, rfl⟩, fun v hv => Or.inl (hc h v hv)⟩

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
    (hc : w.CutAt Φ tb → ∀ v, o = .val v → v.Rigid) :
    Late.AStep w M ⟨Φ, .lookup tb ks⟩ (lookupPs Φ tb ks) o :=
  (lookup_astep_iff M _ o).mpr ⟨rfl, ⟨os, hg, ho⟩, hc⟩

/-- With no `present` source at a place read, the outcomes of a valid memo have none. -/
theorem gets_notPresent {M : Memo} {ps : List Place} {os : List Outcome} (hg : Gets M ps os)
    (hV : Valid w M ps) (hnt : ∀ ρ ∈ ps, ¬ Late.MayBePresent w ρ) : ∀ x ∈ os, ¬ x.HasPresent := by
  intro x hx hp
  obtain ⟨ρ, hρ, hM⟩ := gets_mem_right hg hx
  exact hnt ρ hρ ⟨x, hV ρ hρ x hM, hp⟩

/-- Witnesses of places whose records are exact and that may have no `present` source have none. -/
theorem wit_notPresent {R : Place → ARec} {m : Mode} {M' : Memo} {ps : List Place}
    {os : List Outcome} (hg : Gets M' ps os) (hW : WitMemo w.ctx R m ps M')
    (hA : ∀ ρ ∈ ps, Late.ARec.Rep w ρ (R ρ)) (hnt : ∀ ρ ∈ ps, ¬ Late.MayBePresent w ρ) :
    ∀ x ∈ os, ¬ x.HasPresent := by
  intro x hx hp
  obtain ⟨ρ, hρ, hM⟩ := gets_mem_right hg hx
  obtain ⟨p, hpt⟩ := witness_present_top (hW ρ hρ x hM) hp
  exact hnt ρ hρ ((hA ρ hρ).top.mp ⟨p, hpt⟩)

variable {R : Place → ARec}

/-- **A branch of witnesses of `lookup`** over places that may have no `present` source has a run
of the abstract step that reads the same places and gives an outcome of its class. -/
theorem lookup_wit_real (hcut : ¬ w.CutAt Φ tb)
    (hA : ∀ ρ ∈ lookupPs Φ tb ks, Late.ARec.Rep w ρ (R ρ))
    (hnt : ∀ ρ ∈ lookupPs Φ tb ks, ¬ Late.MayBePresent w ρ)
    {M' : Memo} {rs : List Place} {o' : Outcome} (hW : WitMemo w.ctx R .pass rs M')
    (hs : Step w.ctx M' ⟨Φ, .lookup tb ks⟩ rs o') :
    rs = lookupPs Φ tb ks ∧ ∃ M o, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o ∧ Valid w M rs ∧
      WCov o' o := by
  obtain ⟨rfl, os', hg', ho'⟩ := (lookup_step_iff M' rs o').mp hs
  obtain ⟨M, hV, hC, -⟩ := real_memo w.ctx R .pass hW hA
  obtain ⟨os, hg, hc⟩ := gets_cov hC hg' (fun ρ hρ => hρ)
  obtain ⟨o, ho, hco⟩ := strict_cov_np hc (gets_notPresent hg hV hnt) ho'
  exact ⟨rfl, M, o, lookup_astep_of_step hg ho fun h => absurd h hcut, hV, hco⟩

/-- **A run of the abstract step of `lookup`** over places that may have no `present` source is a
branch of witnesses that reads the same places and gives an outcome of its class. -/
theorem lookup_real_wit (hA : ∀ ρ ∈ lookupPs Φ tb ks, Late.ARec.Rep w ρ (R ρ))
    (hnt : ∀ ρ ∈ lookupPs Φ tb ks, ¬ Late.MayBePresent w ρ)
    {M : Memo} {rs : List Place} {o : Outcome} (h : Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o)
    (hV : Valid w M rs) :
    rs = lookupPs Φ tb ks ∧ ∃ o', WitOut w R .pass ⟨Φ, .lookup tb ks⟩ o' ∧ WCov o o' ∧
      ∀ ρ ∈ rs, WitRead w R .pass ⟨Φ, .lookup tb ks⟩ ρ := by
  obtain ⟨rfl, ⟨os, hg, ho⟩, -⟩ := (lookup_astep_iff M rs o).mp h
  obtain ⟨M', hC, hW⟩ := witness_memo w.ctx R .pass (by simp) hV hA
  obtain ⟨os', hg', hc⟩ := gets_cov hC hg (fun ρ hρ => hρ)
  obtain ⟨o', ho', hco⟩ := strict_cov_np hc (wit_notPresent hg' hW hA hnt) ho
  have hs' : Step w.ctx M' ⟨Φ, .lookup tb ks⟩ (lookupPs Φ tb ks) o' := Step.lookup hg' ho'
  exact ⟨rfl, o', ⟨lookup_notElement, M', _, hW, hA, hs'⟩, hco,
    fun ρ hρ => ⟨lookup_notElement, M', _, o', hW, hA, hs', hρ⟩⟩

/-- **`lookup` over places that may have no `present` source**: a rep exact for the closure of `T`
joined with what the search in the mode `Pass` gathers is exact for the closure of `T` joined with
the outcomes of the abstract step. -/
theorem lookup_wit_exact (hcut : ¬ w.CutAt Φ tb)
    (hA : ∀ ρ ∈ lookupPs Φ tb ks, Late.ARec.Rep w ρ (R ρ))
    (hnt : ∀ ρ ∈ lookupPs Φ tb ks, ¬ Late.MayBePresent w ρ) {T : Outcome → Prop} {a : ARep}
    (ha : Exact (Clo (Union T (WitOut w R .pass ⟨Φ, .lookup tb ks⟩))) a) :
    Exact (Clo (Union T (StepOut w ⟨Φ, .lookup tb ks⟩))) a := by
  refine exact_transfer ha ?_ ?_
  · rintro o (hT | ⟨-, M', rs, hW, -, hs⟩)
    · exact ⟨o, Or.inl hT, WCov.same⟩
    · obtain ⟨-, M, o', h1, h2, hc⟩ := lookup_wit_real hcut hA hnt hW hs
      exact ⟨o', Or.inr ⟨M, _, h1, h2⟩, hc⟩
  · rintro o (hT | ⟨M, rs, h1, hV⟩)
    · exact ⟨o, Or.inl hT, WCov.same⟩
    · obtain ⟨-, o', h, hc, -⟩ := lookup_real_wit (R := R) hA hnt h1 hV
      exact ⟨o', Or.inr h, hc⟩

/-- **The reads of the search of `lookup`** over places that may have no `present` source are those
of the abstract step. -/
theorem lookup_wit_reads (hcut : ¬ w.CutAt Φ tb)
    (hA : ∀ ρ ∈ lookupPs Φ tb ks, Late.ARec.Rep w ρ (R ρ))
    (hnt : ∀ ρ ∈ lookupPs Φ tb ks, ¬ Late.MayBePresent w ρ) (ρ : Place) :
    WitRead w R .pass ⟨Φ, .lookup tb ks⟩ ρ ↔
      ∃ M rs o, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
  constructor
  · rintro ⟨-, M', rs, o, hW, -, hs, hρ⟩
    obtain ⟨-, M, o', h1, h2, -⟩ := lookup_wit_real hcut hA hnt hW hs
    exact ⟨M, rs, o', h1, h2, hρ⟩
  · rintro ⟨M, rs, o, h1, hV, hρ⟩
    exact (lookup_real_wit (R := R) hA hnt h1 hV).2.choose_spec.2.2 ρ hρ

/-! ## The `Top` cases -/

/-- A run of `lookup` reads the table and the keys, each of which then may have an outcome. -/
theorem lookup_run_outs {M : Memo} {rs : List Place} {o : Outcome}
    (h : Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o) (hV : Valid w M rs) :
    rs = lookupPs Φ tb ks ∧ ∀ ρ ∈ lookupPs Φ tb ks, ∃ x, Late.MayOut w ρ x := by
  obtain ⟨rfl, ⟨os, hg, -⟩, -⟩ := (lookup_astep_iff M rs o).mp h
  refine ⟨rfl, fun ρ hρ => ?_⟩
  obtain ⟨x, hx⟩ := gets_mem_left hg hρ
  exact ⟨x, hV ρ hρ x hx⟩

/-- **A place read with no outcome**: the abstract step of `lookup` has no run. -/
theorem lookup_none (he : ∃ ρ ∈ lookupPs Φ tb ks, ∀ x, ¬ Late.MayOut w ρ x) :
    ∀ M rs o, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o → ¬ Valid w M rs := by
  intro M rs o h hV
  obtain ⟨ρ, hρ, hn⟩ := he
  obtain ⟨-, hall⟩ := lookup_run_outs h hV
  obtain ⟨x, hx⟩ := hall ρ hρ
  exact hn x hx

/-- A place read may have a `present` source and every place read an outcome: a run passes the
source on. -/
theorem lookup_present_run (hall : ∀ ρ ∈ lookupPs Φ tb ks, ∃ x, Late.MayOut w ρ x)
    (hm : ∃ ρ ∈ lookupPs Φ tb ks, Late.MayBePresent w ρ) :
    ∃ M o, Late.AStep w M ⟨Φ, .lookup tb ks⟩ (lookupPs Φ tb ks) o ∧ Valid w M (lookupPs Φ tb ks) ∧
      o.HasPresent := by
  obtain ⟨ρ₀, hρ₀, p, hp, hpp⟩ := hm
  let ch : Place → Outcome := fun r =>
    if r = ρ₀ then p else if h : ∃ x, Late.MayOut w r x then h.choose else p
  have hch : ∀ r ∈ lookupPs Φ tb ks, Late.MayOut w r (ch r) := by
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
  have hopp : o.HasPresent := hop.mpr ⟨p, List.mem_map.mpr ⟨ρ₀, hρ₀, by simp [ch]⟩, hpp⟩
  exact ⟨fun r => some (ch r), o, lookup_astep_of_step (gets_fun ch _) hs fun _ v hv =>
    absurd hv (present_noValue hopp v), valid_fun hch, hopp⟩

/-- **The reads of `lookup`** when every place read may have an outcome and one may have a
`present` source: the table and the keys. -/
theorem lookup_reads_all (hall : ∀ ρ ∈ lookupPs Φ tb ks, ∃ x, Late.MayOut w ρ x)
    (hm : ∃ ρ ∈ lookupPs Φ tb ks, Late.MayBePresent w ρ) (ρ : Place) :
    (∃ M rs o, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      ρ ∈ lookupPs Φ tb ks := by
  constructor
  · rintro ⟨M, rs, o, h, hV, hρ⟩
    obtain ⟨rfl, -⟩ := lookup_run_outs h hV
    exact hρ
  · intro hρ
    obtain ⟨M, o, h, hV, -⟩ := lookup_present_run hall hm
    exact ⟨M, _, o, h, hV, hρ⟩

/-- **The reads of `lookup`** when a place read has no outcome: none. -/
theorem lookup_reads_none (he : ∃ ρ ∈ lookupPs Φ tb ks, ∀ x, ¬ Late.MayOut w ρ x) (ρ : Place) :
    ¬ ∃ M rs o, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs := by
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
theorem lookup_present_exact (hall : ∀ ρ ∈ lookupPs Φ tb ks, ∃ x, Late.MayOut w ρ x)
    (hm : ∃ ρ ∈ lookupPs Φ tb ks, Late.MayBePresent w ρ) :
    Exact (Clo (fun o => StepOut w ⟨Φ, .lookup tb ks⟩ o ∧ o.HasPresent)) topR := by
  obtain ⟨M, o, h, hV, hp⟩ := lookup_present_run hall hm
  exact exact_congr (fun o' => (clo_present_rv (fun _ h => h.2) ⟨o, ⟨M, _, h, hV⟩, hp⟩ o').symm)
    topR_exact

/-- **`lookup` with a place read with no outcome**: the empty rep is exact for the closure of every
set of its outcomes. -/
theorem lookup_none_exact (he : ∃ ρ ∈ lookupPs Φ tb ks, ∀ x, ¬ Late.MayOut w ρ x)
    (P : Outcome → Prop) :
    Exact (Clo (fun o => StepOut w ⟨Φ, .lookup tb ks⟩ o ∧ P o)) ARep.empty :=
  exact_congr (clo_congr fun o => ⟨False.elim, fun ⟨⟨M, rs, h, hV⟩, _⟩ => lookup_none he M rs o h hV⟩)
    exact_empty

/-! ## The distinct key places -/

theorem f2_idx {P : List Place} {es : List Expr} {idx : List Nat}
    (hF : List.Forall₂ (fun (e : Expr) (g : Nat) => P[g]? = some (⟨Φ, e⟩ : Place)) es idx) :
    (∀ g ∈ idx, ∃ e ∈ es, P[g]? = some (⟨Φ, e⟩ : Place)) ∧
      ∀ e ∈ es, ∃ g : Nat, P[g]? = some (⟨Φ, e⟩ : Place) := by
  induction hF with
  | nil => exact ⟨fun g h => (by cases h), fun e h => (by cases h)⟩
  | cons h _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun g hg => ?_, fun e he => ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨e', he', hm⟩ := ih1 g hg
        exact ⟨e', List.mem_cons_of_mem _ he', hm⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, h⟩
      · exact ih2 e he

/-- The distinct key places of the Rust are the key places. -/
theorem lookupKeys_mem (Φ : Ir.Frame) (ks : List Expr) (e : Expr) :
    e ∈ (lookupKeys ks).1 ↔ e ∈ ks := by
  obtain ⟨-, hF, hcov⟩ := lookupKeys_spec Φ ks
  obtain ⟨h1, h2⟩ := f2_idx hF
  constructor
  · intro he
    obtain ⟨g, hg, hge⟩ := List.getElem_of_mem he
    obtain ⟨e', he', hm⟩ := h1 g (hcov g (by simpa using hg))
    simp only [List.getElem?_map, List.getElem?_eq_getElem hg, hge, Option.map_some,
      Option.some.injEq, Place.mk.injEq, true_and] at hm
    rw [hm]
    exact he'
  · intro he
    obtain ⟨g, hm⟩ := h2 e he
    have hmem := List.mem_of_getElem? hm
    obtain ⟨e', he', hee⟩ := List.mem_map.mp hmem
    simp only [Place.mk.injEq, true_and] at hee
    exact hee ▸ he'

/-- The places of the distinct keys with the table are the places that `lookup` reads. -/
theorem lookup_reads_mem (ρ : Place) :
    ρ = ⟨Φ, tb⟩ ∨ ρ ∈ (lookupKeys ks).1.map (fun e => (⟨Φ, e⟩ : Place)) ↔
      ρ ∈ lookupPs Φ tb ks := by
  simp only [lookupPs, List.mem_cons, List.mem_map]
  constructor
  · rintro (h | ⟨e, he, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, (lookupKeys_mem Φ ks e).mp he, rfl⟩
  · rintro (h | ⟨e, he, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, (lookupKeys_mem Φ ks e).mpr he, rfl⟩

end Lookup

/-! ## The places that `lookup` needs -/

theorem gets_getElem? {M : Memo} : ∀ {ps : List Place} {os : List Outcome}, Gets M ps os →
    ∀ {k : Nat} {p : Place}, ps[k]? = some p → os[k]? = M p
  | _, _, .nil, k, p, h => by simp at h
  | _, _, .cons hM _, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [hM]
  | _, _, .cons _ hr, k + 1, p, h => by
    simpa using gets_getElem? hr (by simpa using h)

open Classical in
/-- **A `lookup` reads `σ` after places given** with outcomes, when `σ` is in the reads of the step
at `k`, not before, and every place before it is given and has an outcome. -/
theorem lookup_errRead {gv : List Place} {Φ : Ir.Frame} {tb : Expr} {ks : List Expr} {σ : Place}
    {k : Nat} (hk : (lookupPs Φ tb ks)[k]? = some σ) (hnot : σ ∉ (lookupPs Φ tb ks).take k)
    (hpre : ∀ r ∈ (lookupPs Φ tb ks).take k, r ∈ gv ∧ ∃ x, Late.MayOut w r x) :
    AStepErrRead w gv ⟨Φ, .lookup tb ks⟩ σ := by
  set ps := lookupPs Φ tb ks with hps
  let M : Memo := fun p => if h : p ∈ ps.take k then some (hpre p h).2.choose else some presentOut
  obtain ⟨os, hos⟩ := gets_exists (M := M) (ps := ps) (fun p _ => by
    by_cases h : p ∈ ps.take k
    · exact ⟨_, dite_eq_left h⟩
    · exact ⟨_, dite_eq_right h⟩)
  have hσ : os[k]? = some presentOut := by
    rw [gets_getElem? hos hk]
    exact dite_eq_right hnot
  have hall : ¬ os.all Outcome.IsVal = true := by
    intro hall
    have := List.all_eq_true.mp hall _ (List.mem_of_getElem? hσ)
    simp [presentOut, Outcome.IsVal] at this
  obtain ⟨o, ho, -, -⟩ := combined_some hall
  refine ⟨M, ps, o, k, Step.lookup hos ?_, hk, ⟨fun _ _ _ => Or.inr ⟨_, _, rfl⟩, fun _ _ h => by cases h⟩, fun j hj r hr => ?_⟩
  · unfold strict
    rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
    exact ho
  · have hm : r ∈ ps.take k := List.mem_iff_getElem?.mpr ⟨j, by
      rw [List.getElem?_take]; simp [hj, hr]⟩
    refine ⟨(hpre r hm).1, fun o' hM => ?_⟩
    have : M r = some (hpre r hm).2.choose := dite_eq_left hm
    rw [this] at hM
    cases hM
    exact (hpre r hm).2.choose_spec

/-- The distinct keys after more keys extend those before. -/
theorem lookupStep_fold_prefix (rest : List Expr) :
    ∀ acc : List Expr × List Nat, ∃ X, (rest.foldl lookupStep acc).1 = acc.1 ++ X := by
  induction rest with
  | nil => exact fun acc => ⟨[], by simp⟩
  | cons e rest ih =>
    intro acc
    obtain ⟨X, hX⟩ := ih (lookupStep acc e)
    simp only [List.foldl_cons, hX]
    unfold lookupStep
    split
    · exact ⟨X, rfl⟩
    · exact ⟨[e] ++ X, by simp⟩

/-- The distinct keys of a prefix of the keys are a prefix of the distinct keys. -/
theorem lookupKeys_append (pre rest : List Expr) :
    ∃ X, (lookupKeys (pre ++ rest)).1 = (lookupKeys pre).1 ++ X := by
  unfold lookupKeys
  rw [List.foldl_append]
  exact lookupStep_fold_prefix rest _

/-- A key not among the keys before it is the next distinct key. -/
theorem lookupKeys_split (Φ : Ir.Frame) (pre rest : List Expr) {e : Expr} (he : e ∉ pre) :
    ∃ X, (lookupKeys (pre ++ e :: rest)).1 = (lookupKeys pre).1 ++ e :: X := by
  have hn : firstIdx e (lookupKeys pre).1 = none := by
    cases h : firstIdx e (lookupKeys pre).1 with
    | none => rfl
    | some d =>
      exact absurd ((lookupKeys_mem Φ pre e).mp (List.mem_of_getElem? (firstIdx_some h))) he
  unfold lookupKeys at hn ⊢
  rw [List.foldl_append, List.foldl_cons]
  generalize pre.foldl lookupStep ([], []) = acc at hn ⊢
  obtain ⟨X, hX⟩ := lookupStep_fold_prefix rest (lookupStep acc e)
  refine ⟨X, ?_⟩
  rw [hX]
  unfold lookupStep
  rw [hn]
  simp

/-- **The keys read before the first occurrence of the distinct key `d`** are earlier distinct
keys. -/
theorem lookupKeys_before (Φ : Ir.Frame) {ks : List Expr} {d : Nat} {e : Expr}
    (hd : (lookupKeys ks).1[d]? = some e) {pre rest : List Expr} (hks : ks = pre ++ rest)
    (he : e ∉ pre) : ∀ e' ∈ pre, e' ∈ (lookupKeys ks).1.take d := by
  intro e' he'
  obtain ⟨X, hX⟩ := lookupKeys_append pre rest
  rw [← hks] at hX
  have hin : e' ∈ (lookupKeys pre).1 := (lookupKeys_mem Φ pre e').mpr he'
  have hle : (lookupKeys pre).1.length ≤ d := by
    by_contra hlt
    push Not at hlt
    rw [hX, List.getElem?_append_left hlt] at hd
    exact he ((lookupKeys_mem Φ pre e).mp (List.mem_of_getElem? hd))
  rw [hX, List.take_append, List.take_of_length_le hle]
  exact List.mem_append_left _ hin

/-- The first occurrence of a member. -/
theorem split_first {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ l →
    ∃ pre rest, l = pre ++ a :: rest ∧ a ∉ pre
  | [], h => by cases h
  | b :: l, h => by
    by_cases hb : b = a
    · exact ⟨[], l, by rw [hb]; rfl, by simp⟩
    · have h' : a ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hb
        · exact h
      obtain ⟨pre, rest, rfl, hn⟩ := split_first h'
      refine ⟨b :: pre, rest, rfl, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hb h.symm, hn⟩

open Classical in
/-- **The error of `reps_in_order` in `lookup`**: the distinct key place `σ` at `d` is not given,
the table and the distinct key places before it are given and have outcomes; a step of `lookup`
reads it after them. -/
theorem lookup_keyErr_read {gv : List Place} {Φ : Ir.Frame} {tb : Expr} {ks : List Expr} {d : Nat}
    {e : Expr} (hd : (lookupKeys ks).1[d]? = some e) (hσ : (⟨Φ, e⟩ : Place) ∉ gv)
    (htb : (⟨Φ, tb⟩ : Place) ∈ gv) (htbo : ∃ x, Late.MayOut w ⟨Φ, tb⟩ x)
    (hpre : ∀ σ' ∈ ((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place)).take d,
      σ' ∈ gv ∧ ∃ x, Late.MayOut w σ' x) :
    AStepErrRead w gv ⟨Φ, .lookup tb ks⟩ ⟨Φ, e⟩ := by
  have hek : e ∈ ks := (lookupKeys_mem Φ ks e).mp (List.mem_of_getElem? hd)
  obtain ⟨pk, rest, hks, hepk⟩ := split_first hek
  have hbefore := lookupKeys_before Φ hd hks hepk
  have hps : lookupPs Φ tb ks = (⟨Φ, tb⟩ : Place) :: (pk.map fun e => (⟨Φ, e⟩ : Place)) ++
      (⟨Φ, e⟩ : Place) :: rest.map fun e => (⟨Φ, e⟩ : Place) := by
    simp [lookupPs, hks]
  have hlen : ((⟨Φ, tb⟩ : Place) :: (pk.map fun e => (⟨Φ, e⟩ : Place))).length = pk.length + 1 := by
    simp
  have htake : (lookupPs Φ tb ks).take (pk.length + 1) =
      (⟨Φ, tb⟩ : Place) :: (pk.map fun e => (⟨Φ, e⟩ : Place)) := by
    rw [hps, ← hlen, List.take_left]
  refine lookup_errRead (k := pk.length + 1) ?_ ?_ ?_
  · rw [hps, ← hlen, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  · rw [htake]
    simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
    refine ⟨fun h => hσ (h ▸ htb), fun e' he' h => ?_⟩
    simp only [Place.mk.injEq, true_and] at h
    exact hepk (h ▸ he')
  · rw [htake]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨htb, htbo⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hr
      refine hpre _ ?_
      rw [← List.map_take]
      exact List.mem_map_of_mem (hbefore e' he')

section None

variable {Φ : Ir.Frame} {tb : Expr} {ks : List Expr} {R : Place → ARec}

/-- **With a place read with no outcome, a branch of witnesses of `lookup`** has no step. -/
theorem lookup_wit_none (he : ∃ ρ ∈ lookupPs Φ tb ks, ∀ x, ¬ Late.MayOut w ρ x) {m : Mode}
    {M' : Memo} {rs : List Place} {o' : Outcome} (hW : WitMemo w.ctx R m rs M')
    (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) (hs : Step w.ctx M' ⟨Φ, .lookup tb ks⟩ rs o') : False := by
  obtain ⟨rfl, os', hg', -⟩ := (lookup_step_iff M' rs o').mp hs
  obtain ⟨ρ, hρ, hn⟩ := he
  obtain ⟨x', hx'⟩ := gets_mem_left hg' hρ
  obtain ⟨x, hx, -⟩ := witness_real (hA ρ hρ) w.ctx m (hW ρ hρ x' hx')
  exact hn x hx

end None

end Lemma.Link.QueryLists
