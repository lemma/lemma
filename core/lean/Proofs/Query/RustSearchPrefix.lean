module

public import Proofs.Query.RustSearchLeavesF
public import Proofs.QueryAbsStepSup

/-! Part C7a of goal 5 (run 6, item 2): the premise `hA` of `searched_exact`, the records exact at
every place that a valid step reads, from an `Ok` of `search` (no leaf misses a place).

The prefix form of witness sufficiency (`PartSufficient`): a valid step whose reads have exact
records at the places of `ps` has a step reading the same places over a memo that holds witnesses at
those places of `ps` and the outcomes of the valid memo elsewhere (`hybrid_memo`). It holds in the
widening world (`partSufficient_widening`, with `instanceAt_covH` .. `readsItems_covH`, the copies
of `instanceAt_cov` .. `readsItems_cov` of `QueryAbsStepSup.lean` for that memo: the record is asked
only where the memo was changed) and in the accepting world (`partSufficient_accepting`).

Then `searched_reads_ps`: the walk of `leaf_done_completeF` follows that step down the tree; a
place it reads that is not in `ps` would be a miss leaf; so the done leaf it reaches reads only
places of `ps` (`leaf_done_soundF`). `searched_hA` is the premise `hA` of `searched_exact`. -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide QueryTwo QuerySimGiven

/-- `M'` is `M`, or keeps at `ρ` an outcome of `M` that is a witness of an exact record. -/
def HKeep (w : World) (c : Ctx) (R : Place → ARec) (M M' : Memo) (rs : List Place) : Prop :=
  ∀ ρ ∈ rs, M' ρ = M ρ ∨
    (ARec.Rep w ρ (R ρ) ∧ ∀ x, M ρ = some x → x ∈ witnesses c ρ (R ρ).rep .pass → M' ρ = some x)

/-! ## The reads of a supplied value over a memo changed at some places -/

section SuppliedH

variable {c : Ctx} {A : Annotations} {L : Limits} {Ch : Place → Prop} {R : Place → ARec}
  {M M' : Memo} {rs₀ : List Place}

theorem instanceAt_covH (hS : Setup c A L)
    (hV : Valid (c.wideningCh A L Ch) M rs₀) (hC : MCov .pass M M' rs₀)
    (hK : HKeep (c.wideningCh A L Ch) c R M M' rs₀) {p : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M p i rs) : (∀ ρ ∈ rs, ρ ∈ rs₀) → c.PathMade p → InstanceAt c M' p i rs := by
  induction h with
  | root hq => exact fun _ _ => InstanceAt.root hq
  | app hi he hM hp hq ih =>
    intro hs hm
    obtain ⟨x', hx', hc, -⟩ := hC _ (hs _ (by simp)) _ hM
    rw [wcov_inst hc] at hx'
    exact InstanceAt.app (ih (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))
      (pathMade_prefix hm hq)) he hx' hp hq
  | @row q p i r l k D m ts t rs rt hi hD hmm hM ht hF hp hq ih =>
    intro hs hm
    have hsi : ∀ ρ ∈ rs, ρ ∈ rs₀ := fun ρ hρ => hs ρ (by simp [hρ])
    have hρ : (⟨i.frame l, m.expr⟩ : Place) ∈ rs₀ := hs _ (by simp)
    have hM' : M' ⟨i.frame l, m.expr⟩ = some (.val (.list ts)) := by
      rcases hK _ hρ with he | ⟨hrep, hK'⟩
      · rw [he]; exact hM
      have hmade : c.PathMade (p ++ [.label l, .position (k + 1)]) := by
        rw [← hq]
        exact hm
      have hpin := row_pinned hS hi hmade (fun r hr x hx => hV r (hsi r hr) x hx) hD hmm
        (hV _ hρ _ hM)
      have hL := (hrep.lists _ ⟨ts, rfl⟩).mp (hV _ hρ _ hM)
      have hmem : Outcome.val (.list ts) ∈
          witnesses c ⟨i.frame l, m.expr⟩ (R ⟨i.frame l, m.expr⟩).rep .pass := by
        rcases hr : (R ⟨i.frame l, m.expr⟩).rep with q' | r' | ⟨f, q'⟩
        · obtain ⟨o, ho, hop⟩ := hrep.top.mp ⟨q', hr⟩
          rw [hpin o ho] at hop
          exact absurd hop (val_notPresent _)
        · rw [hr] at hL
          exact hL.elim
        · rw [hr] at hL
          exact parts_mem (a := .plain f q') (list_mem hL)
      exact hK' _ hM hmem
    obtain ⟨o', hF', hc⟩ := forces_cov hC hF (fun ρ h => hs ρ (by simp [h]))
    rw [wcov_inst hc] at hF'
    exact InstanceAt.row (ih hsi (pathMade_prefix hm hq)) hD hmm hM' ht hF' hp hq

theorem pathRead_covH (hS : Setup c A L)
    (hV : Valid (c.wideningCh A L Ch) M rs₀) (hC : MCov .pass M M' rs₀)
    (hK : HKeep (c.wideningCh A L Ch) c R M M' rs₀) {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) (hs : ∀ ρ ∈ rs, ρ ∈ rs₀) : PathRead c M' q o rs := by
  cases h with
  | inst hi hm => exact PathRead.inst (instanceAt_covH hS hV hC hK hi hs hm) hm
  | missing hi hm hD hmm hg hb hr hq hM =>
    rename_i p i rest l j D m rs
    have hρ : (⟨i.frame l, m.expr⟩ : Place) ∈ rs₀ := hs _ (by simp)
    have hM' : M' ⟨i.frame l, m.expr⟩ = some (c.raise (i.frame l) .present) := by
      rcases hK _ hρ with he | ⟨hrep, hK'⟩
      · rw [he]; exact hM
      obtain ⟨p', hp'⟩ := hrep.top.mpr
        ⟨_, hV _ hρ _ hM, presentWitness_hasPresent c ⟨i.frame l, m.expr⟩⟩
      have hmem : c.raise (i.frame l) .present ∈
          witnesses c ⟨i.frame l, m.expr⟩ (R ⟨i.frame l, m.expr⟩).rep .pass := by
        rw [hp']
        exact present_mem (by simp)
      exact hK' _ hM hmem
    exact PathRead.missing
      (instanceAt_covH hS hV hC hK hi (fun ρ h => hs ρ (List.mem_append_left _ h)) hm)
      hm hD hmm hg hb hr hq hM'

theorem pathsReadW_covH (hS : Setup c A L)
    (hV : Valid (c.wideningCh A L Ch) M rs₀) (hC : MCov .pass M M' rs₀)
    (hK : HKeep (c.wideningCh A L Ch) c R M M' rs₀) {wv : Outcome} {qs : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsReadW c M wv qs os rs) :
    (∀ ρ ∈ rs, ρ ∈ rs₀) → PathsReadW c M' wv qs os rs := by
  induction h with
  | nil => exact fun _ => PathsReadW.nil
  | read hok h _ ih =>
    intro hs
    exact PathsReadW.read hok
      (pathRead_covH hS hV hC hK h (fun ρ hρ => hs ρ (List.mem_append_left _ hρ)))
      (ih (fun ρ hρ => hs ρ (List.mem_append_right _ hρ)))
  | wrong hw _ ih => exact fun hs => PathsReadW.wrong hw (ih hs)

mutual

theorem readsSup_covH (hS : Setup c A L)
    (hV : Valid (c.wideningCh A L Ch) M rs₀) (hC : MCov .pass M M' rs₀)
    (hK : HKeep (c.wideningCh A L Ch) c R M M' rs₀) {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome} (hi : Φ.instance = i)
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hs : ∀ ρ ∈ rs, ρ ∈ rs₀) :
    ∃ o', ReadsSup c M' Φ i l Tm T rv rs o' ∧ WCov o o' := by
  have H : TS.Hyp (c.wideningCh A L Ch) A L := ⟨hS, rfl⟩
  match h with
  | .wrong hw => exact ⟨_, ReadsSup.wrong hw, WCov.same⟩
  | .bool => exact ⟨_, ReadsSup.bool, WCov.same⟩
  | .num hq => exact ⟨_, ReadsSup.num hq, WCov.same⟩
  | .text ht => exact ⟨_, ReadsSup.text ht, WCov.same⟩
  | .amount hsh hj hg ho =>
    have hj' := pathsReadW_covH hS hV hC hK hj (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))
    obtain ⟨osS', hg', hc⟩ := gets_cov hC hg (fun ρ hρ => hs ρ (List.mem_append_right _ hρ))
    obtain ⟨o', ho', hco⟩ := strict_cov_of
      (List.rel_append (List.forall₂_same.mpr (fun _ _ => WCov.same)) hc)
      (fun v hv => Or.inl (TS.GivenP.readsSup_elem_rigid H (ReadsSup.amount hsh hj hg ho) hi v hv)) ho
    exact ⟨o', ReadsSup.amount hsh hj' hg' ho', hco⟩
  | .ratio hsh ho => exact ⟨_, ReadsSup.ratio hsh ho, WCov.same⟩
  | .range hsh ha hb ho =>
    obtain ⟨oa', ha', hca⟩ :=
      readsSup_covH hS hV hC hK hi ha (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))
    obtain ⟨ob', hb', hcb⟩ :=
      readsSup_covH hS hV hC hK hi hb (fun ρ hρ => hs ρ (List.mem_append_right _ hρ))
    obtain ⟨o', ho', hco⟩ := strict_cov_of (.cons hca (.cons hcb .nil))
      (fun v hv => Or.inl (TS.GivenP.readsSup_elem_rigid H (ReadsSup.range hsh ha hb ho) hi v hv)) ho
    exact ⟨o', ReadsSup.range hsh ha' hb' ho', hco⟩
  | .list hsh hI ho =>
    obtain ⟨os', hI', hc⟩ := readsItems_covH hS hV hC hK hi hI hs
    obtain ⟨o', ho', hco⟩ := strict_cov hc
      (fun vs v hv => by
        cases hv
        exact Or.inr ⟨_, rfl⟩) ho
    exact ⟨o', ReadsSup.list hsh hI' ho', hco⟩
  | .rowsInst hS' => exact ⟨_, ReadsSup.rowsInst hS', WCov.same⟩
  | .rowsRow => exact ⟨_, ReadsSup.rowsRow, WCov.same⟩
termination_by structural h

theorem readsItems_covH (hS : Setup c A L)
    (hV : Valid (c.wideningCh A L Ch) M rs₀) (hC : MCov .pass M M' rs₀)
    (hK : HKeep (c.wideningCh A L Ch) c R M M' rs₀) {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (hi : Φ.instance = i) (h : ReadsItems c M Φ i l Tm e xs rs os) (hs : ∀ ρ ∈ rs, ρ ∈ rs₀) :
    ∃ os', ReadsItems c M' Φ i l Tm e xs rs os' ∧ List.Forall₂ WCov os os' := by
  match h with
  | .nil => exact ⟨[], ReadsItems.nil, List.Forall₂.nil⟩
  | .cons hx hr =>
    obtain ⟨o', hx', hc⟩ :=
      readsSup_covH hS hV hC hK hi hx (fun ρ hρ => hs ρ (List.mem_append_left _ hρ))
    obtain ⟨os', hr', hcs⟩ :=
      readsItems_covH hS hV hC hK hi hr (fun ρ hρ => hs ρ (List.mem_append_right _ hρ))
    exact ⟨o' :: os', ReadsItems.cons hx' hr', List.Forall₂.cons hc hcs⟩
termination_by structural h

end

end SuppliedH

/-! ## The memo of witnesses at the places of `ps` -/

/-- **Witnesses at the places of `ps`, the valid memo elsewhere**: it covers the valid memo, holds
witnesses at the places of `ps` read, and keeps an outcome that is itself a witness. -/
theorem hybrid_memo {w : World} (c : Ctx) (R : Place → ARec) (m : Mode) (hm : m ≠ .values)
    (ps : List Place) {M : Memo} {rs : List Place} (hV : Valid w M rs)
    (hA : ∀ ρ ∈ rs, ρ ∈ ps → ARec.Rep w ρ (R ρ)) :
    ∃ M', MCov m M M' rs ∧
      (∀ ρ ∈ rs, ρ ∈ ps → ∀ x, M' ρ = some x → x ∈ witnesses c ρ (R ρ).rep m) ∧
      ∀ ρ ∈ rs, M' ρ = M ρ ∨
        (ρ ∈ ps ∧ ∀ x, M ρ = some x → x ∈ witnesses c ρ (R ρ).rep m → M' ρ = some x) := by
  have hmem : ∀ {ρ}, ρ ∈ rs → ρ ∈ ps → ρ ∈ rs.filter (· ∈ ps) := fun h1 h2 =>
    List.mem_filter.mpr ⟨h1, by simpa using h2⟩
  have hV' : Valid w M (rs.filter (· ∈ ps)) := fun ρ hρ =>
    hV ρ (List.mem_filter.mp hρ).1
  have hA' : ∀ ρ ∈ rs.filter (· ∈ ps), ARec.Rep w ρ (R ρ) := fun ρ hρ =>
    hA ρ (List.mem_filter.mp hρ).1 (by simpa using (List.mem_filter.mp hρ).2)
  obtain ⟨Mw, hC, hW, hK⟩ := witness_memo_keep c R m hm hV' hA'
  refine ⟨fun ρ => if ρ ∈ ps then Mw ρ else M ρ, ?_, ?_, ?_⟩
  · intro ρ hρ x hx
    by_cases hp : ρ ∈ ps
    · simp only [hp, ↓reduceIte]
      exact hC ρ (hmem hρ hp) x hx
    · simp only [hp, ↓reduceIte]
      exact ⟨x, hx, WCov.same, fun _ _ _ => rfl⟩
  · intro ρ hρ hp x hx
    simp only [hp, ↓reduceIte] at hx
    exact hW ρ (hmem hρ hp) x hx
  · intro ρ hρ
    by_cases hp : ρ ∈ ps
    · refine Or.inr ⟨hp, fun x hx hxw => ?_⟩
      simp only [hp, ↓reduceIte]
      exact hK ρ (hmem hρ hp) x hx hxw
    · left
      simp [hp]

/-- **The prefix form of witness sufficiency**: a valid step whose reads have exact records at the
places of `ps` has a step reading the same places over a memo with witnesses, in the mode of the
rule, at the places of `ps` it reads. -/
def PartSufficient (w : World) (R : Place → ARec) (ps : List Place) (π : Place) : Prop :=
  ∀ {M : Memo} {rs : List Place} {o : Outcome}, Step w.ctx M π rs o → Valid w M rs →
    (∀ ρ ∈ rs, ρ ∈ ps → ARec.Rep w ρ (R ρ)) →
    ∃ M' o', (∀ ρ ∈ rs, ρ ∈ ps → ∀ x, M' ρ = some x → x ∈ witnesses w.ctx ρ (R ρ).rep (modeOf π.expr)) ∧
      Step w.ctx M' π rs o'

theorem modeOf_ne_values (x : Expr) : modeOf x ≠ .values := by
  cases x <;> simp [modeOf]

/-- `PartSufficient` in the widening world. -/
theorem partSufficient_widening {c : Ctx} {A : Annotations} {L : Limits} {Ch : Place → Prop}
    (hS : Setup c A L) (R : Place → ARec) (ps : List Place) {π : Place} (hk : Searched π.expr) :
    PartSufficient (c.wideningCh A L Ch) R ps π := by
  intro M rs o h hV hA
  obtain ⟨M', hC, hW, hK⟩ := hybrid_memo c R _ (modeOf_ne_values π.expr) ps hV hA
  obtain ⟨o', hs, -⟩ := step_cov h hk (fun {Φ l fb Tm rv o} hπ _ hR => by
    rw [hπ] at hC hK
    refine readsSup_covH (R := R) hS hV hC (fun ρ hρ => ?_) rfl hR (fun ρ hρ => hρ)
    rcases hK ρ hρ with he | ⟨hp, hk'⟩
    · exact Or.inl he
    · exact Or.inr ⟨hA ρ hρ hp, hk'⟩) hC
  exact ⟨M', o', hW, hs⟩

/-- `PartSufficient` in a world whose request supplies nothing. -/
theorem partSufficient_accepting {w : World} (hnone : ∀ k, w.ctx.req k = none) (R : Place → ARec)
    (ps : List Place) {π : Place} (hk : Searched π.expr) : PartSufficient w R ps π := by
  intro M rs o h hV hA
  obtain ⟨M', hC, hW, -⟩ := hybrid_memo w.ctx R _ (modeOf_ne_values π.expr) ps hV hA
  obtain ⟨o', hs, -⟩ := step_cov h hk (fun _ hr _ => by
    rw [hnone] at hr
    cases hr) hC
  exact ⟨M', o', hW, hs⟩

end AbsStep

end Lemma.Ir

namespace Lemma.Link.QuerySearch

open Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Classical

/-- The mode of a rule is `cond` only for `and`, `or` and `choose`. -/
theorem searched_mode (π : Place) : modeOf π.expr = .cond →
    (∃ os, π.expr = .and os ∨ π.expr = .or os) ∨ ∃ d bs ty, π.expr = .choose d bs ty := by
  obtain ⟨Φ, e⟩ := π
  cases e <;> simp [modeOf]

/-- A searched rule is no size of a unit. -/
theorem searched_size {w : World} {π : Place} (hk : Searched π.expr) :
    ∀ mm u, π.expr = .sizeOf mm u → π.frame = π.frame.instance.sizeFrame ∧
      ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧
        D.size mm u = some e := by
  intro mm u he
  rw [he] at hk
  exact hk.elim

/-- **`SearchTotal` of a searched rule** in its mode. -/
theorem searchTotal_searched {A : Annotations} {LL : Limits} {w : World} (H : TS.Hyp w A LL)
    (hRF : TS.RowsFixed w) {R : Place → ARec} {ps : List Place} {π : Place}
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π)
    (hel : ¬ π.IsElement) (hk : Searched π.expr) :
    SearchTotal w.ctx π (SK w.ctx R ps (modeOf π.expr) π) [] :=
  searchTotal_witnesses H hRF hA hg hgπ hel (Or.inl (Or.inl hk)) (searched_mode π) (searched_size hk)

/-- **A valid step reads only places of `ps`** when no leaf of the search misses a place: the
witnesses of `PartSufficient` lead the walk to a done leaf that reads the same places. -/
theorem searched_reads_ps {A : Annotations} {LL : Limits} {w : World} (H : TS.Hyp w A LL)
    (hRF : TS.RowsFixed w) {R : Place → ARec} {ps : List Place} {π : Place}
    (hps : PartSufficient w R ps π) (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π) (hel : ¬ π.IsElement) (hk : Searched π.expr)
    (hnm : ∀ fs q, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      SK w.ctx R ps (modeOf π.expr) π fs ≠ .leaf (.miss q)) :
    ∀ M rs o, Step w.ctx M π rs o → Valid w M rs → ∀ ρ ∈ rs, ρ ∈ ps := by
  intro M rs o hs hV ρ hρ
  have hTot := searchTotal_searched (R := R) H hRF hA hg hgπ hel hk
  obtain ⟨M', o', hW, hs'⟩ := hps hs hV (fun ρ _ hp => hA ρ hp)
  obtain ⟨gs, hr, hk⟩ := leaf_done_completeF (F := []) hTot hnm
    (fun x v hv => by rw [ofEntries_nil] at hv; cases hv) (fun ρ hρ hp _ x hx => hW ρ hρ hp x hx)
    hs'
  obtain ⟨_, _, hW', -⟩ := leaf_done_soundF hr hk
  exact (hW' ρ hρ (ofEntries_nil ρ)).1

/-- **The premise `hA` of `searched_exact`**, from the `Ok` of `search` (no miss leaf). -/
theorem searched_hA {A : Annotations} {LL : Limits} {w : World} (H : TS.Hyp w A LL)
    (hRF : TS.RowsFixed w) {R : Place → ARec} {ps : List Place} {π : Place}
    (hps : PartSufficient w R ps π) (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π) (hel : ¬ π.IsElement) (hk : Searched π.expr)
    (hnm : ∀ fs q, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      SK w.ctx R ps (modeOf π.expr) π fs ≠ .leaf (.miss q)) :
    ∀ M rs o, Step w.ctx M π rs o → Valid w M rs → ∀ ρ ∈ rs, ARec.Rep w ρ (R ρ) :=
  fun M rs o hs hV ρ hρ => hA ρ (searched_reads_ps H hRF hps hA hg hgπ hel hk hnm M rs o hs hV ρ hρ)

end Lemma.Link.QuerySearch
