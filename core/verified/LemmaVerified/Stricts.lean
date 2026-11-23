import LemmaVerified.Steps

/-! Strict operators (`CORE.md` 7.4 and 10.2): what they are for the operands a walk has read. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

/-- The operands that a walk has read are entries of their places. -/
theorem WalkAt.entry {mode : Mode} {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt mode es ps w) {i : Nat} (hi : i < w.reads.val.length) :
    ∃ e ∈ es, ps[i]? = some e.place ∧ (analysesOf es w.reads.val)[i]? = some e.analysis := by
  have hle := h.le
  have hr := h.reads
  unfold Reads readPlaces at hr
  have hp := congrArg (fun l => l[i]?) hr
  simp only [List.getElem?_map] at hp
  rw [List.getElem?_eq_getElem hi] at hp
  have hz : i < ((ps.take w.reads.val.length).zip (demandUntil (EndsAt mode)
      (readingsOf es w.reads.val))).length := by
    rw [List.length_zip, demandUntil_length, readingsOf, List.length_map, List.length_take]; omega
  rw [List.getElem?_eq_getElem hz, List.getElem_zip] at hp
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨e, he, hep⟩ := Option.map_eq_some_iff.mp hp.1
  refine ⟨e, List.mem_of_getElem? he, ?_, ?_⟩
  · rw [hep, List.getElem_take, List.getElem?_eq_getElem (by omega)]
  · rw [analysesOf, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      analysisOf_eq he]

/-- The operands read are the entries of their places, in order. -/
theorem WalkAt.entries {mode : Mode} {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt mode es ps w) (hlen : w.reads.val.length = ps.length) :
    List.Forall₂ (fun pl (a : Analysis) => ∃ e ∈ es, e.place = pl ∧ e.analysis = a) ps
      (analysesOf es w.reads.val) := by
  rw [List.forall₂_iff_get]
  refine ⟨by rw [analysesOf, List.length_map, hlen], fun i h1 h2 => ?_⟩
  obtain ⟨e, he, hp, ha⟩ := h.entry (i := i) (by omega)
  rw [List.getElem?_eq_getElem h1] at hp
  rw [List.getElem?_eq_getElem h2] at ha
  exact ⟨e, he, (Option.some.inj hp).symm, (Option.some.inj ha).symm⟩

/-- The operands read have the kinds of their terms. -/
theorem WalkAt.kinds {plan : Plan} {request : Request} {pending : List Place} {t : tables.Table}
    {mode : Mode} {ps : List Place} {w : Walk} (hok : TableIs plan request pending t)
    (h : WalkAt mode t.entries.val ps w) {ks : List Rules.Kind}
    (hks : List.Forall₂ (fun pl k => HasKind plan.program pl.term k) ps ks)
    (hlen : w.reads.val.length = ps.length) :
    List.Forall₂ (fun (a : Analysis) k => OfKind a.outcome k)
      (analysesOf t.entries.val w.reads.val) ks := by
  have he := h.entries hlen
  rw [List.forall₂_iff_get] at hks he ⊢
  refine ⟨he.1.symm.trans hks.1, fun i h1 h2 => ?_⟩
  obtain ⟨e, hm, hp, ha⟩ := he.2 i (he.1 ▸ h1) h1
  rw [← ha]
  exact entry_kind hok hm (hp ▸ hks.2 i (he.1 ▸ h1) h2)

/-- A strict walk that has stopped has read a veto. -/
theorem WalkAt.stopped_veto {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt .Strict es ps w) (hs : w.stopped = true) :
    ∃ a ∈ analysesOf es w.reads.val, ∃ r, a.outcome = .Veto r := by
  obtain ⟨a, ha, hd⟩ := h.stopped.mp hs
  rw [← analysesOf_reading h.inRange] at ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  refine ⟨x, hx, ?_⟩
  cases ho : x.outcome with
  | Veto r => exact ⟨r, rfl⟩
  | Value v => exact absurd (by simp [reading, out, ho, Reading.hard]) hd.2

/-- A strict walk that has ended, and has read values only, has read every operand. -/
theorem WalkAt.complete {es : List Entry} {ps : List Place} {w : Walk}
    (h : WalkAt .Strict es ps w) (hend : w.reads.val.length = ps.length ∨ w.stopped = true)
    (hv : ∀ a ∈ analysesOf es w.reads.val, ∃ v, a.outcome = .Value v) :
    w.reads.val.length = ps.length := by
  rcases hend with hl | hs
  · exact hl
  · obtain ⟨a, ha, r, hr⟩ := h.stopped_veto hs
    obtain ⟨v, hv⟩ := hv a ha
    rw [hr] at hv
    simp at hv

/-- Operands that neither veto nor miss are values. -/
theorem raw_values {xs : List Analysis}
    (hh : ((xs.map reading).filterMap Reading.hard).head? = none)
    (hm : ¬ ∃ a ∈ xs.map reading, a.isMissing) : ∀ a ∈ xs, ∃ v, a.outcome = .Value v := by
  intro a ha
  have hmem : reading a ∈ xs.map reading := List.mem_map_of_mem ha
  cases ho : a.outcome with
  | Value v => exact ⟨v, rfl⟩
  | Veto r =>
    exfalso
    cases r with
    | Missing ks => exact hm ⟨_, hmem, keys ks, by simp [reading, out, why, ho]⟩
    | _ =>
      have hnil := List.filterMap_eq_nil_iff.mp (List.head?_eq_none_iff.mp hh) _ hmem
      simp [reading, out, why, ho, Reading.hard] at hnil

/-- The values of a strict operator whose operands are values, in order. -/
theorem Stricts.values {U : Universe} {xs : List Analysis} {s : analyses.Strict}
    (h : Stricts U xs s) (hv : ∀ a ∈ xs, ∃ v, a.outcome = .Value v) :
    List.Forall₂ (fun (a : Analysis) v => a.outcome = .Value v) xs s.values.val := by
  rw [h.raws]
  clear h
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨v, ha⟩ := hv a List.mem_cons_self
    rw [List.filterMap_cons_some (b := v) (by rw [raw, ha])]
    exact .cons ha (ih fun b hb => hv b (List.mem_cons_of_mem _ hb))

theorem Stricts.length {U : Universe} {xs : List Analysis} {s : analyses.Strict}
    (h : Stricts U xs s) (hv : ∀ a ∈ xs, ∃ v, a.outcome = .Value v) :
    s.values.val.length = xs.length := (h.values hv).length_eq.symm

/-- The values of a strict operator are those of the entries of its operands, in order. -/
theorem Stricts.entries {U : Universe} {es : List Entry} {ps : List Place} {w : Walk}
    {s : analyses.Strict} (h : Stricts U (analysesOf es w.reads.val) s)
    (hw : WalkAt .Strict es ps w) (hend : w.reads.val.length = ps.length ∨ w.stopped = true)
    (hv : ∀ a ∈ analysesOf es w.reads.val, ∃ v, a.outcome = .Value v) :
    List.Forall₂ (fun pl v => ∃ e ∈ es, e.place = pl ∧ e.analysis.outcome = .Value v) ps
      s.values.val := by
  have h1 := hw.entries (hw.complete hend hv)
  have h2 := h.values hv
  rw [List.forall₂_iff_get] at h1 h2 ⊢
  refine ⟨h1.1.trans h2.1, fun i hi hj => ?_⟩
  obtain ⟨e, he, hp, ha⟩ := h1.2 i hi (h1.1 ▸ hi)
  exact ⟨e, he, hp, ha ▸ h2.2 i (h1.1 ▸ hi) hj⟩

theorem strict_asked_spec {U : Universe} {xs : List Analysis} {s : analyses.Strict}
    (h : StrictState U (xs.map reading) s) : open Classical in
    evaluation.strict_asked s.definitive s.asked ⦃ A => Bounded U A.val ∧
      keys A = if ∃ a ∈ xs.map reading, a.Definitive then ∅
        else union ((xs.map reading).map Reading.askOrOpen) ⦄ := by
  classical
  unfold evaluation.strict_asked
  split_ifs with hd hd' hd'
  · simp only [spec_ok]
    exact ⟨by simpa using Bounded.nil U, keys_nil⟩
  · exact absurd (h.definitive.mp hd) hd'
  · exact absurd (h.definitive.mpr hd') hd
  · simp only [spec_ok]
    exact ⟨h.askedB, h.asked⟩

/-- A hard veto is not missing, and the missing keys are from the set. -/
theorem strict_veto {U : Universe} {xs : List Analysis} {s : analyses.Strict}
    (h : StrictState U (xs.map reading) s) (f : List Val → Out) :
    (∀ r, s.hard = some r → WfOutcome U (.Veto r) ∧ strictOut (xs.map reading) f = .veto (why r)) ∧
    (s.hard = none → s.missing = true → WfOutcome U (.Veto (.Missing s.keys)) ∧
      strictOut (xs.map reading) f = .veto (.missing (keys s.keys))) ∧
    (s.hard = none → s.missing = false →
      ((xs.map reading).filterMap Reading.hard).head? = none ∧
      (¬ ∃ a ∈ xs.map reading, a.isMissing) ∧
      strictOut (xs.map reading) f = f ((xs.map reading).filterMap Reading.value?)) := by
  classical
  have hh := h.hard
  refine ⟨fun r hr => ?_, fun hn hm => ?_, fun hn hm => ?_⟩
  · rw [hr] at hh
    simp only [Option.map_some] at hh
    refine ⟨?_, ?_⟩
    · intro ks hk
      injection hk with hk
      exact absurd (hr.trans (congrArg some hk)) (h.soft ks)
    · unfold strictOut; rw [← hh]
  · rw [hn] at hh
    simp only [Option.map_none] at hh
    refine ⟨?_, ?_⟩
    · intro ks hk
      injection hk with hk
      injection hk with hk
      exact hk ▸ h.keysB
    · unfold strictOut
      rw [← hh]
      simp only
      rw [ite_eq_left (h.missing.mp hm), h.keys]
  · rw [hn] at hh
    simp only [Option.map_none] at hh
    have hno : ¬ ∃ a ∈ xs.map reading, a.isMissing := by
      rw [← h.missing, hm]; simp
    refine ⟨hh.symm, hno, ?_⟩
    unfold strictOut
    rw [← hh]
    simp only
    rw [ite_eq_right hno]

/-- 10.2: the analysis of a strict operator, for what it gives of the values of its operands. -/
theorem strict_analysis_spec {U : Universe} {xs : List Analysis} {s : analyses.Strict}
    (strictly : evaluation.Strictly) (hxs : Stricts U xs s) {f : List Val → Out}
    {Q : Outcome → Prop} (hveto : ∀ r, Q (.Veto r))
    (hvalue : (∀ a ∈ xs, ∃ v, a.outcome = .Value v) →
      evaluation.strict_value strictly (alloc.vec.Vec.deref s.values)
        ⦃ o => WfOutcome U o ∧ Q o ∧ out o = f (s.values.val.map val) ⦄)
    (hread : readUntil Reading.Definitive (xs.map reading) = xs.map reading) :
    evaluation.strict_analysis s strictly
      ⦃ a => Wf U a ∧ Q a.outcome ∧ reading a = strict (xs.map reading) f ⦄ := by
  classical
  unfold evaluation.strict_analysis
  have h := hxs.state
  obtain ⟨hv1, hv2, hv3⟩ := strict_veto h f
  have hout : evaluation.strict_outcome s.hard s.missing s.keys strictly
      (alloc.vec.Vec.deref s.values) ⦃ o => WfOutcome U o ∧ Q o ∧
        out o = strictOut (xs.map reading) f ⦄ := by
    unfold evaluation.strict_outcome
    cases hs : s.hard with
    | some r =>
      obtain ⟨h1, h2⟩ := hv1 r hs
      simp only [spec_ok]
      exact ⟨h1, hveto r, by rw [h2]; rfl⟩
    | none =>
      simp only
      cases hmb : s.missing with
      | true =>
        obtain ⟨h1, h2⟩ := hv2 hs hmb
        simp only [ite_true, spec_ok]
        exact ⟨h1, hveto _, by rw [h2]; rfl⟩
      | false =>
        obtain ⟨hh, hm, h2⟩ := hv3 hs hmb
        simp only [Bool.false_eq_true, ite_false]
        rw [h2, ← h.values]
        exact hvalue (raw_values hh hm)
  step with hout as ⟨o, how, hoQ, hoe⟩
  have hasked := strict_asked_spec h
  step with hasked as ⟨A, hA, hAe⟩
  have hana := analysis_spec U o s.«open» A how h.openB hA
  step with hana as ⟨a, ha, haw, hao⟩
  refine ⟨haw, hao ▸ hoQ, ?_⟩
  rw [ha, hoe, h.openKeys, hAe, strict, hread]

theorem append_reads_spec (rs : alloc.vec.Vec Read) (more : Slice Read)
    (h : rs.val.length + more.val.length ≤ Usize.max) :
    evaluation.append_reads rs more ⦃ r => r.val = rs.val ++ more.val ⦄ := by
  unfold evaluation.append_reads evaluation.append_reads_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Read × Usize) => more.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ more.val.length ∧ q.1.val = rs.val ++ more.val.take q.2.val)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold evaluation.append_reads_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hi' : i.val < more.val.length := by scalar_tac
      have hlen : v.val.length = rs.val.length + i.val := by
        rw [hv, List.length_append, List.length_take]; omega
      unfold evaluation.append_read
      step as ⟨c, hce⟩
      have : v.length < Usize.max := by scalar_tac
      step as ⟨v', hv'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi'', List.take_succ_eq_append_getElem hi', hce, List.append_assoc]
    · have : i.val = more.val.length := by scalar_tac
      simpa [this] using hv
  · simp

end Lemma.Proofs
