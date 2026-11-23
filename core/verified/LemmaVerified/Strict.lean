import LemmaVerified.Table

/-! Strict operators (`CORE.md` 7.4). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs evaluation Rules

theorem strictDemand_length (ops : List Reading) : (strictDemand ops).length = ops.length := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    simp only [strictDemand, List.length_cons]
    split_ifs <;> simp [ih]

open Classical in
theorem strictDemand_append (ops : List Reading) (a : Reading) :
    strictDemand (ops ++ [a]) =
      strictDemand ops ++ [decide (∀ x ∈ ops, x.hard = none)] := by
  induction ops with
  | nil => simp [strictDemand]
  | cons b ops ih =>
    simp only [strictDemand, List.cons_append]
    split_ifs with h
    · rw [ih]; simp [h]
    · simp [h]

/-- The operands read are a prefix: all of them, or up to the first settled definitive one. -/
theorem strictRead_prefix {ops rest : List Reading}
    (hn : ∀ a ∈ ops.dropLast, ¬ a.Definitive)
    (he : rest = [] ∨ ∃ a ∈ ops, a.Definitive) : strictRead (ops ++ rest) = ops := by
  induction ops with
  | nil => 
    rcases he with rfl | ⟨a, ha, -⟩
    · rfl
    · simp at ha
  | cons b ops ih =>
    simp only [List.cons_append, strictRead]
    split_ifs with hb
    · cases ops with
      | nil => rfl
      | cons c ops => exact absurd hb (hn b (by simp))
    · congr 1
      apply ih
      · intro a ha
        cases ops with
        | nil => simp at ha
        | cons c ops =>
          apply hn
          rw [List.dropLast_cons_of_ne_nil (by simp)]
          exact List.mem_cons_of_mem _ ha
      · rcases he with rfl | ⟨a, ha, hd⟩
        · exact .inl rfl
        · right
          rcases List.mem_cons.mp ha with rfl | ha
          · exact absurd hd hb
          · exact ⟨a, ha, hd⟩

/-- A strict operator after the operands it has read. -/
structure StrictAt (U : Universe) (es : List Entry) (ps : List Place) (o : Operands)
    (ops : List Reading) : Prop where
  le : ops.length ≤ ps.length
  length : o.reads.val.length = ops.length
  stricts : Stricts U ops o.strict
  first : ∀ a ∈ ops.dropLast, ¬ a.Definitive
  agree : ∀ α, Agree es α → (ps.take ops.length).map α = ops
  reads : Reads es o.reads.val ((ps.take ops.length).zip (strictDemand ops))
  demanded : o.demanded = true ↔ ∀ a ∈ ops, a.hard = none

theorem StrictAt.extend {U : Universe} {es : List Entry} {ps : List Place} {o : Operands}
    {ops : List Reading} (e : Entry) (h : StrictAt U es ps o ops) :
    StrictAt U (es ++ [e]) ps o ops :=
  { h with
    agree := fun α hα => h.agree α hα.extend
    reads := h.reads.extend e }

variable {p : Program} {request : Request} {U : Universe} {t : Table}

@[step]
theorem no_operands_spec (U : Universe) (es : List Entry) (ps : List Place) :
    evaluation.no_operands ⦃ o => StrictAt U es ps o [] ⦄ := by
  unfold evaluation.no_operands
  step with strict_spec U as ⟨s, hs⟩
  exact ⟨by simp, by simp, hs, by simp, by simp, by simpa using Reads.nil es, by simp⟩

theorem add_operand_spec (hU : U.card ≤ Usize.max) (hok : TableIs p request U t) {ps : List Place}
    {o : Operands} {ops : List Reading} (h : StrictAt U t.entries.val ps o ops) {u : Usize}
    {e : Entry} (he : t.entries.val[u.val]? = some e) (hlt : ops.length < ps.length)
    (hcap : ps.length ≤ Usize.max) (hp : ps[ops.length] = e.place)
    (hdef : ¬ ∃ a ∈ ops, a.Definitive) :
    evaluation.add_operand t u o ⦃ r =>
      StrictAt U t.entries.val ps r (ops ++ [reading e.analysis]) ⦄ := by
  classical
  unfold evaluation.add_operand
  obtain ⟨hl, hee⟩ := entry_index he
  have hlen := h.length
  have hwf : Wf U e.analysis := hok.wf e (List.mem_of_getElem? he)
  step as ⟨e', he'⟩
  rw [hee] at he'
  subst he'
  step as ⟨hard, hhard⟩
  have hadd := strict_add_spec U hU ops o.strict e'.analysis h.stricts hwf (by omega)
  step with hadd as ⟨s, hs⟩
  have hroom : o.reads.length < Usize.max := by scalar_tac
  step as ⟨v, hv⟩
  have hd : ∀ d : Bool, (d = true ↔ (o.demanded = true ∧ hard = false)) →
      StrictAt U t.entries.val ps ⟨s, v, d⟩ (ops ++ [reading e'.analysis]) := by
    intro d hd
    refine ⟨by simp; omega, by simp [hv, hlen], hs, ?_, ?_, ?_, ?_⟩
    · rw [List.dropLast_concat]
      exact fun a ha hx => hdef ⟨a, ha, hx⟩
    · intro α hα
      rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem hlt,
        List.map_append, h.agree α hα, hp, List.map_singleton,
        hα e' (List.mem_of_getElem? he)]
    · have hlz : (ps.take ops.length).length = (strictDemand ops).length := by
        rw [strictDemand_length, List.length_take]; omega
      rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem hlt,
        strictDemand_append, List.zip_append hlz, hp, hv]
      have hdem : o.demanded = decide (∀ x ∈ ops, x.hard = none) := by
        rw [Bool.eq_iff_iff, h.demanded, decide_eq_true_eq]
      rw [hdem]
      exact h.reads.push he _
    · rw [hd, h.demanded]
      have : hard = false ↔ (reading e'.analysis).hard = none := by
        rw [← not_iff_not, Bool.not_eq_false, hhard]
      rw [this]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩ a (ha | rfl)
        · exact h1 a ha
        · exact h2
      · intro hx
        exact ⟨fun a ha => hx a (.inl ha), hx _ (.inr rfl)⟩
  split_ifs with hdm
  · simp only [spec_ok]
    exact hd _ (by simp [hdm])
  · simp only [spec_ok]
    exact hd _ (by simp [hdm])

/-- What a strict operator's walk ends in. -/
def WalkOk (U : Universe) (es : List Entry) (sl : List (Option Usize)) (ps : List Place)
    (w : Walk) : Prop :=
  ∃ ops, StrictAt U es ps w.operands ops ∧
    match w.need with
    | some pl => pl ∈ ps ∧ sl[pl.term.val]? = some none
    | none => ops.length = ps.length ∨ ∃ a ∈ ops, a.Definitive

theorem read_operand_spec (hU : U.card ≤ Usize.max) (hok : TableIs p request U t)
    {ps : List Place} {o : Operands} {ops : List Reading}
    (h : StrictAt U t.entries.val ps o ops) (hlt : ops.length < ps.length)
    (hcap : ps.length ≤ Usize.max) {a : Usize} (hpa : ps[ops.length] = ⟨0#usize, a⟩)
    (hscope : a.val < p.terms.val.length) (hdef : ¬ ∃ a ∈ ops, a.Definitive) :
    evaluation.read_operand t ⟨0#usize, a⟩ o ⦃ w =>
      (w.need = some ⟨0#usize, a⟩ ∧ w.operands = o ∧ (⟨0#usize, a⟩ : Place) ∈ ps ∧
        t.slots.val[a.val]? = some none) ∨
      (w.need = none ∧ ∃ e, StrictAt U t.entries.val ps w.operands (ops ++ [e])) ⦄ := by
  unfold evaluation.read_operand
  have hfind := find_spec hok ⟨0#usize, a⟩ rfl hscope
  step with hfind as ⟨f, hf⟩
  cases f with
  | none =>
    simp only [spec_ok]
    exact .inl ⟨trivial, trivial, hpa ▸ List.getElem_mem _, hf⟩
  | some u =>
    obtain ⟨e, he, hep⟩ := hf
    have hadd := add_operand_spec hU hok h he hlt hcap (hpa.trans hep.symm) hdef
    simp only
    step with hadd as ⟨o', ho'⟩
    right
    exact ⟨_, ho'⟩

theorem read_operands_spec (hU : U.card ≤ Usize.max) (hok : TableIs p request U t)
    (terms : Slice Usize) (o : Operands) {ops : List Reading} {ps : List Place}
    (hps : ps = terms.val.map (⟨0#usize, ·⟩))
    (hscope : ∀ a ∈ terms.val, a.val < p.terms.val.length)
    (h : StrictAt U t.entries.val ps o ops) :
    evaluation.read_operands t 0#usize terms o ⦃ w =>
      WalkOk U t.entries.val t.slots.val ps w ⦄ := by
  unfold evaluation.read_operands
  have hcap : ps.length ≤ Usize.max := by rw [hps]; simp
  have hloop : evaluation.read_operands_loop t 0#usize terms ⟨o, none⟩ ⦃ r =>
      WalkOk U t.entries.val t.slots.val ps ⟨r.1, r.2⟩ ⦄ := by
    unfold evaluation.read_operands_loop
    apply loop.spec_decr_nat
      (measure := fun (w : Walk) => (ps.length - w.operands.reads.val.length) * 2 +
        (if w.need = none then 1 else 0))
      (inv := fun w => ∃ ops, StrictAt U t.entries.val ps w.operands ops ∧
        ∀ pl, w.need = some pl → pl ∈ ps ∧ t.slots.val[pl.term.val]? = some none)
    · rintro ⟨o, need⟩ ⟨ops, hs, hneed⟩
      unfold evaluation.read_operands_loop.body
      simp only at hs hneed ⊢
      cases need with
      | some pl =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
          ite_false, spec_ok]
        exact ⟨ops, hs, hneed pl rfl⟩
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
        have hlen := hs.length
        have hop : evaluation.has_operand terms o ⦃ b => b = true ↔
            ops.length < ps.length ∧ ¬ ∃ a ∈ ops, a.Definitive ⦄ := by
          unfold evaluation.has_operand
          have hd := hs.stricts.definitive
          have hpl : ps.length = terms.val.length := by rw [hps]; simp
          simp only
          split_ifs with hc
          · have hc' : ops.length < ps.length := by scalar_tac
            simp only [spec_ok, ← hd, hc', true_and]
            simp
          · have hc' : ¬ ops.length < ps.length := by scalar_tac
            simp [hc']
        step with hop as ⟨b, hb⟩
        split_ifs with hc
        · obtain ⟨hlt, hdef⟩ := hb.mp hc
          have hpl : ps.length = terms.val.length := by rw [hps]; simp
          step as ⟨a, ha⟩
          have hpa : ps[ops.length] = ⟨0#usize, a⟩ := by
            simp only [hps, List.getElem_map, ha]
            congr 1
            simp [hlen]
          have hascope : a.val < p.terms.val.length := by
            apply hscope
            rw [ha]
            exact List.getElem_mem _
          have hro := read_operand_spec hU hok hs hlt hcap hpa hascope hdef
          step with hro as ⟨w, hw⟩
          rcases hw with ⟨hwn, hwo, hwm, hws⟩ | ⟨hwn, e, hwo⟩
          · refine ⟨⟨ops, hwo ▸ hs, fun pl hpl' => ?_⟩, by simp [hwn, hwo]⟩
            rw [hwn] at hpl'
            simp only [Option.some.injEq] at hpl'
            subst hpl'
            exact ⟨hwm, hws⟩
          · refine ⟨⟨_, hwo, by simp [hwn]⟩, ?_⟩
            have := hwo.length
            simp only [List.length_append, List.length_singleton] at this
            simp only [hwn, ite_true]
            omega
        · simp only [spec_ok]
          refine ⟨ops, hs, ?_⟩
          simp only
          have hle := hs.le
          by_cases hd : ∃ a ∈ ops, a.Definitive
          · exact .inr hd
          · left
            by_contra hne
            exact hc (hb.mpr ⟨by omega, hd⟩)
    · exact ⟨ops, h, by simp⟩
  step with hloop as ⟨o', n', hw⟩
  exact hw

theorem WfOutcome.value (U : Universe) (v : Value) : WfOutcome U (.Value v) := by
  intro ks h; simp at h

theorem not_definitive {a : Reading} (h : a.hard = none) : ¬ a.Definitive := fun hd => hd.2 h

/-- Operands that neither veto nor miss are values. -/
theorem values_length {ops : List Reading} (hh : (ops.filterMap Reading.hard).head? = none)
    (hm : ¬ ∃ a ∈ ops, a.isMissing) : (ops.filterMap Reading.value?).length = ops.length := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    obtain ⟨o, K, A⟩ := a
    cases o with
    | value v =>
      simp only [List.filterMap_cons, Reading.value?, Reading.hard] at hh ⊢
      rw [List.length_cons, List.length_cons, ih hh]
      rintro ⟨a, ha, h⟩
      exact hm ⟨a, List.mem_cons_of_mem _ ha, h⟩
    | veto r =>
      cases r with
      | missing ks => exact absurd ⟨_, List.mem_cons_self, ks, rfl⟩ hm
      | computation m => simp [Reading.hard] at hh
      | user m => simp [Reading.hard] at hh

/-- 8: `apply` on values of the kinds the operator takes. -/
theorem apply_spec (op : Operator) (vs : Slice Value) {n : Nat} (hn : vs.val.length = n)
    (hop : ∀ ts T, Row op ts T → ts.length = n) :
    evaluation.apply op vs ⦃ o => WfOutcome U o ∧ Rules.apply op vs.val = some (out o) ⦄ := by
  unfold evaluation.apply
  cases op
  have h1 : vs.val.length = 1 := by rw [hn, ← hop _ _ .not]; rfl
  obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp h1
  step as ⟨v', hv'⟩
  obtain ⟨b⟩ := v
  have hvv : v' = .Boolean b := by simpa [hv] using hv'
  rw [hvv, hv]
  simp [Rules.apply, out, WfOutcome]

/-- 10.2: the analysis of a strict operator. -/
theorem strict_analysis_spec {ops : List Reading} {s : analyses.Strict} (op : Operator)
    (h : Stricts U ops s) {n : Nat} (hop : ∀ ts T, Row op ts T → ts.length = n)
    (hn : ops.length = n ∨ ∃ a ∈ ops, a.Definitive)
    (hread : strictRead ops = ops) :
    evaluation.strict_analysis s op ⦃ a => Wf U a ∧ reading a =
      strict ops (fun vs => (Rules.apply op vs).getD (.veto (.missing ∅))) ⦄ := by
  classical
  unfold evaluation.strict_analysis
  have hout : evaluation.strict_outcome s.hard s.missing s.keys op
      (alloc.vec.Vec.deref s.values) ⦃ o => WfOutcome U o ∧ out o =
        strictOut ops (fun vs => (Rules.apply op vs).getD (.veto (.missing ∅))) ⦄ := by
    unfold evaluation.strict_outcome strictOut
    have hh := h.hard
    cases hs : s.hard with
    | some r =>
      rw [hs] at hh
      simp only [Option.map_some] at hh
      rw [← hh]
      simp only [spec_ok, out, and_true]
      intro ks hk
      injection hk with hk
      exact absurd (hs.trans (congrArg some hk)) (h.soft ks)
    | none =>
      rw [hs] at hh
      simp only [Option.map_none] at hh
      rw [← hh]
      simp only
      split_ifs with hm hm' hm'
      · simp only [spec_ok, out, why, h.keys, and_true]
        intro ks hk
        injection hk with hk
        injection hk with hk
        exact hk ▸ h.keysB
      · exact absurd (h.missing.mp hm) hm'
      · exact absurd (h.missing.mpr hm') hm
      · have hlen : ops.length = n := by
          rcases hn with hn | ⟨a, ha, hd⟩
          · exact hn
          · exfalso
            have : a.hard = none := by
              by_contra hx
              obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hx
              have : w ∈ ops.filterMap Reading.hard := List.mem_filterMap.mpr ⟨a, ha, hw⟩
              rw [List.head?_eq_none_iff.mp hh.symm] at this
              simp at this
            exact hd.2 this
        have hvl := values_length hh.symm hm'
        have ha := apply_spec (U := U) op (alloc.vec.Vec.deref s.values) (n := n)
          (by rw [deref_val, h.values, hvl, hlen]) hop
        step with ha as ⟨o, how, hoe⟩
        refine ⟨how, ?_⟩
        rw [deref_val, h.values] at hoe
        rw [hoe]
        rfl
  step with hout as ⟨o, how, hoe⟩
  have hasked : evaluation.strict_asked s.definitive s.asked ⦃ A => Bounded U A.val ∧
      keys A = if ∃ a ∈ ops, a.Definitive then ∅ else union (ops.map Reading.askOrOpen) ⦄ := by
    unfold evaluation.strict_asked
    split_ifs with hd hd' hd'
    · simp only [spec_ok]
      exact ⟨by simpa using Bounded.nil U, keys_nil⟩
    · exact absurd (h.definitive.mp hd) hd'
    · exact absurd (h.definitive.mpr hd') hd
    · simp only [spec_ok]
      exact ⟨h.askedB, h.asked⟩
  step with hasked as ⟨A, hA, hAe⟩
  have hana := analysis_spec U o s.«open» A how h.openB hA
  step with hana as ⟨a, ha, haw⟩
  refine ⟨haw, ?_⟩
  rw [ha, hoe, h.openKeys, hAe, strict, hread]

end Lemma.Proofs
