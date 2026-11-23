import LemmaVerified.Steps

/-! The rules of operators, choices, probes and projections. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

/-! ## Strict operators and junctions -/

/-- The operands read have the kinds of their terms. -/
theorem WalkAt.kinds {mode : Mode} {ps : List Place} {w : Walk}
    (hok : TableIs plan request owners pending t) (h : WalkAt mode t.entries.val ps w)
    {ks : List Rules.Kind}
    (hks : List.Forall₂ (fun pl k => HasKind plan.program pl.term k) ps ks)
    (hlen : w.reads.val.length = ps.length) :
    List.Forall₂ (fun (a : Analysis) k => OfKind a.outcome k)
      (analysesOf t.entries.val w.reads.val) ks := by
  rw [List.forall₂_iff_get] at hks ⊢
  obtain ⟨hl, hg⟩ := hks
  refine ⟨by simp only [analysesOf, List.length_map]; omega, fun i h1 h2 => ?_⟩
  simp only [analysesOf, List.length_map] at h1
  simp only [analysesOf, List.get_eq_getElem, List.getElem_map]
  have hk := hg i (by omega) h2
  have hr := h.reads
  unfold Reads readPlaces at hr
  have hi := congrArg (fun l => l[i]?) hr
  simp only [List.getElem?_map] at hi
  rw [List.getElem?_eq_getElem h1, hlen, List.take_length] at hi
  have hz : i < (ps.zip (demandUntil (EndsAt mode)
      (readingsOf t.entries.val w.reads.val))).length := by
    rw [List.length_zip, demandUntil_length, readingsOf, List.length_map]; omega
  rw [List.getElem?_eq_getElem hz, List.getElem_zip] at hi
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨e, he, hep⟩ := Option.map_eq_some_iff.mp hi.1
  rw [analysisOf_eq he]
  apply entry_kind hok (List.mem_of_getElem? he)
  rw [hep]
  simpa using hk

/-- Operands that neither veto nor miss are values, of the kinds of the operands. -/
theorem raw_values {xs : List Analysis} {ks : List Rules.Kind}
    (h : List.Forall₂ (fun (a : Analysis) k => OfKind a.outcome k) xs ks)
    (hh : ((xs.map reading).filterMap Reading.hard).head? = none)
    (hm : ¬ ∃ a ∈ xs.map reading, a.isMissing) :
    List.Forall₂ KindIs (xs.filterMap raw) ks := by
  induction h with
  | nil => exact .nil
  | @cons a k xs ks ha hr ih =>
    obtain ⟨o, K, A⟩ := a
    cases o with
    | Value v =>
      simp only [List.map_cons, List.filterMap_cons, reading, out, Reading.hard] at hh
      simp only [List.filterMap_cons, raw]
      refine .cons (ha v rfl) (ih hh ?_)
      rintro ⟨x, hx, hxm⟩
      exact hm ⟨x, by rw [List.map_cons]; exact List.mem_cons_of_mem _ hx, hxm⟩
    | Veto r =>
      exfalso
      cases r with
      | Missing ks =>
        exact hm ⟨_, by rw [List.map_cons]; exact List.mem_cons_self, _, rfl⟩
      | Computation m => simp [reading, out, why, Reading.hard] at hh
      | InvalidData k m => simp [reading, out, why, Reading.hard] at hh
      | User m => simp [reading, out, why, Reading.hard] at hh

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

/-- 10.2: the analysis of a strict operator. -/
theorem strict_analysis_spec {U : Universe} {xs : List Analysis} {s : analyses.Strict}
    (op : Operator) (hxs : Stricts U xs s) {ks : List Rules.Kind} {k : Rules.Kind}
    (hop : Row op ks k)
    (hn : List.Forall₂ (fun (a : Analysis) k => OfKind a.outcome k) xs ks ∨
      ∃ a ∈ xs.map reading, a.Definitive)
    (hread : readUntil Reading.Definitive (xs.map reading) = xs.map reading) :
    evaluation.strict_analysis s op ⦃ a => Wf U a ∧ OfKind a.outcome k ∧ reading a =
      strict (xs.map reading) (fun vs => (Rules.apply op vs).getD (.veto (.missing ∅))) ⦄ := by
  classical
  unfold evaluation.strict_analysis
  obtain ⟨hraws, h⟩ := hxs
  obtain ⟨hv1, hv2, hv3⟩ := strict_veto h
    (fun vs => (Rules.apply op vs).getD (.veto (.missing ∅)))
  have hout : evaluation.strict_outcome s.hard s.missing s.keys op
      (alloc.vec.Vec.deref s.values) ⦃ o => WfOutcome U o ∧ OfKind o k ∧ out o =
        strictOut (xs.map reading)
          (fun vs => (Rules.apply op vs).getD (.veto (.missing ∅))) ⦄ := by
    unfold evaluation.strict_outcome
    cases hs : s.hard with
    | some r =>
      obtain ⟨h1, h2⟩ := hv1 r hs
      simp only [spec_ok]
      exact ⟨h1, fun v hv => by simp at hv, by rw [h2]; rfl⟩
    | none =>
      simp only
      cases hmb : s.missing with
      | true =>
        obtain ⟨h1, h2⟩ := hv2 hs hmb
        simp only [ite_true, spec_ok]
        exact ⟨h1, fun v hv => by simp at hv, by rw [h2]; rfl⟩
      | false =>
        obtain ⟨hh, hm, h2⟩ := hv3 hs hmb
        simp only [Bool.false_eq_true, ite_false]
        have htyped : List.Forall₂ (fun (a : Analysis) k => OfKind a.outcome k) xs ks := by
          rcases hn with hn | ⟨a, ha, hd⟩
          · exact hn
          · exfalso
            have : a.hard = none := by
              by_contra hx
              obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hx
              have : w ∈ (xs.map reading).filterMap Reading.hard :=
                List.mem_filterMap.mpr ⟨a, ha, hw⟩
              rw [List.head?_eq_none_iff.mp hh] at this
              simp at this
            exact hd.2 this
        have hvals := raw_values htyped hh hm
        have ha := apply_spec U op (alloc.vec.Vec.deref s.values) (ts := ks) (T := k)
          (by rw [deref_val, hraws]; exact hvals) hop
        refine spec_mono ha fun o ho => ?_
        obtain ⟨how, hoT, hoe⟩ := ho
        refine ⟨how, hoT, ?_⟩
        rw [deref_val, h.values] at hoe
        rw [h2, hoe]
        rfl
  step with hout as ⟨o, how, hoT, hoe⟩
  have hasked := strict_asked_spec h
  step with hasked as ⟨A, hA, hAe⟩
  have hana := analysis_spec U o s.«open» A how h.openB hA
  step with hana as ⟨a, ha, haw, hao⟩
  refine ⟨haw, hao ▸ hoT, ?_⟩
  rw [ha, hoe, h.openKeys, hAe, strict, hread]

theorem conclude_spec (h : At plan request owners pending t place frame node scope) {mode : Mode}
    {terms : List Usize} (hwalk : walkOf node.term = some (mode, terms)) {w : Walk}
    (hw : WalkAt mode t.entries.val (terms.map (⟨place.frame, ·⟩)) w)
    (hend : w.reads.val.length = terms.length ∨ w.stopped = true) :
    evaluation.conclude t node.term (alloc.vec.Vec.deref w.reads) ⦃ a =>
      Wf (placesOf plan.program t.frames.val) a ∧
      OutcomeIs plan.program t.frames.val a.outcome node.ty ∧
      Ruled plan.program request t.frames.val t.entries.val place (reading a) w.reads.val
        node.term ⦄ := by
  unfold evaluation.conclude
  have hok := h.ok
  have hin := hw.inRange
  have hin' : InRange (alloc.vec.Vec.deref t.entries).val (alloc.vec.Vec.deref w.reads).val := by
    simpa using hin
  have hwf' : ∀ x ∈ (alloc.vec.Vec.deref t.entries).val,
      Wf (placesOf plan.program t.frames.val) x.analysis := by simpa using hok.wf
  have hend' : w.reads.val.length =
      (terms.map (⟨place.frame, ·⟩ : Usize → Place)).length ∨ w.stopped = true := by
    simpa using hend
  have hread := hw.readUntil
  obtain ⟨places, hplaces, hended⟩ := hw.ended hend'
  have hty := h.typed
  unfold Typed at hty
  generalize node.term = term at hwalk hty ⊢
  cases term with
  | Primitive op es =>
    simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨rfl, rfl⟩ := hwalk
    obtain ⟨ks, k, hks, hrow, hkT⟩ := hty
    have hall := strict_all_spec _ hok.card (alloc.vec.Vec.deref t.entries)
      (alloc.vec.Vec.deref w.reads) hin' hwf'
    simp only
    step with hall as ⟨s, hst⟩
    rw [deref_val, deref_val] at hst
    have hrs := analysesOf_reading hin
    have hcase : List.Forall₂ (fun (a : Analysis) k => OfKind a.outcome k)
        (analysesOf t.entries.val w.reads.val) ks ∨
        ∃ a ∈ (analysesOf t.entries.val w.reads.val).map reading, a.Definitive := by
      rcases hend with hl | hst'
      · left
        apply hw.kinds hok ?_ (by simpa using hl)
        rw [List.forall₂_map_left_iff]
        exact hks
      · right
        rw [hrs]
        exact hw.stopped.mp hst'
    have hsa := strict_analysis_spec op hst hrow hcase (by rw [hrs]; exact hread)
    step with hsa as ⟨a, haw, haT, har⟩
    refine ⟨haw, of_kind haT hkT, places, hplaces, fun α hα => ?_⟩
    obtain ⟨h1, h2⟩ := hended α hα
    refine ⟨?_, h2.symm⟩
    rw [har, Rules.primitive, strict, strict, hrs]
    simp only [StopsAt] at h1 hread
    rw [h1, hread]
  | Junction β es =>
    simp only [walkOf, Option.some.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨rfl, rfl⟩ := hwalk
    have hja := junction_analysis_spec _ hok.card β
      (alloc.vec.Vec.deref t.entries) (alloc.vec.Vec.deref w.reads) hin' hwf'
      (by rw [deref_val, deref_val]; exact hread)
    simp only
    step with hja as ⟨a, haw, hab, har⟩
    rw [deref_val, deref_val] at har
    refine ⟨haw, fun v hv => ?_, places, hplaces, fun α hα => ?_⟩
    · obtain ⟨b, rfl⟩ := hab v hv
      exact .boolean hty.1
    · obtain ⟨h1, h2⟩ := hended α hα
      refine ⟨?_, h2.symm⟩
      rw [har, junctionOf, junction, junction]
      simp only [StopsAt] at h1 hread
      rw [h1, hread]
  | _ => simp [walkOf] at hwalk

theorem walk_parts {term : Term} {mode : Mode} {terms : List Usize}
    (h : walkOf term = some (mode, terms)) : parts term = terms := by
  cases term <;> simp [walkOf] at h <;> simp [parts, ← h.2]

theorem operands_spec (h : At plan request owners pending t place frame node scope) {mode : Mode}
    (terms : alloc.vec.Vec Usize) (hwalk : walkOf node.term = some (mode, terms.val)) (w : Walk)
    (hw : WalkAt mode t.entries.val (terms.val.map (⟨place.frame, ·⟩)) w)
    (hst : isRefining state = false) :
    evaluation.operands plan.layout t node.term mode place.frame (alloc.vec.Vec.deref terms) w ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.operands
  have hparts := walk_parts hwalk
  have hro := walk_operands_spec h.setting h.ok place.frame (alloc.vec.Vec.deref terms) w
    (ps := terms.val.map (⟨place.frame, ·⟩)) (by simp) (by
      intro a ha
      rw [deref_val] at ha
      exact (h.part (hparts ▸ ha)).1) hw
  step with hro as ⟨r, hwk⟩
  obtain ⟨hr, hn⟩ := hwk
  cases hneed : r.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨hm, hsl⟩ := hn
    rw [List.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    simp only [spec_ok]
    obtain ⟨hv, hrank⟩ := h.part (hparts ▸ ha)
    exact ⟨hv, hrank, hsl, ⟨mode, terms.val, hwalk, hr⟩, hst.symm⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    have hc := conclude_spec h hwalk hr (by simpa using hn)
    step with hc as ⟨a, h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩

/-! ## Choices -/

theorem mem_parts_choose {d : Usize} {bs : alloc.vec.Vec Branch} {a : Usize} :
    a ∈ parts (.Choose d bs) ↔ a = d ∨ ∃ b ∈ bs.val, a = b.condition ∨ a = b.body := by
  simp only [parts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

theorem choose_spec (h : At plan request owners pending t place frame node scope) {d : Usize}
    {bs : alloc.vec.Vec Branch} (ht : node.term = .Choose d bs) (c : Choosing)
    (hc : ChoiceAt plan.program t.frames.val node.ty t.entries.val
      (branchPlaces place.frame bs.val) ⟨place.frame, d⟩ c)
    (hopen : c.«end» = none) (hst : isRefining state = false) :
    evaluation.choose plan.layout t place.frame d (alloc.vec.Vec.deref bs) c ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.choose
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨hdT, hbT⟩ := hty
  have hd := h.part (a := d) (by rw [ht]; exact mem_parts_choose.mpr (.inl rfl))
  have hplaces : ∀ b ∈ branchPlaces place.frame bs.val,
      (Valid plan.program t.frames.val b.1 ∧ rankOf plan.program b.1.term < node.rank.val) ∧
      (Valid plan.program t.frames.val b.2 ∧ rankOf plan.program b.2.term < node.rank.val) ∧
      HasType plan.program b.2.term node.ty := by
    intro b hbm
    simp only [branchPlaces, List.mem_reverse, List.mem_map] at hbm
    obtain ⟨b', hb', rfl⟩ := hbm
    exact ⟨h.part (by rw [ht]; exact mem_parts_choose.mpr (.inr ⟨b', hb', .inl rfl⟩)),
      h.part (by rw [ht]; exact mem_parts_choose.mpr (.inr ⟨b', hb', .inr rfl⟩)), (hbT b' hb').2⟩
  have hat : AtBranches plan request owners pending node.ty t
      (branchPlaces place.frame (alloc.vec.Vec.deref bs).val) ⟨place.frame, d⟩ c := by
    rw [deref_val]
    refine ⟨h.setting, h.ok, hc, hopen, ?_, ?_, hd.1, ?_, ?_⟩
    · rw [branchPlaces_length]
      have := h.setting.size.widths _ (List.mem_of_getElem? h.nodeAt)
      rw [ht] at this
      exact this
    · intro b hbm
      exact ⟨(hplaces b hbm).1.1, (hplaces b hbm).2.1.1⟩
    · intro b hbm e he hep
      exact entry_typed h.ok he (hep ▸ (hplaces b hbm).2.2)
    · intro e he hep
      exact entry_typed h.ok he (by rw [hep]; exact hdT)
  have hrb := read_branches_spec place.frame _ _ hat
  step with hrb as ⟨s, hscan⟩
  rw [deref_val] at hscan
  obtain ⟨hc', hn⟩ := hscan
  cases hneed : s.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨h1, h2, h3⟩ := hn
    simp only [spec_ok]
    have hpl : Valid plan.program t.frames.val pl ∧
        rankOf plan.program pl.term < node.rank.val := by
      rcases h3 with rfl | ⟨b, hbm, rfl | rfl⟩
      · exact hd
      · exact (hplaces b hbm).1
      · exact (hplaces b hbm).2.1
    exact ⟨hpl.1, hpl.2, h2, ⟨d, bs, ht, h1, hc'⟩, hst.symm⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    cases hend : s.choosing.«end» with
    | none => exact absurd hend hn
    | some a =>
      simp only
      have hf := fold_branches_spec (T := node.ty) h.ok (alloc.vec.Vec.deref s.choosing.unsettled)
        a (hc'.wf a hend) (hc'.typed a hend) (by rw [deref_val]; exact hc'.scope)
        (by rw [deref_val]; exact hc'.bodies)
      step with hf as ⟨r, hr, hrT, hre⟩
      obtain ⟨places, hrd, hpl⟩ := hc'.reads
      refine ⟨hr, hrT, places, hrd, fun α hα => ?_⟩
      rw [ht]
      simp only [Rule]
      have hv := hc'.value α hα
      have hp := hpl α hα
      rw [hend] at hv hp
      refine ⟨?_, ?_⟩
      · rw [hre, deref_val, ← hv]; rfl
      · rw [List.append_nil] at hp
        exact hp.symm

/-! ## Probes and projections -/

theorem no_reads : (alloc.vec.Vec.new Read).length < Usize.max := by simp; scalar_tac

theorem probing_spec (h : At plan request owners pending t place frame node scope) {a : Usize}
    (ht : node.term = .Probe a) (hst : isRefining state = false) :
    evaluation.probing plan.layout t ⟨place.frame, a⟩ ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.probing
  obtain ⟨hv, hrank⟩ := h.part (a := a) (by rw [ht]; simp [parts])
  have hty := h.typed
  simp only [Typed, ht] at hty
  have hfind := find_spec h.setting h.ok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨hv, hrank, ho, trivial, hst.symm⟩
  | some u =>
    obtain ⟨x, hx, hxp⟩ := ho
    simp only
    have hix := index_entry hx
    step with hix as ⟨x', hx'⟩
    subst hx'
    have hmem := List.mem_of_getElem? hx
    have hp := probe_spec _ x'.analysis (h.ok.wf x' hmem)
    step with hp as ⟨r, hrw, hrb, hrr⟩
    have := no_reads
    step as ⟨rs, hrs⟩
    refine ⟨hrw, fun v hv' => ?_, [(x'.place, true)], ?_, fun α hα => ?_⟩
    · obtain ⟨b, rfl⟩ := hrb v hv'
      exact .boolean hty.1
    · have := (Reads.nil t.entries.val).push hx true
      simpa [hrs] using this
    · rw [ht]
      refine ⟨?_, by rw [hxp]⟩
      rw [hrr, ← hxp, hα x' hmem]

theorem instance_of_spec (a : Analysis) :
    evaluation.instance_of a.outcome ⦃ r => r = instanceOf (reading a) ⦄ := by
  unfold evaluation.instance_of
  cases ho : a.outcome with
  | Value v => cases v <;> simp [instanceOf, reading, out, val, ho]
  | Veto r => simp [instanceOf, reading, out, ho]

theorem label_place_spec (hs : Setting plan request owners) {φ : Usize} {inst : Frame} {d label : Usize}
    {definition : Definition} {f : Usize × Ty × Usize} (h1 : t.frames.val[φ.val]? = some inst)
    (h2 : scopeAt plan.program inst = some (.Definition d))
    (h3 : plan.program.definitions.val[d.val]? = some definition)
    (h4 : fieldOf definition label = some f) :
    evaluation.label_place plan.program t φ label ⦃ r => r = ⟨φ, f.2.2⟩ ⦄ := by
  unfold evaluation.label_place
  have hd := definition_at_spec (plan := plan) h1 h2
  step with hd as ⟨d', hd'⟩
  subst hd'
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h3
  step as ⟨def', hdef⟩
  rw [he] at hdef
  subst hdef
  have hff := find_field_spec (Sized.fields hs.size h3) label
  step with hff as ⟨o, ho⟩
  cases hi : fieldIndex def' label with
  | none =>
    rw [fieldIndex_none hi] at h4
    simp at h4
  | some l =>
    obtain ⟨g, hg, hg', -⟩ := fieldIndex_some hi
    rw [h4] at hg'
    have hfg := Option.some.inj hg'
    subst hfg
    rw [hi, Option.map_eq_some_iff] at ho
    obtain ⟨u, rfl, hu⟩ := ho
    simp only
    exact field_place_spec h1 h2 h3 (by rw [hu]; exact hg)

theorem project_spec (h : At plan request owners pending t place frame node scope) {a label : Usize}
    {ds : alloc.vec.Vec Usize} (ht : node.term = .Project a label ds)
    (hst : isRefining state = false) :
    evaluation.project plan.program plan.layout t ⟨place.frame, a⟩ label ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.project
  obtain ⟨hv, hrank⟩ := h.part (a := a) (by rw [ht]; simp [parts])
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨⟨operand, own, hop, hlists, hbase, hsub⟩, hfields⟩ := hty
  have hrk := h.ranked.2
  simp only [ht] at hrk
  have hfind := find_spec h.setting h.ok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨hv, hrank, ho, trivial, hst.symm⟩
  | some u =>
    obtain ⟨x, hx, hxp⟩ := ho
    have hmem := List.mem_of_getElem? hx
    simp only
    unfold evaluation.project_instance
    have hix := index_entry hx
    step with hix as ⟨x', hx'⟩
    subst hx'
    have hio := instance_of_spec x'.analysis
    step with hio as ⟨oi, hoi⟩
    have hread1 : Reads t.entries.val [⟨u, true⟩] [(⟨place.frame, a⟩, true)] := by
      have := (Reads.nil t.entries.val).push hx true
      rw [hxp] at this
      simpa using this
    have hroom := no_reads
    cases hii : instanceOf (reading x'.analysis) with
    | none =>
      rw [hii] at hoi
      subst hoi
      simp only
      step as ⟨a', ha'⟩
      subst ha'
      step as ⟨rs, hrs⟩
      refine ⟨h.ok.wf x' hmem, ?_, [(⟨place.frame, a⟩, true)], by simpa [hrs] using hread1,
        fun α hα => ?_⟩
      · intro v hv'
        exfalso
        have hnode : plan.program.terms.val[x'.place.term.val]? = some operand := by
          rw [hxp]; exact hop
        have hvi := h.ok.typed x' hmem operand hnode v hv'
        cases hvi with
        | boolean hk => unfold kindOfType at hk; simp [hlists, hbase, baseKind] at hk
        | number hk _ => unfold kindOfType at hk; simp [hlists, hbase, baseKind] at hk
        | ratio hk _ => unfold kindOfType at hk; simp [hlists, hbase, baseKind] at hk
        | instance' _ _ _ _ _ =>
          unfold instanceOf reading at hii
          rw [hv'] at hii
          simp [out, val] at hii
      · rw [ht]
        have hαx : α ⟨place.frame, a⟩ = reading x'.analysis := by rw [← hxp]; exact hα x' hmem
        simp only [Rule, ProjectRule, hαx, hii]
        trivial
    | some i =>
      rw [hii] at hoi
      subst hoi
      simp only
      -- the instance is of one of the definitions
      have hval : x'.analysis.outcome = .Value (.Instance i) := by
        unfold instanceOf reading at hii
        simp only at hii
        cases hox : x'.analysis.outcome with
        | Veto r => rw [hox] at hii; simp [out] at hii
        | Value v =>
          rw [hox] at hii
          cases v <;> simp [out, val] at hii
          rw [hii]
      have hnode : plan.program.terms.val[x'.place.term.val]? = some operand := by
        rw [hxp]; exact hop
      have hvi := h.ok.typed x' hmem operand hnode _ hval
      obtain ⟨inst, d, hinst, hinstS, hd⟩ : ∃ inst d, t.frames.val[i.val]? = some inst ∧
          scopeAt plan.program inst = some (.Definition d) ∧ d ∈ ds.val := by
        cases hvi with
        | instance' _ hb hf hsc hd =>
          rw [hbase] at hb
          injection hb with hb
          subst hb
          exact ⟨_, _, hf, hsc, hsub _ hd⟩
      obtain ⟨definition, f, hdef, hfo, hsubT⟩ := hfields d hd
      obtain ⟨definition', f', hdef', hfo', hrank'⟩ := hrk d hd
      rw [hdef] at hdef'
      have e1 := Option.some.inj hdef'
      subst e1
      rw [hfo] at hfo'
      have e2 := Option.some.inj hfo'
      subst e2
      have hlp := label_place_spec h.setting (plan := plan) hinst hinstS hdef hfo
      step with hlp as ⟨pl, hpl⟩
      subst hpl
      obtain ⟨scope', hfo'⟩ := h.ok.made.each _ _ hinst
      have hscope' : scope' = .Definition d := by
        have := hfo'.atScope
        rw [hinstS] at this
        exact (Option.some.inj this).symm
      subst hscope'
      have hfm : f ∈ fields definition := by
        unfold fieldOf at hfo
        exact List.mem_of_find?_eq_some hfo
      have hinstScope : inst.scope = definition.scope := by
        obtain ⟨inst', def', g1, g2, g3, g4, -⟩ := hfo'.instance' d rfl
        rw [hdef] at g3
        have e3 := Option.some.inj g3
        subst e3
        have hself : inst.instance = i := by
          have := hfo'.own d rfl
          scalar_tac
        rw [hself, hinst] at g1
        have e4 := Option.some.inj g1
        subst e4
        exact g4
      obtain ⟨hfv, hfT⟩ := field_valid h.setting hinst hinstScope hdef hfm
      unfold evaluation.project_field
      have hfind2 := find_spec h.setting h.ok hfv
      step with hfind2 as ⟨o2, ho2⟩
      cases o2 with
      | none =>
        simp only [spec_ok]
        exact ⟨hfv, rank_lt hrank', ho2, trivial, hst.symm⟩
      | some u2 =>
        obtain ⟨y, hy, hyp⟩ := ho2
        have hymem := List.mem_of_getElem? hy
        simp only
        have hix1 := index_entry hx
        step with hix1 as ⟨x'', hx''⟩
        subst hx''
        have hix2 := index_entry hy
        step with hix2 as ⟨y', hy'⟩
        subst hy'
        have hdep := dependent_spec _ h.ok.card x''.analysis y'.analysis (h.ok.wf _ hmem)
          (h.ok.wf _ hymem)
        step with hdep as ⟨r, hrw, hro, hrr⟩
        step as ⟨v1, hv1⟩
        have : v1.length < Usize.max := by simp [hv1]; scalar_tac
        step as ⟨v2, hv2⟩
        refine ⟨hrw, ?_, [(⟨place.frame, a⟩, true), (⟨i, f.2.2⟩, true)], ?_, fun α hα => ?_⟩
        · rw [hro]
          exact (entry_typed h.ok hymem (hyp ▸ hfT)).subtype hsubT
        · have h2 := hread1.push hy true
          rw [hyp] at h2
          simpa [hv2, hv1] using h2
        · rw [ht]
          have hαx : α ⟨place.frame, a⟩ = reading x''.analysis := by
            rw [← hxp]; exact hα x'' hmem
          have hαy : α ⟨i, f.2.2⟩ = reading y'.analysis := by rw [← hyp]; exact hα y' hymem
          simp only [Rule, ProjectRule, hαx, hii]
          exact ⟨definition, f, definitionAt_of hinst hinstS hdef, hfo, by rw [hrr, hαy], rfl⟩

end Lemma.Proofs
